# Implementing a New Language Backend

This guide explains everything you need to know to add a new code-generation backend (for example, Kotlin, TypeScript, Go, Java, Python, or C) to Ehwaz v2.

Because Ehwaz compiles every grammar into a single, language-agnostic **`CompiledGrammar`**, a new backend never parses `.ehwaz`, never builds DFAs, never runs LL(k), LR/IELR/GLR, or Packrat analysis, and never infers AST schemas. Its sole job is to lower `CompiledGrammar` cleanly, safely, and idiomatically into the target language while preserving Ehwaz's exact CST, lexer, and AST contracts.

Use the reference Rust backend in `crates/ehwaz/src/emit/rust/` as a concrete template alongside this guide.

---

## 1. Wiring Checklist

To add a target `<lang>` (e.g., `kotlin` or `typescript`), touch these 5 locations:

1. **Register the target enum** in `crates/ehwaz/src/plan.rs`:
   ```rust
   #[derive(Debug, Clone, Copy, PartialEq, Eq)]
   pub enum TargetKind {
       Rust,
       Kotlin, // add your target
   }
   ```
2. **Add identifier & literal hygiene rules** in `crates/ehwaz/src/emit/symbols.rs`:
   - Add a variant to `emit::symbols::Language` (note: `Language::Kotlin` is already implemented as a reference alongside `Language::Rust`).
   - Implement reserved keyword/identifier detection in `is_reserved(language, name)`.
   - Implement target string escaping in `string_literal(language, value)` (handling quotes, backslashes, control chars, Unicode line separators `\u{2028}`/`\u{2029}`, bidi overrides, and language-specific interpolations like `$` in Kotlin or `${` in JS/TS).
3. **Create the emitter module** `crates/ehwaz/src/emit/<lang>/` and declare `pub mod <lang>;` in `crates/ehwaz/src/emit/mod.rs`.
   Recommended module structure mirroring `emit/rust/`:
   - `mod.rs` — entry point `pub fn emit_<lang>(compiled: &CompiledGrammar) -> Result<String, Diagnostics>` (or multi-file bundle if the target requires it), plan validation, direct source emission
   - `names.rs` — deterministic per-scope identifier allocation using `SymbolAllocator`
   - `cst.rs` — `TokenKind`, `NodeKind`, `FieldId`, `Span`, `Token`, `Tree`, `Node`, `TreeBuilder`, `ParseError`, `RecoveryOptions`, `ParseReport`, and canonical `format_sexpr`
   - `lexer.rs` — `ModeDfa` table emission and maximal-munch scanner
   - `ast.rs` — `Parsed` and typed Struct/Enum/Iterator wrappers over `Node`
   - `parser_ll.rs` — `PredictivePlan` (LL(k) + Pratt) code emitter
   - `parser_lr.rs` — `LrPlan` (LALR(1) and IELR(1) shift/reduce) code emitter
   - `parser_glr.rs` — `GlrPlan` (RNGLR GSS + SPPF) code emitter
   - `parser_packrat.rs` — `PackratPlan` (ordered-choice memoized PEG + Pratt) code emitter
4. **Re-export the entry point** in `crates/ehwaz/src/lib.rs`:
   ```rust
   pub fn emit_<lang>(compiled: &CompiledGrammar) -> Result<String, Diagnostics> {
       emit::<lang>::emit_<lang>(compiled)
   }
   ```
5. **Wire the CLI** in `crates/ehwaz-cli/src/main.rs`:
   - Add the variant to `TargetCli` and `From<TargetCli> for TargetKind`.
   - Dispatch in `run_generate` and pick the target's file extension/naming convention when `--out-dir` is passed (e.g., `<PascalName>.kt` for Kotlin, `<snake_name>.ts` for TypeScript).

---

## 2. Input Contract & Pre-Emit Validation

A backend receives `&CompiledGrammar`:

```rust
pub struct CompiledGrammar {
    pub name: String,
    pub hir: Hir,              // rule names, field names, trivia_terms, start_rule
    pub lex: LexPlan,          // modes[0]: ModeDfa, terminals: Vec<LexTerminalInfo>, eof_kind
    pub schema: Schema,        // types (Struct/Enum), node_kinds (0 = Error), rule_to_type
    pub trees: TreePlan,       // already baked into each engine plan
    pub engine: EnginePlan,    // Predictive | Lr | Glr | Packrat
    pub warnings: Diagnostics, // non-fatal compiler warnings (for CLI stderr / tooling)
}
```

Before generating code, validate the structural invariants (as `emit/rust/mod.rs::validate_plan` does) and return `E_EMIT_INVALID_PLAN` on violation:

- `!compiled.lex.modes.is_empty()`
- `compiled.hir.start_rule.is_valid()` and exists in `compiled.hir.rules`
- For `EnginePlan::Predictive(plan)`: `plan.rules.get(plan.start)` is `Some(Some(_))`
- For `EnginePlan::Lr(plan)`: `plan.num_states > 0 && plan.num_terminals > 0`
- For `EnginePlan::Glr(plan)`: `plan.num_states > 0 && plan.num_terminals > 0`
- For `EnginePlan::Packrat(plan)`: `plan.rules.get(plan.start)` is `Some(Some(_))`

---

## 3. Identifier Hygiene & Name Allocation (`emit::symbols`)

Never interpolate raw grammar identifiers directly into target code. Always route every emitted symbol through `SymbolAllocator::new(Language::<Lang>)`:

### Scope Separation Rules

Follow the exact scoping discipline used in `emit/rust/names.rs`:

1. **Global type/module scope**:
   - **Reserve all core runtime type names first** (`TokenKind`, `NodeKind`, `FieldId`, `Span`, `Token`, `ElementId`, `Edge`, `NodeData`, `Tree`, `Node`, `TreeBuilder`, `ParseError`, `RecoveryOptions`, `ParseReport`, `Parsed`, `Lexer`, `LlParser`, `LrParser`, plus any target-specific helper types) before allocating grammar types.
   - Allocate primary AST types (`TypeDef::name()`) in `NameCase::Pascal`.
   - For each `TypeDef::Enum`, allocate `<EnumName>Kind` and each inline variant's wrapper struct `<EnumName><VariantName>`.
   - For each `Many` / `OneOrMore` field (if your target emits named iterator classes/structs), allocate `<Owner><FieldPascal>Iter` in the same global scope.
2. **Per-enum variant scope**:
   - Fresh `SymbolAllocator` per enum for its variant names (`NameCase::Pascal`).
   - Allocate `ErrorVariant` last so user variants keep clean names unless one is literally named `ErrorVariant`.
3. **Per-struct / per-inline-variant method scope**:
   - Fresh `SymbolAllocator` per struct/inline-variant wrapper.
   - Reserve built-in wrapper methods (`span`, `text`, `node`, plus `kind` on enums, and any target base-class methods such as JVM `toString`, `hashCode`, `equals`, or JS `constructor`, `valueOf`, `toString`) **before** allocating grammar field getters!
   - Use the idiomatic target case (`NameCase::Snake` for Rust/Python/C, `NameCase::Camel` for Kotlin/Java/TypeScript/Go).
4. **Independent enum scopes**:
   - `TokenKind`: allocate each `compiled.lex.terminals[i].name` (`Pascal`), then allocate `"Eof"` last (so a user terminal named `EOF` gets `Eof`, and the sentinel gets `Eof2`—or vice versa if you reserve `Eof` first; just be consistent and always index by numeric ID!).
   - `NodeKind`: allocate `"Error"` at index `0`, then `compiled.schema.node_kinds[1..]`.
   - `FieldId`: allocate `"None"` (with sentinel value `u32::MAX` or `-1` on signed-int runtimes), then `compiled.hir.fields[0..]`.

### Critical Raw-Name Preservation Invariant

Escaping or suffixing a target identifier (e.g., `type` -> `type_`, `Self` -> `Self_`, `node` -> `node_2`, `none` -> `None2`) must **only** affect the target-language symbol name.

- `NodeKind::as_str()` **must** return the raw `compiled.schema.node_kinds[i].name`.
- `FieldId::as_str()` **must** return the raw `compiled.hir.fields[i]` (and `""` for `FieldId::None`).
- `TokenKind::as_str()` **must** return `compiled.lex.terminals[i].name` (and `"EOF"` for EOF).
- `TokenKind::display()` **must** return `term.display` if non-empty, else `term.name` (and `"<EOF>"` for EOF).

This guarantees `format_sexpr()` matches Ehwaz's reference interpreter even on grammars stuffed with target-language keywords.

---

## 4. Target CST Runtime & `TreeBuilder` Semantics

### Flat CST Representation

Implement the flat arena model (or a semantically identical representation):

- `tokens`: array/list of `(kind: u16/int, start: u32/int, end: u32/int)`
- `trivia_mask`: boolean array parallel to `tokens` (may be omitted/empty when `compiled.hir.trivia_terms.is_empty()`)
- `nodes`: array of `(kind: NodeKind, first_edge: u32, edge_count: u32)`
- `edges`: array of `(child: ElementId, field: FieldId)`
- `root`: root node index

On languages without unsigned 32-bit integers (e.g. JVM/Kotlin/Java signed `Int`, JS `number`), either use bit 31 (`Int.MIN_VALUE` / `1 << 31`, checking `< 0` for `isNode`) or store a `Boolean`/`Byte` tag or separate negative-encoded token indices. Keep `NodeKind(0) == Error` and `FieldId::NONE` distinct from all valid `0..fields.len()` indices.

### Exact `TreeBuilder` Protocol

All five parser strategies depend on these exact semantics—getting any one wrong breaks CST parity:

1. **`mark() -> u32`** (`pending_len()`): returns current `pending.len()`.
2. **`push_token(tok_idx, field)`** / **`push_edge(edge)`**: pushes `(ElementId::token(tok_idx), field)` or an existing cached `Edge` onto `pending`.
3. **`tag_range(start, end, field)`**:
   - If `field.is_none()`, do nothing.
   - For every edge in `pending[start..min(end, pending.len())]`:
     - **Write-once rule**: set `edge.field = field` **ONLY if `edge.field.is_none()`**!
     - Why? When an `inline` rule or nested expression already labeled a child (e.g. `inner:IDENT`), an enclosing label or transparent LR reduction must never clobber that inner label.
4. **`wrap(mark, kind) -> u32`**:
   - Drain/copy `pending[mark..]` to the end of `edges`, recording `(first_edge, edge_count)`.
   - Truncate `pending` to `mark`.
   - Append `NodeData { kind, first_edge, edge_count }` to `nodes` at `node_id`.
   - Push `Edge { child: ElementId::node(node_id), field: FieldId::NONE }` onto `pending`.
   - Return `node_id`.
5. **`finish_top() -> Tree`**:
   - If `pending.len() == 1` and `pending[0].child.is_node()`, pop it as `root`.
   - Otherwise call `wrap(0, NodeKind::Error)` as `root`.
6. **`truncate_pending(mark)` & `pending_slice(start, end)`**:
   - Required by Packrat backtracking (truncating uncommitted edges from failed alternatives) and Packrat memoization (copying a rule's produced child edges so memo hits replay them in order without re-parsing).
7. **`into_tokens(self) -> (Vec<Token>, Vec<bool>)`** *(optional fast-path helper)*:
   - Allows RNGLR deterministic fast-path fallback and Packrat's second error-tracking pass to reclaim `(tokens, trivia_mask)` without running the lexer a second time.

### `node_span` & Canonical `format_sexpr`

- **`node_span(node_idx)`**: recursively compute `(min(start), max(end))` across all child edges whose span satisfies `s <= e && (s != 0 || e != 0)`. If no child has a non-zero span (e.g. an empty rule), return `(0, 0)`.
- **`format_sexpr()`**:
  1. Write `(` + `node.kind.as_str()`.
  2. For each `edge` of `node`:
     - If `edge.child.is_token()` and `is_trivia(edge.child.index())`, **skip** it.
     - Write a single space `' '`.
     - If `!edge.field.is_none()`, write `edge.field.as_str()` + `'='`.
     - If `edge.child.is_node()`, recurse.
     - Else write `"` + escaped token text (`\"`, `\\`, `\n`, `\r`, `\t`; other chars verbatim) + `"`.
  3. Write `)`.

---

## 5. Implementing the Lexer (`LexPlan` / `ModeDfa`)

`compiled.lex.default_mode()` provides a deterministic **UTF-8 byte-oriented** DFA:

- `classes: [u8; 256]`
- `class_count: u16` (`1..=256`)
- `start: u32`, `dead: u32` (always `0`)
- `transitions: Vec<u32>` (row-major `state * class_count + cls`)
- `accept: Vec<u16>` (`0` = non-accepting, `term_idx + 1` = winning `TermId`)
- `TERM_CHANNEL`: `0 = Normal`, `1 = Skip`, `2 = Trivia`

### Maximal-Munch Scanning Algorithm

```text
pos = 0
while pos < bytes.len():
    state = start
    idx = pos
    best_acc = 0
    best_end = pos
    while idx < bytes.len() and state != dead:
        cls = classes[bytes[idx]]
        state = transitions[state * class_count + cls]
        if state == dead:
            break
        idx += 1
        acc = accept[state]
        if acc != 0:
            best_acc = acc
            best_end = idx

    if best_acc == 0:
        # Lex error at byte offset `pos`.
        # Error end = end of the single UTF-8 scalar starting at `pos`
        # (never slice mid-codepoint!).
        # In strict mode: return Err(ParseError { code: "E_LEX_UNEXPECTED", ... })
        # In recovering mode: record error up to max_errors, set pos = err.end, continue
    else:
        term_idx = best_acc - 1
        channel = TERM_CHANNEL[term_idx]
        pos = best_end
        if channel == Skip:
            continue
        emit Token(term_idx, start_pos, best_end), is_trivia = (channel == Trivia)
```

### Handling Non-UTF-8-Native Targets (JVM / Kotlin / JS / C#)

Because `ModeDfa` transitions on **UTF-8 bytes**:

- **Option A (Recommended for correctness & full Unicode support)**: Encode the input string to UTF-8 bytes (`source.toByteArray(Charsets.UTF_8)` on JVM, `TextEncoder().encode(source)` in JS) to run the DFA, and either keep byte offsets (with a UTF-8 helper to slice text / compute `(line, col)`) or build a compact byte-to-UTF-16 index mapping when exposing native `String` slices.
- **Warning**: Do **not** feed UTF-16 code units (`char` in Java/Kotlin/JS) directly into `classes[b & 0xFF]`—that will corrupt any non-ASCII regex pattern (such as `std.unicode.XID_IDENT` or multibyte string/comment content)!
- **`line_col` convention**: Line numbers are 1-based (`\n`-delimited) and column numbers are 1-based **Unicode scalar counts** (`chars().count() + 1` in Rust). Clamp offsets safely to a valid character boundary before slicing.

### Optional Lexer Performance Optimizations (from `emit/rust/lexer.rs`)

Once correctness is verified, you can mirror the Rust emitter's fast paths:

- **Table shrinking**: Use `u8` transition/accept tables when `num_states <= 256` (with power-of-two row stride to replace multiply with shift/mask), `u16` when `<= 65535`, else `u32`.
- **`LEX_START_ACTION[256]`**: Precompute the first-byte dispatch from `start` into a 256-entry lookup table separating `DEAD`, `PURE_SKIP` (whitespace run-length tight loop!), single-byte unambiguous normal tokens (`{`, `}`, `,`, `;`, `:`), and multi-byte start states.
- **No-trivia specialization**: When `compiled.hir.trivia_terms.is_empty()`, skip allocating `trivia_mask` and `non_trivia` index vectors altogether.

---

## 6. Implementing the LL(k) + Pratt Emitter (`PredictivePlan`)

`PredictivePlan` contains:

- `start: RuleId`, `max_k: u8`
- `rules: Arena<RuleId, Option<LlRulePlan>>` (emit one method `parse_rule_<idx>()` per `Some(rule_plan)`)
- `decisions: Arena<DecisionId, LlDecision>` (provides `expected_first` for error messages)
- `pratt: Arena<OpRuleId, PrattPlan>` (emit one method `parse_pratt_<idx>(min_bp)` per operator rule)

### Trivia Handling

Build an array `non_trivia` of indices into `tokens` where `!trivia_mask[i]` (or index `tokens` directly if the grammar has no trivia). All `peek(offset)` and `bump()` operations operate on `non_trivia` indices; `builder.push_token` still receives the **original index into `tokens`** so `Tree::tokens` preserves trivia in source order.

### Lowering All 9 `LlOp` Instructions

| `LlOp` | Required Semantics |
|---|---|
| `StartNode(nk)` | Save `let mark = builder.mark();` and push `(mark, nk)` onto a compile-time stack of open nodes in the current block |
| `FinishNode` | Pop `(mark, nk)` from the open-node stack and emit `builder.wrap(mark, nk)` |
| `TagField { field, body }` | If `field.is_none()`, emit `body`. Fast path: if `body == [Expect(tid)]`, emit `expect_field(tid, field)`. General path: save `s = builder.mark()`, emit `body`, save `e = builder.mark()`, call `builder.tag_range(s, e, field)` |
| `Expect(tid)` | If `peek(0) == tid`, bump token. Else emit `E_PARSE_UNEXPECTED` (`expected: [display(tid)]`). In recovering mode: if `peek(1) == tid && peek(0) != EOF`, wrap `peek(0)` in `NodeKind::Error`, then bump `tid` |
| `Call(rid)` | Call `parse_rule_<rid>()` |
| `Choice { decision, arms }` | Test each arm's `lookahead: Vec<Vec<LookaheadSym>>` against `peek(0..tuple.len())`. **Fast path**: when all arm tuples have length 1 and are pairwise disjoint, emit a native `switch`/`match` on `peek(0)`. **Empty tuple check**: an empty tuple `[]` matches unconditionally (for nullable fallback arms; test non-empty tuples first!). On no match: emit `E_PARSE_UNEXPECTED` with `decisions[decision].expected_first`; in recovering mode wrap one token (if not EOF) as `NodeKind::Error` and continue |
| `Optional { when, body, .. }` | If `when` matches lookahead, emit `body` |
| `Repeat { min, max, when, body, .. }` | Execute `body` unconditionally `min` times. Then while `count < max` (if `Some(max)`) and `when` matches, execute `body`. In recovering mode: break immediately if `pos` did not advance during an iteration to guarantee termination |
| `Pratt(op_id)` | Call `parse_pratt_<op_id>(0)` |

### Exact Pratt Algorithm (`PrattPlan`)

Emit `parse_pratt_<op_idx>(min_bp: u8)`:

1. **Snapshot `lhs_mark = builder.mark()`**.
2. **NUD phase** (always evaluates **all** `pratt.prefix` and `pratt.atoms` regardless of `min_bp`!):
   - Match lookahead across `pratt.prefix` and `pratt.atoms` (single-token `switch`/`match` fast path when all tuples have length 1 and are disjoint; otherwise `if/else if` with `matches_any`).
   - **Prefix arm `p`**:
     - Execute `p.head_ops` (in recovering mode, guard the recursive call on `pos` advancing past `head_ops` to avoid infinite recursion!).
     - Record `op_start = builder.mark()`, call `parse_pratt_<op_idx>(p.bp)`, record `op_end = builder.mark()`, and if `!p.operand_field.is_none()`, call `builder.tag_range(op_start, op_end, p.operand_field)`.
     - Call `builder.wrap(lhs_mark, p.node_kind)`.
   - **Atom arm `a`**:
     - Execute `a.ops`.
     - If `let Some(nk) = a.variant_node`, call `builder.wrap(lhs_mark, nk)`.
   - **No NUD match**: handle error with union of first lookahead symbols of all prefixes & atoms.
3. **LED loop** (if `!pratt.led.is_empty()`):
   - Track `locked_nonassoc: Option<u16> = None` (only needed if any `led.nonassoc` is `true`).
   - Loop:
     - Find matching `led` arm by lookahead; if none matches, `break`.
     - If `led.lbp < min_bp`, `break`.
     - If `led.nonassoc && locked_nonassoc == Some(led.tier_id)`:
       - Report error with code **`"E_PARSE_NONASSOC"`** (`"non-associative operator <found> cannot be chained"`).
       - In strict mode return `Err`; in recovering mode push error and `break`.
     - If `!led.lhs_field.is_none()`: call `builder.tag_range(lhs_mark, builder.mark(), led.lhs_field)`.
     - By `led.kind`:
       - **`Postfix`**: execute `led.op_ops`.
       - **`Binary`**: execute `led.op_ops`, then (if not recovering or `pos` advanced) parse `rhs` with `parse_pratt_<op_idx>(led.rbp)` and tag `led.rhs_field`.
       - **`Ternary`**: execute `led.op_ops`, parse `mid` with **`parse_pratt_<op_idx>(0)`** (bp = 0!) and tag `led.mid_field`, execute `led.second_ops`, parse `rhs` with `parse_pratt_<op_idx>(led.rbp)` and tag `led.rhs_field`.
     - Call `builder.wrap(lhs_mark, led.node_kind)`.
     - Update `locked_nonassoc = if led.nonassoc { Some(led.tier_id) } else { None }`.
4. **Top-level EOF check**: After `parse_rule_<start>()` returns, verify `peek(0) == EOF`. If trailing tokens remain, return `E_PARSE_UNEXPECTED` (strict) or record the error and wrap all remaining tokens into `NodeKind::Error` (recovering).
5. **Recovering cycle guard**: In recovering mode, track active `(rule_id, pos)` pairs on `rule_stack`. If re-entering the same rule at the same token position, emit an empty `NodeKind::Error` node and return immediately so recovery always terminates.

---

## 7. Implementing the LR Emitter (`LrPlan` — LALR(1) & IELR(1))

`LrPlan` powers both **`EngineKind::Lalr`** (`LrKind::Lalr`) and **`EngineKind::Ielr`** (`LrKind::Ielr`) with the exact same shift/reduce table layout and runtime driver:

`LrPlan` contains:

- `num_states`, `num_terminals` (EOF column is `num_terminals - 1`), `num_nonterminals`
- `action: Vec<u32>` (row-major `[state * num_terminals + col]`, 2-bit top tag at shift `30`: `0 = Error`, `1 = Shift(state)`, `2 = Reduce(prod)`, `3 = Accept`; payload mask `(1 << 30) - 1`)
- `goto: Vec<u32>` (row-major `[state * num_nonterminals + nt]`, `u32::MAX` = absent)
- `productions: Vec<LrProduction>` (`lhs: u32`, `rhs_len: u16`, `recipe: TreeRecipe`)
- `state_contexts: Vec<Vec<RuleId>>` (grammar rules active in each LR state for error reporting)

### Table Packing

When `num_states < 16384 && productions.len() < 16384`, you can repack `ACTION` entries into 16-bit integers (tag at shift 14, mask `0x3FFF`), and `GOTO` into `u16` (`0xFFFF` sentinel) when `num_states < 65535`. On JVM/JS/Python, ensure large tables don't hit method bytecode limits (e.g., JVM 64 KB method limit -> store large tables in string-encoded or chunked static initializers!).

### Shift/Reduce Execution Loop

Maintain `stack: Vec<(state: u32, pending_mark: u32)>`, initialized with `[(0, 0)]`:

1. Read `(col, tok_idx_opt)` from the current non-trivia position (or `(EOF_COL, None)` at end).
2. Look up `raw = action[state * num_terminals + col]`.
3. Dispatch on tag:
   - **`SHIFT(next_state)`**:
     - `mark = builder.mark()`
     - `builder.push_token(tok_idx, FieldId::NONE)`
     - `stack.push((next_state, mark))`
     - Advance `pos += 1`.
   - **`REDUCE(prod_id)`**:
     - `prod = productions[prod_id]`, `base = stack.len() - prod.rhs_len`.
     - **Apply `SlotRecipe`s**: For each `(slot, field)` in `prod.recipe.slots`:
       - `start = if slot < rhs_len { stack[base + slot].1 } else { builder.pending_len() }`
       - `end = if slot + 1 < rhs_len { stack[base + slot + 1].1 } else { builder.pending_len() }`
       - `builder.tag_range(start, end, field)`
     - **Compute `lhs_mark`**: `if rhs_len > 0 { stack[base].1 } else { builder.mark() }`.
     - **Wrap if `Construct`**: if `prod.recipe` is `TreeRecipe::Construct { kind, .. }`, call `builder.wrap(lhs_mark, kind)`.
     - **Pop & Goto**: `stack.truncate(base)`; `top_state = stack.last().0`; `goto_state = goto[top_state * num_nonterminals + prod.lhs]`; `stack.push((goto_state, lhs_mark))`.
     - *(Fast path)*: When `rhs_len == 1 && slots.is_empty() && Transparent`, you only need to overwrite `stack[len - 1].0 = goto(stack[len - 2].0, prod.lhs)` without touching `TreeBuilder`!
   - **`ACCEPT`**:
     - Return `builder.finish_top()`.
   - **`ERROR`**:
     - Build `ParseError` (`code: "E_PARSE_UNEXPECTED"`, `expected` = all columns in `action[state]` with non-`Error` action, `rules` = `state_contexts[state]` mapped to rule names).
     - In strict mode: return `Err(err)`.
     - In recovering mode:
       1. Stop if `errors.len() >= options.max_errors`; otherwise record `err`.
       2. If `ops_without_advance < 16`, search `stack` top-down for the deepest frame `(depth, st)` having a nonterminal `nt` with `goto(st, nt) = gs` where `action(gs, col) != Error`. If found, truncate `stack` to `depth + 1`, wrap `pending[err_mark..]` in `NodeKind::Error`, push `(gs, err_mark)`, increment `ops_without_advance`, and continue.
       3. Otherwise, if not at EOF, wrap the offending token in `NodeKind::Error`, advance `pos += 1`, reset `ops_without_advance = 0`, and continue.
       4. At EOF with no recovery move, break, wrap any remaining tokens in `NodeKind::Error`, and return `ParseReport`.

---

## 8. Implementing the RNGLR Emitter (`GlrPlan`)

`GlrPlan` encodes generalized right-nulled LR parsing over the IELR(1) automaton (`EngineKind::Glr`):

- **Compact encoding**: Action entries use a 3-bit tag at bit 29 (`GLR_ACTION_TAG_SHIFT`: `Error`, `Shift`, `Reduce(rn_id)`, `Accept`, `Multi(conflict_range_idx)`). Backends can pack `ACTION`/`CONFLICT_ACTIONS` into `u16` when `num_states`, `rn_reductions.len()`, and `conflict_ranges.len()` are all `< 8,192`.
- **Execution model**:
  - Maintain a Graph-Structured Stack (`gss`), right-nulled reduction entries (`rn_reductions` with precomputed epsilon tail pools `eps_tail_pool`, `eps_nodes`, `eps_families`), and a Shared Packed Parse Forest (`sppf`).
  - *(Fast path)*: When no epsilon node is ambiguous (`!has_ambiguous_eps`), a backend may run a deterministic single-head LR loop (`try_parse_deterministic`) and fall back zero-copy via `into_tokens()` on encountering `Multi` or `Error`.
  - **Strict ambiguity**: Walk the accepted SPPF (and any referenced `EPS_NODES`) and raise `ParseError { code: "E_PARSE_AMBIGUOUS", .. }` if any node has multiple families or a cycle.
  - **Recovering mode**: Record `E_PARSE_AMBIGUOUS` (within `options.max_errors`), skip unexpected tokens and reseed frontier states, and materialize the shortest/lowest-`prod_id` derivation (`compute_best_families`).

---

## 9. Implementing the Packrat + Pratt Emitter (`PackratPlan`)

`PackratPlan` encodes ordered-choice memoized recursive descent with embedded Pratt parsing (`EngineKind::Packrat`):

- **Memoization contract**: Key entries on `(rule_or_op_id, pos)` (plus `min_bp` for Pratt rules) and cache `Fail` or the slice of `Edge`s pushed to `TreeBuilder::pending` during a match (`pending_slice` -> `push_edge` replay). In recovery mode, read/write memo entries only while speculative or when no recovery error occurred inside the call (`!RECOVERING || speculative_depth > 0 || errors.len() == errors_before`).
- **Operations (`PackratOp`)**: Lower `StartNode`/`FinishNode`, `TagField`, `Expect`, `Call`, `OrderedChoice` (backtracking on failure via `truncate_pending`), `Optional`, greedy non-advancing-guarded `Repeat`, and `Pratt(OpRuleId)` (same `nud`/`led`/`E_PARSE_NONASSOC` semantics as `PredictivePlan`).
- **Backends optimization tips**:
  - Compute `(nullable, FIRST_1)` over `PackratPlan` to emit `match peek0()` dispatch for `OrderedChoice`, `Optional`, `Repeat`, Pratt `nud`, and Pratt `led`.
  - Skip memoizing non-recursive `start` rules.
  - Compile two strict error modes (fast path without expected-token tracking; cold second pass reusing `into_tokens()` on error) to avoid allocation on valid parses while preserving furthest-failure diagnostics (`E_PARSE_UNEXPECTED`, `E_PARSE_NONASSOC`, `E_PARSE_TRAILING`).

---

## 10. Implementing the Typed AST Layer (`Schema`)

Iterate over `compiled.schema.types`:

### `TypeDef::Struct(s)`

Emit a lightweight wrapper around `Node` (a value/struct/class with `span()`, `text()`, `node()`) and one getter per `field in &s.fields`:

- `(FieldType::Token, Cardinality::One)` -> string (`child_token(field)` with `""` fallback on error-recovered trees)
- `(FieldType::Token, Cardinality::Optional)` -> optional/nullable string (`child_token(field)`)
- `(FieldType::Token, Cardinality::Many | OneOrMore)` -> iterator/sequence/list of strings (`child_tokens(field)`)
- `(FieldType::Node(target), Cardinality::One)` -> `<Target>` (`child_node(field)` wrapped in `<Target>`, falling back to `self.node` on error-recovered trees so it never panics)
- `(FieldType::Node(target), Cardinality::Optional)` -> optional/nullable `<Target>`
- `(FieldType::Node(target), Cardinality::Many | OneOrMore)` -> iterator/sequence/list of `<Target>`

### `TypeDef::Enum(e)`

Emit:

1. Outer wrapper `<Enum>` around `Node` with `span()`, `text()`, `node()`, and `kind() -> <Enum>Kind`.
2. Sum type / tagged union / sealed class `<Enum>Kind` with:
   - One variant per `v in &e.variants`:
     - `VariantKind::Inline { .. }` wraps `<Enum><Variant>`
     - `VariantKind::Delegate { target_type, .. }` wraps `<TargetType>` directly (zero wrapper node!)
   - A catch-all `ErrorVariant(Node)` for error-recovered subtrees.
3. Wrapper structs for every `VariantKind::Inline` variant (using the exact same struct emitter as `TypeDef::Struct`).

#### Handling Transitive & Recursive Delegating Variants in `kind()`

Pay close attention to `emit/rust/ast.rs::emit_enum_type`:

- An enum's `kind()` dispatches on `self.node.kind()` (its CST `NodeKind`).
- For an **inline** variant, match its single `node_kind`.
- For a **delegating** variant pointing to `target_type`, recursively collect **all reachable non-Error `NodeKindId`s** through `target_type` (stopping cycles with a `visited: FxHashSet<TypeId>` seeded with the current enum's own `TypeId`!).
- **Crucial detail**: Pre-collect all direct inline `NodeKindId`s of the current enum and exclude them from delegate matches, so a mutually recursive delegate can never steal the enum's own direct inline variants!

---

## 11. Conformance & Verification Checklist

Every new backend should have a test suite (modeled on `crates/ehwaz/src/emit/rust/mod.rs` and `crates/ehwaz/tests/conformance.rs`) that compiles and executes generated code with the target's real toolchain and verifies:

- [ ] **Clean compilation**: Generated code compiles with zero warnings under strict compiler flags, both as a library and when referenced from an empty main entrypoint.
- [ ] **Cross-engine & interpreter S-expr parity**: On unambiguous valid inputs across all supported engines (`ll`, `lalr`, `ielr`, `glr`, `packrat`), `generated(E).format_sexpr() == ehwaz::format_sexpr(interpret(E))` and matches across engines wherever strategies accept the grammar cleanly.
- [ ] **Full operator precedence matrix**: Unary prefix, postfix (`Call`, `Index`), left-assoc, right-assoc (`2^3^4`), coupled right+prefix (`-2^2` vs `2^-3` vs `-2^-3^4`), nonassoc rejection (`a < b < c`, `a < b <= c`), and right-assoc ternary (`a ? b : c ? d : e`).
- [ ] **IELR(1), RNGLR & Packrat specifics**: `LR(1) \ LALR(1)` splitting (IELR), hidden left recursion and strict `E_PARSE_AMBIGUOUS` (RNGLR), ordered-choice precedence & linear-time backtracking / deep recursion (Packrat).
- [ ] **Trivia & skip channels**: `skip` tokens absent from `tokens`; `trivia` tokens present in `tokens` with `is_trivia == true` and omitted from `format_sexpr()`.
- [ ] **Delegating variants & `inline` field forwarding**: Multi-hop delegating enums dispatch cleanly; `inline` rules forward fields without emitting extra CST nodes.
- [ ] **Identifier hygiene & raw S-expr names**: Grammar using target keywords, built-in method names (`span`, `text`, `node`), and runtime type names (`Tree`, `Node`, `TokenKind`, `EOF`, `Error`, `None`) compiles cleanly while `format_sexpr()` prints unmodified raw grammar names.
- [ ] **Multibyte UTF-8**: Lexing Unicode identifiers/strings and rejecting unexpected multibyte characters (e.g. `🚀`) produces valid character boundaries and accurate 1-based `(line, col)` without panicking.
- [ ] **Empty grammar & OpStruct**: `start empty = ;` (zero terminals, zero fields) and untagged precedence rules (`OpStruct`) compile and run.
- [ ] **Error recovery & `max_errors: 0`**: Malformed and truncated inputs terminate without panicking, respect `RecoveryOptions.max_errors` (including returning `0` errors when `max_errors == 0`), and allow safe traversal of `report.root()`.
- [ ] **Scalability**: Grammars with `> 1000` LR states and `> 1000` productions compile and run without hitting table-encoding or bytecode-size limits.
