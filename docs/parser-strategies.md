# Developing & Understanding Parser Strategies

One of Ehwaz v2's defining architectural principles is **engine independence**: the same `.ehwaz` grammar, `Hir`, `LexPlan`, `Schema`, and `TreePlan` drive multiple parsing strategies, and every strategy is required to produce **identical CSTs** (as measured by canonical `format_sexpr()`) on all valid inputs.

This guide explains how Ehwaz's five built-in strategies—**LL(k) + Pratt**, **LALR(1)**, **IELR(1)**, **RNGLR**, and **Packrat + Pratt**—work internally, how to choose between them, and how to design and integrate an additional parsing strategy (such as Earley, GLL, CYK, or LR(k)).

---

## 1. The Strategy Contract

Every parser strategy sits between the shared middle-end and the execution/emission layer:

```text
Inputs:  (&Hir, &GrammarFacts, &Schema, &TreePlan)
Output:  Result<StrategyPlan, Diagnostics>   (wrapped as an EnginePlan variant)
```

Every strategy **must** satisfy five invariants:

1. **Exact `TreePlan` adherence**:
   - Emit `TreeRecipe::Construct { kind, .. }` nodes for struct rules (`trees.rule_node_kind(rule)`), inline enum variants (`trees.variant_node_kind(rule, arm)`), inline op atoms (`trees.atom_node_kind(op, idx)`), and op tier arms (`trees.op_arm_recipe(op, tier, arm)`).
   - Emit **zero** wrapper nodes for `inline` rules, delegating enum variants, and `TreeRecipe::Transparent` recipes.
   - Preserve exact field-edge labels (`FieldId`) with **write-once** semantics (`tag_range` never overwrites an existing inner label).
2. **Exact operator-precedence semantics**:
   - Tiers `0..T` in `OpRule::tiers` are ordered tightest to loosest.
   - `prefix`, `postfix`, `left`, `right`, `nonassoc` (unary, binary, and ternary, with ternary `mid` parsed at loosest precedence `expr`) must produce identical parse trees across strategies.
   - Coupled `right`-associative + contiguous looser `prefix` tiers (e.g. `^` tighter than unary `-`) must parse `-2 ^ 2` as `-(2 ^ 2)` and `2 ^ -3` as `2 ^ (-3)`.
   - Chaining operators in the same `nonassoc` tier must be rejected.
3. **Channel discipline**:
   - Parse over non-trivia tokens only while preserving original indices into `Tree::tokens` (where `trivia` tokens remain stored with `trivia_mask[i] == true`).
4. **Strict & recovering execution**:
   - Strict mode returns the first `ParseError` (including trailing tokens before EOF).
   - Recovering mode always terminates without panicking, caps recorded errors with `RecoveryOptions.max_errors`, wraps skipped/broken regions in `NodeKindId(0)` (`Error`), and returns a valid `Tree<'src>`.
5. **Deterministic diagnostics**:
   - Compile-time grammar rejections (conflicts, unsupported recursion, capacity limits) emit clear `Diagnostic`s with primary/secondary spans and concrete counterexample witnesses.

---

## 2. Built-in Strategy 1: LL(k) + Pratt (`analysis::ll_k`, `engine::ll`)

### Phase A: Grammar Facts (`analysis::facts`)

`compute_facts(&hir)` computes bit-vector fixed points over all rules:

- `nullable`, `productive`, `reachable` (`FixedBitSet` indexed by `RuleId`)
- `first1`, `follow1` (`Vec<FixedBitSet>` with `eof_bit = hir.terminals.len()`)
- `left_recursive_cycles`: directed left-corner graph over EBNF rules and `OpRule::atoms` (**deliberately excluding** `OpRule::tiers`, which Pratt handles iteratively!). Any cycle in this graph is reported as `E_LL_LEFT_RECURSION`.

### Phase B: Per-Decision Auto-`k` Lookahead (`analysis::ll_k`)

`analyze_ll(hir, facts, DEFAULT_MAX_K /* 4 */)` performs:

1. **Sanity gates**: Rejects reachable unproductive rules (`E_GRAMMAR_UNPRODUCTIVE`), warns on unreachable rules (`W_GRAMMAR_UNREACHABLE`), and rejects left-recursive cycles (`E_LL_LEFT_RECURSION`).
2. **On-demand prefix-restricted continuation-threaded analysis**:
   - Walks every reachable rule maintaining a suffix continuation stack `tail: &[ContItem]` (`Expr`, `Star`, `Opt`, `Rule`) backed by a precomputed inverted caller graph so that nullable arms and loop-exit conditions expand caller continuations **on demand only along colliding lookahead prefixes**—avoiding Cartesian-product `FIRST_k` / `FOLLOW_k` table blowup on large grammars (e.g., Rust's 223-rule / 116-terminal grammar analyzes in <0.5s).
   - For each `ExprKind::Alt` (alternatives) and non-exact `ExprKind::Repeat` (continue vs. exit), steps depth `1..=max_k` only on tokens owned by multiple active arms.
   - Supports token adjacency (`~` -> `LlOp::Adjacent`) and single-terminal / flat terminal-alternation lookahead predicates (`&T`, `!T`, `&(A | B)`, `!(A | B)` -> `LlOp::AndTerms` / `LlOp::NotTerms`), filtering `FIRST_1` and stepping continuations soundly while rejecting general multi-token/non-terminal predicates with `E_ENGINE_UNSUPPORTED_FEATURE`.
   - Stops at the **smallest `k`** where all arms (or continue vs. exit) have pairwise disjoint lookahead tuple sets.
   - Preserves **short tuples** terminating at `LookaheadSym::Eof` (for example, at `k = 2`, `[IDENT, Eof]` is distinct from `[IDENT, COLON]`).
   - If conflict persists at `k = max_k`, emits `E_LL_CONFLICT` with the exact conflicting lookahead tuple witness.
3. **Pratt `nud` / `led` & Multi-token External `FOLLOW` analysis**:
   - **`nud` arms** (all `atoms` + all `Prefix` arms across tiers): finds minimal `nud_k` (`1..=4`) making `nud` lookahead sets disjoint.
   - **`led` arms** (all `Postfix`, `Binary`, `Ternary` arms across tiers): finds minimal `led_k` (`1..=4`) making `led` lookahead sets disjoint.
   - **External `FOLLOW` check (`StepItem::ExitOpExternal`)**: Computes external `FOLLOW_1` of the precedence rule excluding its own internal `Postfix`/`Binary`/`Ternary` `lhs` transitions (while *including* ternary's `second` delimiter `:` since `mid` is parsed at `bp = 0`). When any `led` arm's `FIRST_1` overlaps external `FOLLOW_1`, an explicit external-exit arm is included in `led`'s LL(k) resolution so multi-token external operators (such as `>>=` / `+=` outside Pratt vs. `>` / `>=` / `>>` / `+` inside Pratt) resolve cleanly up to `k = max_k`; genuine conflicts that persist at `max_k` emit `E_LL_OP_FOLLOW_CONFLICT`.

### Phase C: Lowering to `PredictivePlan` (`engine::ll`)

`build_ll_plan` translates each rule into a compact instruction sequence `Vec<LlOp>` and each `OpRule` into a `PrattPlan`:

- **Binding power assignment** (for `tier_count = op_rule.tiers.len()`, max 254 tiers so `p + 1` fits in `u8`; `E_LL_TOO_MANY_TIERS` otherwise):
  For tier index `t` (`0` = tightest, `tier_count - 1` = loosest), let `p = (tier_count - t) as u8`:

| Tier Fixity | `bp` / `(lbp, rbp)` | `nonassoc` | Behavior |
|---|---|---|---|
| `Prefix` | `bp = p` | — | Always dispatched in `nud` regardless of caller's `min_bp`; parses operand at `min_bp = p`. Thus a looser prefix `-` (`p = 3`) inside a tighter right-assoc `^` (`rbp = 4`) is still accepted in `nud` (`2 ^ -3`), while `-2 ^ 2` parses `2 ^ 2` inside `-` (`lbp(^) = 4 >= 3`)! |
| `Postfix` | `(p, p + 1)` | `false` | Consumes suffix while `p >= min_bp` |
| `Left` | `(p, p + 1)` | `false` | Right operand rejects same tier (`p < p + 1`), producing left-associative trees |
| `Right` | `(p, p)` | `false` | Right operand accepts same tier (`p >= p`), producing right-associative trees |
| `Nonassoc` | `(p, p + 1)` | `true` | Runtime tracks `locked_nonassoc = Some(tier_id)` in the `led` loop and raises `E_PARSE_NONASSOC` if another arm from the same `tier_id` appears immediately |

---

## 3. Built-in Strategy 2: LALR(1) (`engine::lr`)

`build_lr_plan` compiles `Hir` + `TreePlan` in three clean stages:

### Stage 1: BNF Lowering & Structural Precedence Stratification (`engine::lr::bnf`)

`lower_to_bnf` flattens all reachable rules from `hir.start_rule` into pure context-free productions (`BnfGrammar`) with attached `TreeRecipe`s:

- **Augmented start**: Nonterminal `0` is always `__start -> start_rule` (transparent).
- **EBNF repeats use left recursion** for `O(1)` LR stack depth:
  - `e?`: `opt -> e | ε`
  - `e*`: `star -> star e | ε` (with `SlotRecipe` indices shifted by `+1` via `shift_slots`!)
  - `e+`: `plus -> plus e | e`
  - Bounded repeats `{min, max}`: `min` concatenated copies followed by `max - min` optional helpers (or `plus` when unbounded).
- **Structural Precedence Stratification**:
  Rather than generating an ambiguous `E -> E op E` grammar and patching shift/reduce conflicts with `%left`/`%right` precedence hacks, Ehwaz stratifies every `OpRule` with `T` tiers into an **unambiguous** cascade of nonterminals:
  - `atom_nt` (`rule::atom`) holds all base atoms.
  - `tier_nts[0..T-1]` (`rule::tier0 .. rule::tier{T-2}`), and `tier_nts[T-1] == rule_nt` (loosest tier *is* the rule itself).
  - Every tier `t` gets a transparent fallthrough `T_t -> T_{t-1}` (with `T_{-1} = atom_nt`).
  - Operator productions at tier `t` (with `cur = T_t`, `prev = T_{t-1}`):
    - `Prefix`: `cur -> head cur`
    - `Postfix`: `cur -> cur suffix`
    - `Left` binary: `cur -> cur op prev`
    - `Right` binary: `cur -> prev op right_nt`
    - `Nonassoc` binary: `cur -> prev op prev`
    - Ternary: same `(left_nt, right_nt)` as binary, with the middle operand always using `rule_nt` (loosest precedence `expr`).
  - **Coupled Right-assoc + contiguous looser Prefix rule**: If tier `t` is `Right` and tiers `t+1 ..= p_end` are contiguous `Prefix` tiers, `right_nt` is `T_{p_end}` instead of `T_t`. This allows `2 ^ -3` and `-2 ^ -3 ^ 4` without any shift/reduce conflict, matching Pratt's `nud` semantics identically!

### Stage 2: Direct LALR(1) Automaton (`engine::lr::lalr`)

`build_lalr_automaton` implements the Dragon Book Algorithm 4.62 / 4.63 (DeRemer/Pennello-style direct lookahead propagation) directly over LR(0) kernels—**without** ever building the canonical LR(1) state explosion:

1. Compute BNF `nullable` and `FIRST_1` bit-vectors (`FixedBitSet`).
2. Build the LR(0) automaton (`build_lr0_automaton`) storing sorted kernel items `(prod_id, dot)`, `term_shifts`, and `nt_gotos`.
3. For each kernel item `[A -> α . X β]` in state `s`:
   - Fast path when `X` is a terminal: add a direct propagation edge to `[A -> α X . β]` in `goto(s, X)`.
   - General path when `X` is a nonterminal: run LR(1) closure seeded with a synthetic dummy marker `#` (`dummy_bit = num_terminals`). Every real terminal in a shifted closure item becomes a **spontaneous** lookahead on the target kernel item; presence of `#` creates a **propagation edge** from the source kernel item to the target kernel item.
4. Propagate `FixedBitSet` lookahead sets along propagation edges to fixed point with a worklist queue.
5. Expand final state closures once to populate deduplicated `(term_col, prod_id)` reductions and deterministic `context_rules: Vec<RuleId>` (kernel rules first, then closure rules) for rich runtime error messages.

Correctness is mathematically verified in unit tests (`engine::lr::mod::tests`) against an independent **canonical LR(1) -> core-merged LALR(1) oracle**, covering non-SLR grammars, epsilon chains, and LR(1)\LALR(1) conflict detection.

### Stage 3: Table Encoding, CombTable Compression & Witness Counterexamples (`engine::lr::table`, `emit::rust::lr_compress`)

- Encodes `ACTION` into flat row-major `Vec<u32>` (`ACTION_TAG_SHIFT = 30`, supporting up to `2^30 - 1` states and productions) and `GOTO` into `Vec<u32>` (`u32::MAX` sentinel).
- Any shift/reduce or reduce/reduce collision emits `E_LR_CONFLICT`.
- To make conflicts immediately actionable, `table.rs` computes shortest terminal yields for every BNF nonterminal and runs a Dijkstra search (`compute_witness_tree`) over the LR(0) automaton from state 0 to each conflicting state, reconstructing the **shortest witness terminal prefix** leading to the conflict.
- **Exact row-deduplicated CombTable compression (`emit::rust::lr_compress::CombTable`)**: In generated Rust LR (`parser_lr.rs`) and RNGLR (`parser_glr.rs`) parsers, small tables (`num_states <= 256` and `<= 4,096` cells) emit direct 2D arrays, while larger tables automatically pack `ACTION` and `GOTO` via exact row-deduplicated comb (row-displacement) tables (`ROW`, `BASE`, `CHECK`, `DATA`) with monotonic density-bucket first-fit packing and bit-for-bit identical `O(1)` lookup — keeping large real-world grammars (such as PostgreSQL 18's 11,561-state IELR(1) table or C's 1,084-state RNGLR table) compact and fast to compile with `rustc`.

---

## 4. Built-in Strategy 3: IELR(1) (`engine::lr::ielr`)

`build_ielr_plan` shares Stage 1 (`engine::lr::bnf`) and Stage 3 (`engine::lr::table`, `interpret::lr`, `emit::rust::parser_lr`) with LALR(1), swapping Stage 2 for Denny & Malloy's **Inadequacy-Eliminating LR(1)** algorithm (`build_ielr_automaton`):

1. Runs DeRemer/Pennello LALR(1) lookahead propagation first to detect inadequate states (shift/reduce or reduce/reduce conflicts).
2. On conflict-free grammars, returns immediately with **zero** split states (`LrPlan { kind: LrKind::Ielr, lr0_states: num_states, .. }`).
3. On LALR(1)-inadequate states, computes minimal lookahead annotations backwards along predecessor paths, splitting only the LR(0) cores necessary to separate conflicting lookaheads (resolving **LR(1) \ LALR(1)** grammars without canonical LR(1) state explosion).
4. Any conflict that remains even in canonical LR(1) reports `E_LR_CONFLICT` with shortest witness prefixes.

---

## 5. Built-in Strategy 4: RNGLR (`engine::lr::glr`)

`build_glr_plan` builds a **Right-Nulled GLR** table (`GlrPlan`) over the IELR(1) automaton for arbitrary context-free grammars:

- **Right-nulled reductions (`GlrRnReduction`)**: In addition to standard `dot == rhs.len()` reductions, any item `A -> α . β` whose suffix `β` consists strictly of nullable nonterminals emits an RN reduction popping `pop_len = |α|` edges and appending precomputed epsilon SPPF tails (`eps_tail_start..+len` into `EPS_NODES`/`EPS_FAMILIES`). This guarantees termination even on **hidden left recursion**.
- **Conflict cells (`ACTION_MULTI`)**: Cells with multiple shifts/reduces store compact ranges into `conflict_ranges`/`conflict_actions` rather than rejecting conflicts at compile time.
- **Ambiguity, SPPF disambiguation & iterative materialization**: Parses parallel GSS frontiers (`GlrEngine`) into a Shared Packed Parse Forest (`SppfNode`, `SppfFamilyEntry`).
  - **Strict mode**: Evaluates reachable SPPF/epsilon nodes in iterative $O(V + F + E)$ resolution (`resolve_strict_sppf`): when disambiguation annotations (`@prefer` / `@avoid` / `@longest(field)` / `@shortest(field)`) narrow a packed node (or precomputed epsilon node) to a unique acyclic winning family, strict mode selects that winner without error; unresolved ties or cycles return **`E_PARSE_AMBIGUOUS`** with the span and rule name (downstream syntax errors still report `E_PARSE_UNEXPECTED` instead of prematurely failing on resolved local ambiguities). All SPPF materializers (`materialize_sppf_unambiguous`, `materialize_sppf`, `materialize_sppf_hybrid`, `scan_in_place_sppf`, `materialize_eps`) run iteratively on explicit heap stacks so arbitrarily deep left-recursive lists never overflow the call stack.
  - **Recovering mode**: Records `E_PARSE_AMBIGUOUS` (within `max_errors`), handles unexpected dead ends by recording `E_PARSE_UNEXPECTED` and skipping a token while reseeding the frontier, and deterministically picks the best acyclic finite derivation honoring `@prefer`/`@avoid`/`@longest`/`@shortest`, then lowest height and canonical boundary/production tie-breaks (`compute_best_families` + `EPS_CHOICE`).
- **Generated Rust hybrid fast path (`emit::rust::parser_glr`)**:
  - When `!HAS_UNRESOLVED_EPS`, `parse_hybrid` executes a zero-overhead single-stack LR loop (`DetFrame`) directly over `TreeBuilder` (for conflict-free grammars, conflict locals and checks are omitted entirely).
  - When a conflict cell (`ACTION_MULTI`) or a shift-boundary reduction chain reaching a conflict (`COL_HAS_MULTI` + `dry_run_det_at_pos` using a separate `sim_top` buffer) is encountered, `run_local_glr` hands off **in place** without restarting from token 0: `reset_from_det_stack` anchors a single GSS node (`det_base_gss`) on the top deterministic frame in `O(1)`, and `pull_det_frame` lazily promotes older deterministic frames as `SppfNode::DetSlice` edges (carrying token start/end positions for `@longest`/`@shortest`) only as far as reductions actually pop (`O(p)` for `p` promoted frames, constant for bounded local conflicts even on deep right-recursive stacks).
  - Once the local GSS frontier returns to a single linear chain (`frontier.len() == 1`) whose SPPF nodes either have no ambiguity or resolve uniquely via `resolve_strict_chain` (with persistent `resolve_state` memoization), `extract_linear_chain` collapses only the modified suffix back into the deterministic stack while keeping the untouched `TreeBuilder` prefix in place. Unresolved ties keep the local GSS active until parse completion so downstream syntax errors still take precedence over `E_PARSE_AMBIGUOUS`.
  - Full `GlrEngine` remains the fallback for `HAS_UNRESOLVED_EPS`, mid-reduction unexpected errors, or `parse_recovering`.

---

## 6. Built-in Strategy 5: Packrat + Pratt (`engine::packrat`)

`build_packrat_plan` compiles `Hir` and `TreePlan` directly into ordered-choice memoized recursive descent (`PackratPlan`):

- **PEG semantics + `W_PEG_SHADOWED_ARM`**: Alternatives (`A | B`) follow strict first-match ordered choice rather than CFG ambiguity. When an earlier alternative in a regular rule, inline rule, or `OpRule::atoms` is `nullable`, `engine::packrat` emits `W_PEG_SHADOWED_ARM`. Non-`OpRule` left recursion is rejected at compile time with `E_PACKRAT_LEFT_RECURSION`.
- **Embedded Pratt precedence**: Precedence rules (`OpRule`) become `PackratPrattPlan` loops with `u8` binding powers matching LL's exact `nud`/`led`, right-associative ternary, and `E_PARSE_NONASSOC` behavior, nested inside memoized rule calls so rule-level unbounded lookahead (such as TypeScript generics/arrow functions or Kotlin modifiers/function types) avoids exponential re-parsing (see complexity scope below).
- **Generated Rust optimizations (`emit::rust::parser_packrat`)**:
  - Computes `(nullable, FIRST_1, FOLLOW_1)` across `PackratPlan` (including nullable Pratt LED propagation) and bounded `LL(2..=4)` prefix lookahead tries (`build_lookahead_trie_for_prefix`, `refine_arm_group`, `build_body_llk_guard`) to narrow `FIRST_1`-colliding `OrderedChoice`, Pratt `nud`/`led`, and follow-overlapping `Optional`/`Repeat` guards on the strict fast path, sizing EOF sentinels automatically (`1..=4`).
  - Computes dual memo plans (`fast_memo` with `LL(2..=4)` pruning and lazy activation for Pass 1, and selective conservative `FIRST_1` `full_memo` gated on `TRACK_ERRORS` with eager activation for diagnostic and recovery runs) and uses single-emission bitmask/guard dispatch so Pass 1 executes `FIRST_1` + `LL(2..=4)` dispatch without memo overhead on resolved rules, while diagnostic and recovery passes unconditionally execute all alternatives and optional/repeat bodies in exact original PEG order with original-index `speculative_depth` and without duplicating emitted code between execution modes.
  - The fast pass rejects impossible calls to non-nullable rules with small `FIRST_1` sets before probing the memo table. Single-token predicates inspect the current token without constructing a speculative edge.
  - The fast pass caches recent results in up to 512 direct-mapped 16-byte slots. Each bucket advances only to later input positions. If a displaced key is needed again, its recomputed result goes into a growable table and cannot be displaced again. This bounds repeated work without retaining every forward match. Diagnostics and recovery use the growable table alone to preserve failure order. Multi-edge results still reference `memo_edges` via `memo_spans`; total memo memory is not capped.
  - Compiles three monomorphized modes `PackratParser<'src, 'nt, RECOVERING, TRACK_ERRORS>` — `(false, false)`, `(false, true)`, and `(true, true)`: strict mode runs the zero-tracking `LL(2..=4)` fast path `(false, false)` first and only re-runs `(false, true)` (reusing the lexed tokens via `into_tokens()`) on failure to compute the exact furthest failure position, expected tokens, and active rule stack.
  - **Complexity scope & limits**: Memoizing named rules and Pratt invocations guarantees bounded re-entry per `(rule/pratt, pos)` across backtracking choices, eliminating exponential blowup on rule-level recursion. Unmemoized inline repetitions that re-scan overlapping suffixes from distinct starting positions (such as `("a"+ "b" | "a")*` or inline predicate loops `&("c" "a")*`) can still perform `O(n²)` work unless factored into memoized right-recursive rules; separately, deep diagnostic rule-stack snapshots on error paths can also take `O(n²)` total copied rule IDs.

---

## 7. Choosing Among Built-in Strategies

| Use Case | Recommended Engine | Why |
|---|---|---|
| Deterministic `LL(1..=4)` grammars & readable recursive descent | `ll` | Auto-`k` up to `k = 4` with clean single-pass `match self.peek0()` switches |
| LR(1) with left/mutual recursion & minimal tables | `lalr` | Explicit stack (`O(1)` repeats), structural operator precedence, compact `u16` tables |
| Grammar is `LR(1) \ LALR(1)` (mysterious lookahead reduce/reduce conflicts) | `ielr` | Splits only conflicting LALR states while staying identical to LALR everywhere else |
| Hidden left recursion, unbounded lookahead, or ambiguous-grammar validation | `glr` | Right-nulled GSS + SPPF handles general CFGs and rejects multi-parse inputs with `E_PARSE_AMBIGUOUS` |
| Unbounded PEG ordered-choice lookahead (TypeScript/Kotlin-like syntax) without `LR(1)` refactoring | `packrat` | Memoized PEG backtracking + Pratt expressions (bounded per-rule/position re-entry) |
| Grammar portability check | `ehwaz check --engine all` | Verifies grammar acceptance cleanly across all five engines |

---

## 8. Step-by-Step Guide: Implementing a New Parser Strategy

Suppose you want to add another strategy—for example, **Earley**, **GLL**, **CYK**, or **LR(k)**. Follow these steps:

### Step 1: Define the Plan Types (`crates/ehwaz/src/plan.rs`)

1. Add a variant to `EngineKind` (e.g., `EngineKind::Glr`).
2. Define a self-contained, serializable/inspectable plan struct (e.g., `pub struct GlrPlan { ... }`) using only arena IDs, `TreeRecipe`s, and flat arrays/vectors—never references to `Hir` AST internals that backends shouldn't have to re-analyze.
3. Add the variant to `EnginePlan` (e.g., `EnginePlan::Glr(GlrPlan)`).

### Step 2: Implement the Strategy Planner (`crates/ehwaz/src/engine/<strategy>.rs`)

1. Create `crates/ehwaz/src/engine/<strategy>.rs` (or a subdirectory like `engine/lr/`) and export it from `crates/ehwaz/src/engine/mod.rs`.
2. Expose `pub fn build_<strategy>_plan(hir: &Hir, facts: &GrammarFacts, schema: &Schema, trees: &TreePlan) -> Result<<Strategy>Plan, Diagnostics>`.
3. Reuse existing building blocks wherever possible:
   - `analysis::facts::compute_facts` for `nullable`, `productive`, `reachable`, `first1`, `follow1`, `left_recursive_cycles`.
   - `analysis::ll_k::{expr_first_k, seq_first_k}` for multi-token lookahead utilities.
   - `engine::lr::bnf` if your strategy operates on BNF (e.g., GLR, IELR(1), Earley, CYK)—note how `bnf.rs` already handles structural precedence stratification, `inline` transparency, and `SlotRecipe` shifting!
4. Emit descriptive `Diagnostic`s with a dedicated prefix (e.g. `E_GLR_*`) and spans pointing back to `hir.rules[rid].span` / `hir.exprs[eid].span`.

### Step 3: Wire `compile_engine` (`crates/ehwaz/src/lib.rs`)

Add the new match arm in `compile_engine` inside `crates/ehwaz/src/lib.rs`. Decide whether `check_source` with empty `engines` should continue defaulting to `[Ll, Lalr]` or include the new engine.

### Step 4: Implement the Reference Interpreter (`crates/ehwaz/src/interpret/<strategy>.rs`)

1. Add `crates/ehwaz/src/interpret/<strategy>.rs` implementing:
   - `parse_<strategy>(compiled, plan, source, lex) -> Result<Tree<'src>, ParseError>`
   - `parse_<strategy>_recovering(compiled, plan, source, lex, max_errors) -> ParseReport<'src>`
2. Build trees strictly through `crate::cst::TreeBuilder` using the exact `TreeRecipe`s in your plan.
3. Dispatch to it in `crates/ehwaz/src/interpret/mod.rs`.
4. **Why write the interpreter first?** It lets you immediately test 100% CST parity against `interpret::ll` and `interpret::lr` via `ehwaz::format_sexpr` before writing a single line of target codegen!

### Step 5: Implement Target Codegen (`crates/ehwaz/src/emit/<target>/parser_<strategy>.rs`)

1. Add `parser_<strategy>.rs` to `crates/ehwaz/src/emit/rust/` (and any other targets).
2. Validate the new `EnginePlan` variant in `emit/rust/mod.rs::validate_plan`.
3. Dispatch on `EnginePlan::<Strategy>(plan)` in `emit/rust/mod.rs::emit_rust`.
4. Expose the exact same generated public surface (`parse`, `parse_recovering`, `Parsed`, `ParseReport`, `RecoveryOptions`, `ParseError`, `Tree`, `Node`, typed AST wrappers) so callers can switch engines with a single CLI flag and zero application code changes.

### Step 6: Wire CLI & Inspector (`crates/ehwaz-cli/src/main.rs`)

1. Add the variant to `EngineCli` and `From<EngineCli> for EngineKind`.
2. Add a branch in `write_states` so `ehwaz inspect --states --engine <strategy>` prints meaningful strategy metrics.

### Step 7: Verify Parity & Stress Tests

Extend `crates/ehwaz/tests/conformance.rs` and unit tests:

- **S-expression parity**: Verify `interpret(<strategy>) == generated_rust(<strategy>) == interpret(LL/LALR)` on the full operator precedence matrix, JSON, language/delegates/trivia, JavaScript, LL(2) guarded cycle, and keyword-hygiene grammars.
- **Ambiguity/conflict behavior**: Document and test how the new strategy resolves or reports conflicts (e.g., GLR forest/disambiguation vs. IELR(1) split states).
- **Recovery & termination**: Fuzz/malformed inputs must never panic or infinite-loop and must honor `RecoveryOptions.max_errors`.
- **Scaling**: Verify large grammars (`> 1000` rules/states) and large inputs do not overflow index widths or stack space.
