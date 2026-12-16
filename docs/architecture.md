# Architecture, Pipeline & IR

Ehwaz v2 is structured around a strict **separation of concerns**:

1. **Syntax & Lowering** (`syntax`, `hir`, `stdlib`) resolve imports, expand fragments, monomorphize rule templates, and recognize operator-precedence structures into a strategy-independent **HIR**.
2. **Shared Middle-End** (`lex`, `analysis::facts`, `schema`) compiles a single maximal-munch lexer DFA, computes grammar-wide dataflow facts, and infers the **public AST `Schema` and CST `TreePlan`** *before* any parser strategy runs.
3. **Pluggable Parser Strategies** (`analysis::ll_k` + `engine::ll`, `engine::lr`, `engine::packrat`) lower the shared `Hir` + `TreePlan` into an `EnginePlan` (`Predictive`, `Lr` for LALR(1)/IELR(1), `Glr` for RNGLR, or `Packrat`).
4. **Execution & Code Generation** (`interpret`, `emit`) consume `CompiledGrammar` (and its collected `warnings`) to either interpret sample inputs directly or emit standalone zero-dependency target source code.

Because `Schema` and `TreePlan` are computed upstream of all engines, **every strategy and every backend produces identical CSTs and typed ASTs** for any valid input.

---

## 1. Compiler Pipeline

```text
  .ehwaz source (+ imports via SourceProvider)
       │
       ▼
  syntax::{lexer, parser}       ──► GrammarFile AST (+ Comments for syntax::fmt)
       │
       ▼
  hir::lower_grammar            ──► Hir (resolved rules, terminals, fragments, op_rules, fields)
       │
       ├──► lex::compile_lex_plan    ──► LexPlan (single ModeDfa + terminal table)
       ├──► analysis::compute_facts  ──► GrammarFacts (nullable, productive, reachable, FIRST1, FOLLOW1, cycles)
       └──► schema::infer_schema     ──► (Schema, TreePlan) (types, node_kinds, recipes)
                                               │
     ┌─────────────────────┬───────────────────┴──┬──────────────────────┐
     ▼ (Ll)                ▼ (Lalr | Ielr)        ▼ (Glr)                ▼ (Packrat)
 analysis::analyze_ll  engine::lr::             engine::lr::         engine::packrat::
 + engine::ll          build_{lr,ielr}_plan     build_glr_plan       build_packrat_plan
     │                     │                      │                      │
     ▼                     ▼                      ▼                      ▼
 EnginePlan::          EnginePlan::             EnginePlan::         EnginePlan::
  Predictive            Lr (Lalr|Ielr)           Glr (RNGLR)          Packrat
     └─────────────────────┴──────────────────────┴──────────────────────┘
                                               │
                                               ▼
                                   CompiledGrammar (+ warnings)
                           ┌───────────────────┴───────────────────┐
                           ▼                                       ▼
                 interpret::{parse,                      emit::rust::emit_rust
                  parse_recovering}                       (and future targets)
```

---

## 2. Workspace & Module Map

```text
crates/
├── ehwaz/src/
│   ├── lib.rs                 # Public API (compile_source, check_source, format_source, parse_source*, emit_rust)
│   ├── arena.rs               # Arena<Id, T> + 16 strongly-typed u32 newtype IDs
│   ├── span.rs                # Span, SourceFile, SourceMap, SourceProvider (Fs & Memory)
│   ├── diagnostic.rs          # Diagnostic, Diagnostics (human ANSI/plain & JSON rendering)
│   ├── cst.rs                 # Shared runtime Tree<'src>, TreeBuilder, format_sexpr
│   ├── stdlib.rs              # Built-in std.* terminals and rule templates
│   ├── plan.rs                # CompiledGrammar (+ warnings), LexPlan, PredictivePlan, LrPlan (LrKind), GlrPlan, PackratPlan, EngineKind
│   ├── syntax/
│   │   ├── ast.rs             # Surface GrammarFile AST
│   │   ├── lexer.rs           # .ehwaz grammar lexer (string/regex/comment lexing, newline tracking)
│   │   ├── parser.rs          # .ehwaz recursive-descent parser with ASI and error recovery
│   │   └── fmt.rs             # Canonical idempotent .ehwaz formatter
│   ├── hir/
│   │   ├── types.rs           # Hir, Terminal, Fragment, Rule, Expr, OpRule, OpTier, OpForm
│   │   └── lower.rs           # 6-pass lowering: imports, fragments, terminals, channels, monomorphization, start
│   ├── lex/
│   │   └── dfa.rs             # regex-automata dense anchored DFA -> compact ModeDfa with byte classes
│   ├── analysis/
│   │   ├── types.rs           # GrammarFacts, DecisionAnalysis, OpRuleAnalysis, LlAnalysis (+ warnings)
│   │   ├── facts.rs           # Fixed-point nullable/productive/reachable/FIRST1/FOLLOW1 & left-recursion cycles
│   │   └── ll_k.rs            # Per-decision auto-k LL(k) (k <= 4), Pratt nud/led & external FOLLOW checks
│   ├── schema/
│   │   ├── types.rs           # Schema, TypeDef, StructDef, EnumDef, VariantKind, Cardinality, TreePlan, TreeRecipe
│   │   └── infer.rs           # Two-pass AST schema inference + CST recipe construction
│   ├── engine/
│   │   ├── ll.rs              # Lowers Hir + LlAnalysis + TreePlan -> PredictivePlan (LlOp + PrattPlan)
│   │   ├── packrat.rs         # Lowers Hir + TreePlan -> PackratPlan (ordered choice, Pratt, W_PEG_SHADOWED_ARM)
│   │   └── lr/
│   │       ├── mod.rs         # build_lr_plan, build_ielr_plan, build_glr_plan + canonical LR(1)-merged test oracle
│   │       ├── bnf.rs         # EBNF & structural precedence stratification -> BnfGrammar
│   │       ├── lalr.rs        # Direct DeRemer/Dragon-Book Alg 4.62/4.63 LALR(1) lookahead propagation
│   │       ├── ielr.rs        # Denny & Malloy minimal LR(1) state splitting (IELR(1))
│   │       ├── glr.rs         # RNGLR table & ε-SPPF builder over the IELR(1) automaton
│   │       └── table.rs       # Bit-tagged ACTION/GOTO encoding + Dijkstra shortest witness counterexamples
│   ├── interpret/
│   │   ├── mod.rs             # Strategy-dispatching interpreter (strict + recovering)
│   │   ├── types.rs           # ParseError, RecoveryOptions, ParseReport
│   │   ├── lex.rs             # ModeDfa interpreter (strict + recovering)
│   │   ├── ll.rs              # PredictivePlan (LL + Pratt) interpreter
│   │   ├── lr.rs              # LrPlan (LALR(1) / IELR(1)) shift/reduce interpreter
│   │   ├── glr.rs             # GlrPlan RNGLR (GSS + SPPF) interpreter
│   │   └── packrat.rs         # PackratPlan memoized recursive-descent + Pratt interpreter
│   └── emit/
│       ├── symbols.rs         # Language-aware SymbolAllocator, NameCase normalization, keyword & string escaping
│       └── rust/
│           ├── mod.rs         # Plan validation and direct Rust source emission (no syn/prettyplease runtime deps)
│           ├── names.rs       # Per-scope RustNames allocation
│           ├── cst.rs         # TokenKind, NodeKind, FieldId, Tree, Node, TreeBuilder, ParseError, ParseReport
│           ├── lexer.rs       # Byte-class DFA tables, LEX_START_ACTION fast path, streaming Lexer
│           ├── ast.rs         # Parsed, zero-copy Struct/Enum/Iterator wrappers
│           ├── parser_ll.rs   # Monomorphized LlParser<'src, const RECOVERING: bool> + Pratt loops
│           ├── parser_lr.rs   # Compact u16/u32 ACTION/GOTO tables + LR driver (LALR(1) & IELR(1))
│           ├── parser_glr.rs  # Compact u16/u32 RNGLR tables, deterministic fast path + pooled GlrEngine
│           └── parser_packrat.rs # Two-pass PackratParser + FIRST_1 dispatch + 16-byte MemoSlot table + Pratt
└── ehwaz-cli/src/
    └── main.rs                # clap CLI: generate, check, fmt, parse, inspect
```

---

## 3. Core Data Structures & Invariants

### Arena IDs (`arena.rs`)

All compiler entities live in contiguous `Arena<Id, T>` vectors indexed by zero-cost `u32` newtypes implementing `Idx`:

`FileId`, `RuleId`, `TermId`, `FragmentId`, `ExprId`, `FieldId`, `VariantId`, `NodeKindId`, `OpRuleId`, `TierId`, `OpArmId`, `ProductionId`, `DecisionId`, `StateId`, `ModeId`, `TypeId`.

- `Id::INVALID` is `u32::MAX`.
- `FieldId::NONE` is `u32::MAX` (sentinel for an unlabeled syntax child edge).

### `Hir` (`hir/types.rs`)

Produced by `hir::lower_grammar` in 6 deterministic passes:

1. Collect `use std.*`, terminals, fragments, rules, templates, and channels across all transitively imported files (root file placed first).
2. Expand all `fragment` regexes (detecting cycles `E2012` and preserving flag differences).
3. Finalize named terminals (literals priority `200`, user regexes priority `100`; `std` terminals carry `50` or `60`).
4. Assign `skip` and `trivia` channels (rejecting conflicts `E2015`).
5. Lower rule bodies: deduplicate inline literals (`__lit_N`) and inline regexes (`__re_N`), monomorphize parameterized templates on demand (memoized by `(template_name, Vec<CanonExpr>)`), and classify precedence rule arms into `OpForm::{Prefix, Postfix, Binary, Ternary}`.
6. Resolve `start_rule` (explicit `start`, else first non-inline rule in root file, else first non-inline rule anywhere).

### `LexPlan` & `ModeDfa` (`plan.rs`, `lex/dfa.rs`)

- Compiles all `hir.terminals` together into one anchored `regex-automata` dense DFA (`StartKind::Anchored`, `MatchKind::All`).
- Maps all 256 byte values through equivalence classes `classes: [u8; 256]` (`1 <= class_count <= 256`) to compress the transition table `transitions[state * class_count + cls]`.
- **State numbering invariants**:
  - `dead == 0` always; `accept[0] == 0`; row 0 transitions all point back to `0`.
  - `start == 1` for non-empty DFAs (or `0` when the terminal set is empty / dead).
  - `accept[state]` is `0` for non-accepting states, or `(term_idx as u16) + 1` for the winning `TermId`.
  - `eof_kind == terminals.len() as u16`.
- Validates that no terminal matches empty input (`E_LEX_EMPTY_MATCH`), no terminal uses `\b`/`\B` (`E_LEX_WORD_BOUNDARY`), and no accepting DFA state has an unresolved equal-`(priority, is_literal)` tie (`E_LEX_AMBIGUOUS`).

### `Schema` & `TreePlan` (`schema/types.rs`, `schema/infer.rs`)

Inferred in two passes:

- **Pass 1 (Type & NodeKind allocation)**:
  - `NodeKindId(0)` is **always** `"Error"` (`NodeOrigin::Error`).
  - `inline` rules get no `TypeId` and `TreeRecipe::transparent()`.
  - Tagged EBNF/Op rules allocate a `TypeDef::Enum`: each bare reference to a non-inline rule becomes `VariantKind::Delegate { target_rule, target_type }` (zero-wrapper, `None` node kind); all other arms become `VariantKind::Inline` with `NodeKind` named `<RulePascal><VariantPascal>`.
  - Untagged EBNF/Op rules allocate a `TypeDef::Struct` with `NodeKind` named `<RulePascal>`.
  - Terminal `NodeKind`s are appended at the end (`term_to_node_kind`).
- **Pass 2 (Field inference)**:
  - Walks each struct/variant expression, forwarding fields transparently through `inline` rules, checking label validity and type homogeneity, and computing `Cardinality` (`One`, `Optional`, `Many`, `OneOrMore`).
- **`TreePlan`** records the strategy-independent construction recipes:
  - `rule_recipes: Vec<TreeRecipe>` (`Construct { kind, slots }` or `Transparent { slots }`)
  - `variant_node_kinds[rule_id][arm_idx]`
  - `atom_node_kinds[op_rule_id][atom_idx]`
  - `op_arm_recipes[op_rule_id][tier_idx][arm_idx]`

### Shared CST (`cst.rs`) & Cross-Engine Conformance Contract

All parsers build the same flat arena `Tree<'src>`:

- `tokens: Vec<Token>` (`kind: u16`, `start: u32`, `end: u32`) + parallel `trivia_mask: Vec<bool>`
- `nodes: Vec<NodeData>` (`kind: NodeKindId`, `first_edge: u32`, `edge_count: u32`)
- `edges: Vec<Edge>` (`child: ElementId`, `field: FieldId`), where `ElementId` sets bit 31 for nodes and clears bit 31 for token indices
- `TreeBuilder` maintains a `pending: Vec<Edge>` stack with four core operations plus backtracking/memoization helpers:
  1. `mark() -> u32`: snapshot `pending.len()` (`pending_len()`)
  2. `push_token(tok_idx, field)` / `push_edge(edge)`: append edge
  3. `tag_range(start, end, field)`: **write-once** — assigns `field` only to edges in `pending[start..end]` whose `field.is_none()` (inner explicit labels always win!)
  4. `wrap(mark, kind) -> u32`: drains `pending[mark..]` into `edges`, allocates a `NodeData`, and pushes the new node onto `pending` with `FieldId::NONE`
  5. `truncate_pending(mark)`, `pending_slice(start, end)`, and `into_tokens(self)` (in generated Rust): support Packrat backtracking/memoization and fast-path fallback without re-lexing.

The canonical S-expression formatter (`format_sexpr`) omits trivia tokens, prints `(<NodeKindName> [field=]<child> ...)`, and escapes token text deterministically. For any unambiguous valid input accepted by the enabled engines, interpreter and generated Rust CSTs match identically across **all five strategies**:

```text
interpret(E) == generated_rust(E)   for E in {LL, LALR, IELR, RNGLR, Packrat}
```

---

## 4. Diagnostic Code Taxonomy

| Prefix / Code | Stage | Meaning |
|---|---|---|
| `LEX000`–`LEX005` | `syntax::lexer` | Grammar source >4 GiB, unterminated block comment/string/regex, invalid string escape, unexpected character |
| `SYN001`–`SYN016` | `syntax::parser` | Grammar syntax errors: unexpected tokens, invalid casing, empty `{}`/`<>`, bad `skip`/`trivia`/`fragment`/`terminal`/`start`/`inline` declarations, malformed tiers/arms/labels/parens/template args |
| `E2000`–`E2026` | `hir::lower` | File import errors/duplicates/cycles (`E2001`–`E2003`), unknown/duplicate/conflicting `std` imports (`E2004`–`E2007`), duplicate definitions (`E2008`), `start` on template (`E2009`), duplicate param / bad regex flag (`E2010`), undefined ident (`E2011`), cyclic/undefined fragment (`E2012`–`E2013`), undefined/conflicting channel (`E2014`–`E2015`), template arity/arg/cycle errors (`E2016`–`E2019`), precedence atom/tier shape errors (`E2020`–`E2024`), multiple/missing start rule (`E2025`–`E2026`) |
| `E_LEX_*` | `lex::dfa` | `E_LEX_TOO_MANY_TERMINALS`, `E_LEX_INVALID_REGEX`, `E_LEX_WORD_BOUNDARY`, `E_LEX_EMPTY_MATCH`, `E_LEX_AMBIGUOUS`, `E_LEX_BUILD_FAILED` |
| `E_SCHEMA_*` | `schema::infer` | `E_SCHEMA_INLINE_OP`, `E_SCHEMA_MIXED_VARIANTS`, `E_SCHEMA_DUP_VARIANT`, `E_SCHEMA_DUP_DELEGATE`, `E_SCHEMA_LABEL_INLINE`, `E_SCHEMA_COMPLEX_LABEL`, `E_SCHEMA_HETEROGENEOUS_FIELD` |
| `E_GRAMMAR_UNPRODUCTIVE`, `W_GRAMMAR_UNREACHABLE` | `analysis::ll_k`, `lib.rs` | Reachable unproductive rule (error); unreachable rule from `start` (warning surfaced on `CompiledGrammar::warnings`) |
| `E_LL_*` | `analysis::ll_k`, `engine::ll` | `E_LL_LEFT_RECURSION`, `E_LL_CONFLICT`, `E_LL_OP_FOLLOW_CONFLICT`, `E_LL_TOO_MANY_TIERS`, and internal plan-integrity checks (`E_LL_INVALID_*`, `E_LL_MISSING_*`, `E_LL_*_MISMATCH`) |
| `E_LR_*` | `engine::lr` | `E_LR_CONFLICT` (shift/reduce or reduce/reduce with shortest witness prefix), `E_LR_CAPACITY`, `E_LR_INVALID_START`, `E_LR_INVALID_HIR` |
| `E_GLR_*` | `engine::lr::glr` | `E_GLR_CAPACITY` (state/production/reduction/conflict index capacity exceeded) |
| `E_PACKRAT_*`, `W_PEG_SHADOWED_ARM` | `engine::packrat` | `E_PACKRAT_LEFT_RECURSION`, `E_PACKRAT_TOO_MANY_TIERS`, `E_PACKRAT_INVALID_*`, `E_PACKRAT_MISSING_NODE_KIND`, `W_PEG_SHADOWED_ARM` (nullable earlier arm shadows later PEG alternative) |
| `E_EMIT_*` | `emit::rust` | `E_EMIT_INVALID_PLAN` |
| Runtime `E_LEX_UNEXPECTED`, `E_PARSE_UNEXPECTED`, `E_PARSE_NONASSOC`, `E_PARSE_TRAILING`, `E_PARSE_AMBIGUOUS` | `interpret`, generated parsers | Runtime lexing/parsing/ambiguity errors with byte span, `found`, `expected`, and rule context |
