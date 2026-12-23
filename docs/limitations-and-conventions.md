# Limitations, Guarantees & Project Conventions

This document records Ehwaz v2's hard capacity bounds, known design/implementation limitations, runtime guarantees, and repository engineering conventions.

---

## 1. Hard Capacity Bounds

| Resource | Limit | Where Enforced |
|---|---|---|
| Grammar source file size | 4 GiB (`u32::MAX` bytes) | `syntax::lexer` (`LEX000`) |
| Runtime parsed input size | 4 GiB (`u32::MAX` bytes) | `Token::{start, end}` are `u32` byte offsets |
| Terminals per grammar | 65,535 (`u16::MAX`) | `lex::dfa` (`E_LEX_TOO_MANY_TERMINALS`); `eof_kind = terminals.len() as u16`; `accept` stores `term_idx + 1` in `u16` |
| CST nodes or tokens per `Tree` | `2^31 - 1` (~2.14 billion each) | `ElementId` reserves bit 31 as the node/token tag |
| Arena entities (rules, exprs, fields, types, etc.) | `2^32 - 1` (`u32::MAX - 1`) | `arena.rs` reserves `u32::MAX` as `INVALID` / `FieldId::NONE` |
| LL lookahead depth (`max_k`) | `4` (`DEFAULT_MAX_K`) | Hardcoded constant in `crates/ehwaz/src/lib.rs` (not yet CLI-configurable) |
| Precedence tiers per `OpRule` (LL & Packrat) | 254 (`u8::MAX - 1`) | `engine::ll` (`E_LL_TOO_MANY_TIERS`), `engine::packrat` (`E_PACKRAT_TOO_MANY_TIERS`); Pratt binding powers are `u8` with `rbp = p + 1` |
| LR states & productions (LALR / IELR) | `2^30 - 1` (~1.07 billion each) | `engine::lr::table` (`E_LR_CAPACITY`); 2-bit action tag at shift 30 |
| GLR states, RN reductions & conflict ranges | `2^29 - 1` (~536.8 million each) | `engine::lr::glr` (`E_GLR_CAPACITY`); 3-bit action tag at shift 29 (Rust emitter packs into `u16` when all `< 8,192` and `GOTO` into `u16` when states `< 65,535`) |
| Packrat generated memo key limits | `2^23` rules/`OpRule`s, `2^29 - 1` non-trivia tokens | `emit::rust::parser_packrat` (`MEMO_POS_BITS = 29`; degrades gracefully to unmemoized execution above key bounds) |
| Symbols per BNF production RHS | `65,535` (`u16::MAX`) | `engine::lr::bnf` (`E_LR_CAPACITY`); `LrProduction::rhs_len` is `u16` |

---

## 2. Current Limitations

### Lexer Limitations

- **Modal lexing & case-insensitive literals**: Case-insensitive ASCII string literals (`"SELECT"i`), stateful `[start] mode NAME [: PARENT] { ... }` blocks, mode stack actions (`push`/`goto`/`pop`), delimiter counters (`count("c")`, `len_sub(N)`, `when_count`, `match_count`), tag-matched delimiters (`push(MODE, tag)` / `goto(MODE, tag)` + `match_tag(else: TERM | skip)`), declarative off-side indentation (`indent(INDENT, DEDENT [, tab: N])` and `eof dedent(DEDENT)`), match trimming (`drop`/`keep`), token remapping (`as`), and `bof` guards are supported across all five parser engines. Grammars without modes/actions keep the single-mode DFA fast path, and modal lexers without indentation or tag capture incur zero indentation/tag overhead.
- **No empty-matching terminals**: Any terminal whose pattern matches the empty string is rejected (`E_LEX_EMPTY_MATCH`).
- **No word-boundary assertions**: `\b` and `\B` are rejected (`E_LEX_WORD_BOUNDARY`) because dense byte DFAs cannot reliably track Unicode word boundaries across lookbehind/lookahead.
- **Regular languages only**: Backreferences and arbitrary lookahead/lookbehind assertions are unsupported by `regex-automata` dense DFAs.
- **No lazy quantifiers under maximal munch**: The DFA runs maximal munch (`MatchKind::All`), so `*?` matches the same longest span as `*`. Write block-comment patterns with explicit negated terminators (or import `std.comment.C_BLOCK`).
- **No user-defined terminal priorities or declaration-order fallback**: Priorities are fixed by origin (`200` literals, `100` user/anonymous regexes, `50`–`60` `std.*`). Equal-priority, equal-kind overlaps are hard compile errors (`E_LEX_AMBIGUOUS`).
- **`trivia` channel attachment**: `trivia` tokens are preserved in `Tree::tokens` with `trivia_mask[i] == true`, but they are **not** inserted as child `Edge`s on CST nodes and are omitted by `format_sexpr()`. `skip` tokens are discarded completely and do not appear in `Tree::tokens`.

### Grammar & Schema Limitations

- **No surface glob imports**: Although `hir::lower` contains internal support for `*` module items, `syntax::parser` currently requires explicit imported names (`use std.num.UINT` or `use std.num.{UINT, DECIMAL}`).
- **No surface bounded repetitions**: `ExprKind::Repeat { min, max }` and both engines support arbitrary `{min, max}` bounds internally, but `.ehwaz` surface syntax currently exposes `?`, `*`, and `+` only.
- **Strict `inline` rules**:
  - Precedence rules cannot be `inline` (`E_SCHEMA_INLINE_OP`).
  - `inline` rules cannot be directly labeled (`E_SCHEMA_LABEL_INLINE`); reference them bare to forward their internal fields.
- **Strict label targets**: Labels cannot directly capture sequences, empty expressions, nested labels, or heterogeneous alternations (`E_SCHEMA_COMPLEX_LABEL`). Captures of the same field name in one struct/variant must agree on `FieldType` (`E_SCHEMA_HETEROGENEOUS_FIELD`).
- **All-or-none variant tagging**: Either every top-level arm (and every atom + tier arm in a precedence rule) has `-> Variant`, or none of them do (`E_SCHEMA_MIXED_VARIANTS`). Duplicate delegating targets within the same enum are disallowed (`E_SCHEMA_DUP_DELEGATE`).
- **No embedded semantic actions**: Grammars declare syntax and AST structure only; custom host-language action code blocks are intentionally excluded to preserve engine and backend independence.
- **Context-free scope**: Semantic symbol-table disambiguation (such as resolving whether a C identifier was previously declared via `typedef`) cannot be expressed directly in `.ehwaz` without external type resolution (whereas off-side indentation, newline-sensitive ASI, and modal string/regex lexing *are* natively expressible via modal lexer actions and Packrat/LL predicates).
- **Monomorphization restriction**: Parameterized rule templates cannot be `start` (`E2009`) and cannot recurse with diverging type arguments (`E2019`).

### Parser Strategy Limitations

- **LL(k) + Pratt**:
  - Direct and mutual left recursion outside `>` precedence tiers is rejected (`E_LL_LEFT_RECURSION`).
  - Lookahead is capped at `k = 4` (`E_LL_CONFLICT`).
  - `led` operator lookaheads must be disjoint from the rule's external `FOLLOW` continuations up to `k = 4` (`E_LL_OP_FOLLOW_CONFLICT`).
  - Supports token adjacency (`~`) and single-terminal / flat terminal-alternation lookahead predicates (`&T`, `!T`, `&(A | B)`, `!(A | B)`); general multi-token or non-terminal PEG predicates emit `E_ENGINE_UNSUPPORTED_FEATURE`.
- **LALR(1)**:
  - Strictly 1-token lookahead; grammars requiring `k >= 2` lookahead or canonical LR(1) state splitting (LR(1) \ LALR(1)) will fail with `E_LR_CONFLICT`.
  - No ad-hoc `%left`/`%right` conflict suppression on arbitrary shift/reduce or reduce/reduce conflicts—all operator precedence must be expressed structurally via `>` tiers, and remaining conflicts are hard errors (`E_LR_CONFLICT`).
- **IELR(1)**:
  - Splits inadequate LR(0) states to accept all LR(1) grammars, but still uses 1-token lookahead; non-LR(1) ambiguities and unbounded lookahead constructs fail with `E_LR_CONFLICT`.
- **RNGLR**:
  - Compiles arbitrary context-free grammars over IELR(1) tables and supports declarative node-local SPPF disambiguation (`@prefer`, `@avoid`) and shared-field extent tie-breaking (`@longest(field)`, `@shortest(field)`), while rejecting unresolved ties or cycles strictly at runtime with `E_PARSE_AMBIGUOUS` (custom ambiguity forests are not exposed in strict mode; disambiguation annotations emit `E_ENGINE_UNSUPPORTED_FEATURE` on non-GLR engines).
  - Error recovery skips offending tokens and falls back deterministically (`compute_best_families`) without full panic-mode stack search.
- **Packrat + Pratt**:
  - Direct and mutual left recursion outside `>` precedence tiers is rejected (`E_PACKRAT_LEFT_RECURSION`).
  - Alternatives use PEG ordered choice (`first match wins`) rather than CFG nondeterminism; unconditionally nullable earlier arms emit `W_PEG_SHADOWED_ARM`.
  - Supports PEG syntactic predicates (`&e`, `!e`) and token adjacency (`~`), which emit `E_ENGINE_UNSUPPORTED_FEATURE` in LL/LR/IELR/GLR engines.
  - Speculative backtracking is atomic (a branch commits only when error-free), so declarative Packrat grammars do not automatically reproduce hand-written recursive-descent error-recovery bugs where an upstream parser commits on partial errors (for example, `kotlinc`'s `KT-89331`/`KT-8263` `complicateLTGT.kt` and `KT-31734` `AnnotatedIntersections.kt` bugs documented in `crates/ehwaz/tests/fixtures/kotlin/README.md`).

### Error Recovery & AST Fallbacks

- **Recovery shapes are engine-specific**: Cross-engine S-expression parity (`interpret(E) == generated_rust(E)`) is guaranteed for **valid unambiguous inputs**. On invalid inputs, the strategies use different synchronization heuristics and may produce different `Error` node shapes.
- **`max_errors: 0` consistency**: Both built-in interpreters (`parse_source_recovering`) and generated Rust `parse_recovering` honor `RecoveryOptions { max_errors: 0 }`, recording `0` errors when the cap is zero.
- **Non-panicking AST getters on recovered trees**: To keep typed AST traversal safe on error-recovered trees, `Cardinality::One` getters never panic if a child is missing—token getters return `""`, child node getters fall back to `self.0`, and enum `.kind()` returns `ErrorVariant(node)`. Always check `report.has_errors()` (or inspect `NodeKind::Error` / `ErrorVariant`) when handling recovered trees.

### Backend Limitations

- **Rust only in v2**: `TargetKind::Rust` (Rust Edition 2024, MSRV 1.88) is currently the only implemented code-generation backend. `emit::symbols::Language::Kotlin` is already present for keyword/string-literal hygiene, ready for a future Kotlin emitter.
- **Generated parser borrowing lifetime**: Generated Rust `Tree<'src>` and `Parsed<'src>` borrow `&'src str` from the input string; the source buffer must outlive the parsed tree and all typed AST views.

---

## 3. Guarantees

When compilation succeeds without errors, Ehwaz v2 guarantees:

1. **Deterministic compilation**: Identical inputs produce byte-for-byte identical plans, tables, and generated Rust output.
2. **Cross-engine CST parity on valid unambiguous inputs**: `interpret(E)` and `emit_rust(E)` produce identical canonical S-expressions across all five engines (`ll`, `lalr`, `ielr`, `glr`, `packrat`) whenever each strategy accepts the grammar without ordered-choice divergence.
3. **Zero-dependency, warning-free Rust output**: `emit_rust` formats standalone Rust Edition 2024 code directly with no runtime AST-parsing/formatting crate dependencies (`syn` is dev-only in `crates/ehwaz`), and every generated module compiles cleanly with `rustc --edition 2024 -D warnings` (both `--crate-type lib` and empty `bin`).
4. **Termination & UTF-8 safety**: Both strict and recovering lexers/parsers always advance on valid UTF-8 scalar boundaries and guarantee termination without panicking on arbitrary valid UTF-8 inputs.

---

## 4. Repository & Engineering Conventions

Contributors working on `ehwaz` and `ehwaz-cli` should follow these conventions:

### Rust Toolchain & Lints

- **Edition**: Rust **2024**, MSRV **1.88** (enforced in workspace `Cargo.toml` and CI).
- **Zero-warning policy**: Both crates inherit `[workspace.lints]`:
  - `rust.warnings = "deny"`
  - `clippy.all = "deny"`
  - CI also enforces `cargo fmt --all -- --check` and `RUSTDOCFLAGS="-D warnings" cargo doc --workspace --no-deps --locked`.
- **Minimal runtime dependencies**: Keep `crates/ehwaz` lean—test-only crates (such as `regex`, `syn`, and `tempfile`) belong strictly under `[dev-dependencies]`.

### Compiler & Codegen Conventions

- **Arena IDs everywhere**: Reference grammar entities by strongly-typed `u32` IDs from `arena.rs`, never raw `usize` indices or string lookups in hot paths.
- **Deterministic iteration**: Use `FxHashMap` / `FxHashSet` for fast internal membership and caching, but never depend on hash iteration order for emitted code, tables, diagnostics, or lookahead sets (sort explicitly or use `BTreeMap` / `BTreeSet` / arena order).
- **Diagnostic quality**: Every compile error should carry a stable code, a primary span label, secondary spans for conflicting/prior definitions where applicable, and concrete witnesses (e.g. conflicting lookahead tuple or shortest LR witness prefix).
- **Grammar formatting**: Format `.ehwaz` files with `ehwaz fmt --width 100`.
- **Self-contained crates**: Keep integration test fixtures inside `crates/<crate>/tests/fixtures/` rather than reaching outside crate boundaries so `cargo package` tarballs build and pass all tests standalone.
