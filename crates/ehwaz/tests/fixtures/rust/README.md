# Rust Edition 2024 Grammar Fixture for Ehwaz v2

This directory contains an Ehwaz v2 **LL(k) + Pratt + Modal Lexer** grammar for **Rust Edition 2024** (`rustc 1.99.1`):

- `rust.ehwaz` — full Rust 2024 crate grammar (`start crate_root`, `253` rules, `126` terminals), targeting `--engine ll` (LL(k) up to `k = 4`, Pratt operator precedence, stratified LL(k) statement/`let` tails, `~` token adjacency, and single-terminal lookahead predicates `!T`).

## Highlights Exercised in `--engine ll`

- **Modal Lexer**:
  - `mode BLOCK_COMMENT` for arbitrarily nested `/* /* ... */ */` comments (`eof error`).
  - `mode AFTER_DOT` disambiguating tuple indices (`t.0.1`) from float literals (`0.1`) via `keep(0) goto(DEFAULT)`.
  - Dedicated exact-count modes `RAW_STR_1`–`RAW_STR_3` for `1–3` `#` delimiters (preventing greedy `/#+/` from over-consuming closing delimiters like `r#"abc"##`) plus `mode RAW_STR` with `push(RAW_STR, len_sub(N))` and `match_count("#", else: RAW_STR_TEXT)` for `>= 4` `#` delimiters.
  - `INT_BEFORE_DOT_IDENT` / `INT_BEFORE_DOT_DOT` using `drop(2)` so `1.abs()` and `1..2` never greedily lex `1.` as a trailing-dot float literal.
  - BOF shebang handling (`#!/usr/bin/env ...`) while preserving `#![inner_attr]`, `#!\n[inner_attr]`, `#!//...\n[inner_attr]`, and empty/comment shebangs (`#!\nfn main() {}`).
  - Full Unicode `Pattern_White_Space` and `XID_Start` / `XID_Continue` identifiers + raw identifiers (`r#type`).
- **LL(k) Token Adjacency (`~`) & Multi-token Pratt External Follow**:
  - Single `>` and `+` tokens combined via `~` for `>=`, `>>`, `>>=`, and `+=`, allowing arbitrarily nested generic delimiters (`Vec<Vec<T>>`), default type parameters (`type A<T=u8>=B;`), and `struct S<T: Clone += ()>` without lexer conflicts.
  - Multi-token Pratt external-follow resolution cleanly distinguishes `>` / `>=` / `>>` in `logic_expr` from `>>=` in outer assignment (`expr_top_tail`) at `k = 3`, and `+` from `+=` at `k = 2`.
- **Exact Operator Precedence & Associativity Everywhere**:
  - Pratt rules for `logic_expr`, `logic_expr_no_struct`, and `logic_expr_no_struct_nb`.
  - Stratified LL(k) RHS & tail rules (`rhs_atom`..`rhs_and`, `cast_tail`..`or_tail`, `logic_tail_from_postfix`, `logic_tail_from_cast_nonempty`) enforcing exact Rust precedence and left-associativity in statement expressions, unary prefixes (`*target = v`), `match` arms, and `let` / `let-else` initializers — with `ty_cast_dyn` allowing `Fn(Args) -> Ret` bounds after `dyn` / `impl` inside stratified cast tails while keeping `(x as Foo)(1)` as `Call` in Pratt expressions.
- **Single-Terminal Negative Predicates (`!T`) in LL(k)**:
  - Models `rustc`'s greedy `<` rule on cast targets (`x as *mut MaybeUninit<T>` accepted; `x as i32 < 5` rejected; `x as i32 + 1 < 5` and `(x as i32) < 5` accepted).
  - Models `return` unit vs. operand disambiguation (`return - 1` parses as `return (-1)`; `return + 1` parses as `(return) + 1`; `!return ()` parses cleanly).
  - `!"else"` guard on `if_expr`'s optional `else` keeps RFC 3137 `let-else` LL(1) conflict-free.
- **Exact Statement & Control-Flow Rules**:
  - `rustc` block-expression statement boundaries (`{ 1 } + 2;` rejected; `if c { 1 } else { 2 }.abs();` accepted; trailing `;` attached to `expr_block_stmt_cont` for both blocks and brace-delimited macro calls `foo! { ... };`).
  - RFC 3137 `let-else` two-state continuation (`let Some(x) = if c { Some(1) } else { None } else { return };` rejected; `let Some(x) = foo() else { return };` accepted).
  - Rust 2024 `if let` / `while let` / match-guard `if let` chains, `..X` half-open range patterns, `gen` blocks/functions, and Rust 1.99 stdlib syntax (`[const]` bounds, `pub impl(vis) trait`, `const |...|`, `final fn`, `super let`).

## Verification Against `syn` (`2.0.119`) & `rustc 1.99.1`

Verified with the generated Rust 2024 parser (`ehwaz generate crates/ehwaz/tests/fixtures/rust/rust.ehwaz --engine ll`, compiled with `rustc --edition 2024 -O -D warnings`) against two corpora:

| Corpus | Total | TP (`both_ok`) | TN (`both_err`) | FR | FA | Recall | Specificity | Agreement | Deep AST Match | Node Match | Throughput |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| `rustc 1.99.1` stdlib (`rust-src/library`, 52.72 MB) | 2,976 | 2,854 | 0 | 0 | 122 | **100.00%** | — | **95.90%** | **2,809 / 2,854 (98.42%)** | **3,404,989 / 3,406,392 (99.96%)** | **90.3 MB/s** (`0.58s`) vs. `syn` `22.1 MB/s` (**4.1× faster**) |
| `rust-lang/rust` `tests/ui/parser` (8.88 MB) | 942 | 216 | 659 | 10 | 57 | **95.58%** | **92.04%** | **92.89%** | **195 / 216 (90.28%)** | **22,687 / 22,862 (99.23%)** | **328.0 MB/s** (`0.03s`) vs. `syn` `280.4 MB/s` |
| **Combined (vs. `syn 2.0.119`)** | **3,918** | **3,070** | **659** | **10** | **179** | **99.68%** | **78.64%** | **95.18%** | **3,004 / 3,070 (97.85%)** | **3,427,676 / 3,429,254 (99.95%)** | — |

- All **122** `rust-src/library` `FA` files are valid Rust 1.99 nightly stdlib files rejected by `syn 2.0.119` (**2,976 / 2,976 = 100.00%** parsed by Ehwaz LL).
- **CST-to-AST Structural Parity** (`syn 2.0.119`, `3,428,238` `syn` nodes / `3,429,254` CST nodes, zero precedence/associativity re-parsing in the projector):
  - **0** `grammar_precedence_bug` (down from 387), **0** `grammar_associativity_bug` (down from 52), **0** `semi_vs_expr_attachment` (down from 164), **0** `macro_stmt_semi_vs_nosemi` (down from 4), **0** `stmt_or_item_count_mismatch` (down from 1).
  - **65** of **66** remaining file diffs are `syn_verbatim_vs_cst_item` (`syn` emits opaque `Item::Verbatim` for `macro` 2.0 decls, intrinsic/bodyless fns, `default`, `pub` trait assoc items); excluding `syn::Item::Verbatim`, exact file match is **3,004 / 3,005 (99.97%)**.
  - The remaining **1** diff is `tests/ui/parser/no-binary-float-literal.rs` (tuple index `010` formatted as `10` by `syn` vs. raw token `010` in CST).
  - Normalizations: transparent `Paren`/`Group` unwrap, compound token joining (`>>`, `>=`, `>>=`, `+=`), `&&` `Ref2` desugared to nested `Ref(imm, Ref(mod, e))`, struct shorthand `Foo { x }` -> `(FieldInit x (Path x))`, string/byte/c-string literals abstracted to kind, empty `;` items/stmts skipped; attributes/visibility/generics/types/lifetimes/loop labels/patterns omitted (all nested expressions compared).

## Known Boundaries in `rust-lang/rust` `tests/ui/parser`

Every divergence against `syn` in the 942 `rustc` UI parser tests falls into documented syntactic boundaries:

1. **10 files where `syn = OK, Ehwaz = ERR` (`FR = 10`)**:
   - **7 intentionally invalid `//~ ERROR` semantic-fail UI tests** that `syn` leniently parses and `rustc` rejects: `fn-header-semantic-fail.rs` (`async fn` in `extern`), `foreign-ty-semantic-fail.rs` (`type E: where;` in `extern`), `no-const-fn-in-extern-block.rs` (`const fn` in `extern`), `removed-syntax/removed-syntax-box-patterns.rs` (`let box x = ...`), `self-param-semantic-fail.rs` (`fn(mut self)`), `trait-bounds-not-on-impl.rs` (`impl Foo + Owned for Bar`), `unsafe-mod.rs` (`unsafe mod m`).
   - **1 `#[cfg(false)]` syntactic-pass test**: `self-param-syntactic-pass.rs` (`fn(mut self)` in a `type` alias).
   - **1 Edition 2015 bare trait-object qualified path**: `impl-qpath.rs:6` (`impl <'a + Trait>::AssocTy {}` without `dyn`).
   - **1 stratified `let` RHS range-operand edge case**: `ranges-precedence.rs:69` (`let sum = Foo { foo: 3 } + ..4;` — `rhs_mul` after block-like LHS does not allow a leading `..` range operand).
2. **57 files where `syn = ERR, Ehwaz = OK` (`FA = 57`)**:
   - **Dangling doc comments (~17 files)**: `///` and `/** ... */` are lexed as `skip` comments rather than syntactic outer attributes (e.g., `doc-before-eof.rs`, `doc-before-rbrace.rs`, `doc-after-struct-field.rs`).
   - **Literal escape-sequence validation (~8 files)**: Escape validation inside string/char literals (e.g., `ascii-only-character-escape.rs`, `new-unicode-escapes-*.rs`, `out-of-range-hex-escape-suggestions-148917.rs`) is deferred past token lexing.
   - **Opaque attribute token trees (~4 files)**: `attr_body = tt*` accepts arbitrary balanced token trees inside `#[...]` rather than validating `Meta` grammar inside attributes (`attribute/attr-bad-meta*.rs`).
   - **Rust 1.99 nightly constructs & statement-position chained comparison**: Nightly syntax accepted by `rustc` (`defaultness-invalid-places-fail-semantic.rs`, `impls-nested-within-fns-semantic-1.rs`) and statement-position `1 < 2 <= 3;` (`chained-comparison-suggestion.rs`, while parenthesized/expression `1 < 2 <= 3` is strictly rejected via Pratt `nonassoc`).
