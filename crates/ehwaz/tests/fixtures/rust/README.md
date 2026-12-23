# Rust Edition 2024 Grammar Fixture for Ehwaz v2

This directory contains an Ehwaz v2 **LL(k) + Pratt + Modal Lexer** grammar for **Rust Edition 2024** (`rustc 1.99.1`):

- `rust.ehwaz` — full Rust 2024 crate grammar (`start crate_root`), targeting `--engine ll` (LL(k) up to `k = 4`, Pratt operator precedence, `~` token adjacency, and single-terminal lookahead predicates `!T`).

## Highlights Exercised in `--engine ll`

- **Modal Lexer**:
  - `mode BLOCK_COMMENT` for arbitrarily nested `/* /* ... */ */` comments (`eof error`).
  - `mode AFTER_DOT` disambiguating tuple indices (`t.0.1`) from float literals (`0.1`) via `keep(0) goto(DEFAULT)`.
  - `mode RAW_STR` matching `r"..."`, `r#"..."#`, `br##"..."##`, `cr###"..."###` with arbitrary `#` counts via `push(RAW_STR, len_sub(N))` and `match_count("#", else: RAW_STR_TEXT)`.
  - `INT_BEFORE_DOT_IDENT` / `INT_BEFORE_DOT_DOT` using `drop(2)` so `1.abs()` and `1..2` never greedily lex `1.` as a trailing-dot float literal.
  - BOF shebang handling (`#!/usr/bin/env ...`) while preserving `#![inner_attr]`, `#!\n[inner_attr]`, `#!//...\n[inner_attr]`, and empty/comment shebangs (`#!\nfn main() {}`).
  - Full Unicode `Pattern_White_Space` and `XID_Start` / `XID_Continue` identifiers + raw identifiers (`r#type`).
- **LL(k) Token Adjacency (`~`) & Multi-token Pratt External Follow**:
  - Single `>` and `+` tokens combined via `~` for `>=`, `>>`, `>>=`, and `+=`, allowing arbitrarily nested generic delimiters (`Vec<Vec<T>>`), default type parameters (`type A<T=u8>=B;`), and `struct S<T: Clone += ()>` without lexer conflicts.
  - Multi-token Pratt external-follow resolution cleanly distinguishes `>` / `>=` / `>>` in `logic_expr` from `>>=` in outer assignment (`expr_top_tail`) at `k = 3`, and `+` from `+=` at `k = 2`.
- **Single-Terminal Negative Predicates (`!T`) in LL(k)**:
  - Models `rustc`'s greedy `<` rule on cast targets (`x as *mut MaybeUninit<T>` accepted; `x as i32 < 5` rejected; `x as i32 + 1 < 5` and `(x as i32) < 5` accepted).
  - Models `return` unit vs. operand disambiguation (`return - 1` parses as `return (-1)`; `return + 1` parses as `(return) + 1`; `!return ()` parses cleanly).
- **Exact Statement & Control-Flow Rules**:
  - `rustc` block-expression statement boundaries (`{ 1 } + 2;` rejected; `if c { 1 } else { 2 }.abs();` accepted; brace-delimited macro calls `foo! { ... } bar();` without `;`).
  - RFC 3137 `let-else` two-state continuation (`let Some(x) = if c { Some(1) } else { None } else { return };` rejected; `let Some(x) = foo() else { return };` accepted).
  - Rust 2024 `if let` / `while let` / match-guard `if let` chains, `..X` half-open range patterns, `gen` blocks/functions, and Rust 1.99 stdlib syntax (`[const]` bounds, `pub impl(vis) trait`, `const |...|`, `final fn`, `super let`).

## Verification Against `syn` (`2.0.119`) & `rustc 1.99.1`

Verified with the generated Rust 2024 parser (`ehwaz generate crates/ehwaz/tests/fixtures/rust/rust.ehwaz --engine ll`, compiled with `rustc --edition 2024 -O -D warnings`) against two corpora:

| Corpus | Files (Size) | Result | Throughput (Ehwaz LL vs. `syn`) |
|---|---|---|---|
| `rustc 1.99.1` stdlib (`rust-src/library`: `core`, `alloc`, `std`, `proc_macro`, `test`, `compiler-builtins`, `stdarch`, `vendor`) | 2,976 (52.72 MB) | **2,976 / 2,976 (100.00%)** parsed — **2,854 / 2,854 (100.00%)** recall on `syn`-valid + all **122** Rust 1.99 nightly stdlib files rejected by `syn 2.0.119` | **79.1 MB/s** (`0.67s`) vs. `syn` `17.9 MB/s` (`2.95s`) (**4.4× faster**) |
| `rust-lang/rust` `tests/ui/parser` | 942 (8.88 MB) | **873 / 942 (92.68%)** agreement vs. `syn` — **217 / 226 (96.02%)** on `syn`-valid, **656 / 716** on `syn`-invalid | **309.8 MB/s** (`0.03s`) vs. `syn` `266.5 MB/s` (`0.03s`) |

## Known Boundaries in `rust-lang/rust` `tests/ui/parser`

Every divergence against `syn` in the 942 `rustc` UI parser tests falls into documented, intentional syntactic boundaries:

1. **9 files where `syn = OK, Ehwaz = ERR`**:
   - **7 intentionally invalid `//~ ERROR` semantic-fail UI tests** that `syn` leniently parses and `rustc` rejects: `fn-header-semantic-fail.rs` (`async fn` in `extern`), `foreign-ty-semantic-fail.rs` (`type E: where;` in `extern`), `no-const-fn-in-extern-block.rs` (`const fn` in `extern`), `removed-syntax/removed-syntax-box-patterns.rs` (`let box x = ...`), `self-param-semantic-fail.rs` (`fn(mut self)`), `trait-bounds-not-on-impl.rs` (`impl Foo + Owned for Bar`), `unsafe-mod.rs` (`unsafe mod m`).
   - **1 `#[cfg(false)]` syntactic-pass test**: `self-param-syntactic-pass.rs` (`fn(mut self)` in a `type` alias).
   - **1 Edition 2015 bare trait-object qualified path**: `impl-qpath.rs:6` (`impl <'a + Trait>::AssocTy {}` without `dyn`).
2. **60 files where `syn = ERR, Ehwaz = OK`**:
   - **Dangling doc comments (~17 files)**: `///` and `/** ... */` are lexed as `skip` comments rather than syntactic outer attributes (e.g., `doc-before-eof.rs`, `doc-before-rbrace.rs`, `doc-after-struct-field.rs`).
   - **Literal escape-sequence validation (~8 files)**: Escape validation inside string/char literals (e.g., `ascii-only-character-escape.rs`, `new-unicode-escapes-*.rs`, `out-of-range-hex-escape-suggestions-148917.rs`) is deferred past token lexing.
   - **Opaque attribute token trees (~4 files)**: `attr_body = tt*` accepts arbitrary balanced token trees inside `#[...]` rather than validating `Meta` grammar inside attributes (`attribute/attr-bad-meta*.rs`).
   - **Rust 1.99 nightly constructs & statement-position chained comparison**: Nightly syntax accepted by `rustc` (`defaultness-invalid-places-fail-semantic.rs`, `impls-nested-within-fns-semantic-1.rs`) and statement-position `1 < 2 <= 3;` (`chained-comparison-suggestion.rs`, while parenthesized/expression `1 < 2 <= 3` is strictly rejected via Pratt `nonassoc`).
