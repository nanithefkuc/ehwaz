# Ehwaz v2 Rust Benchmarks

This document records Criterion head-to-head and before/after optimization benchmarks for **Ehwaz v2's generated Rust lexer and all five parser engines** (`ll`, `lalr`, `ielr`, `glr`, `packrat`) compared against widely used Rust lexer and parser libraries.

All Ehwaz v2 parsers benchmarked here are **100% safe Rust** (`#![forbid(unsafe_code)]`-compatible), have **zero runtime dependencies**, construct a full flat CST (`Token` spans, `NodeKind`, `FieldId`) with zero-copy borrowed typed AST wrappers, and produce **identical canonical S-expressions** (`tree().format_sexpr()`) across all accepting engines on valid unambiguous inputs.

## Key Takeaways

- **Fastest overall in every benchmark group** (lexing, JSON, JavaScript subset, and TypeScript unbounded-lookahead arrows).
- **Lexer throughput up 2.59×–3.22× (822–901 MiB/s)** in 100% safe Rust — **1.87× faster than `logos`** on the standalone JS lexer benchmark (`49.89 µs` vs. `93.17 µs`) and **2.36×–2.64× faster than `logos`** on the JSON and JS parser tokenizers.
- **Lexing bottleneck broken**: lexing share of `ehwaz_ll` dropped from **66.4% → 37.8%** on `js_subset` and **62.6% → 37.4%** on `json`.
- **All five Ehwaz engines beat every competitor on `js_subset`**: `ehwaz_packrat` (`339.1 MiB/s`), `ehwaz_ll` (`325.6 MiB/s`), `ehwaz_ielr` (`200.1 MiB/s`), `ehwaz_lalr` (`181.5 MiB/s`), and `ehwaz_glr` (`156.6 MiB/s`) all outperform `winnow` (`100.3 MiB/s`), `peg` (`94.7 MiB/s`), `lalrpop_logos` (`66.4 MiB/s`), `lalrpop` (`54.0 MiB/s`), `pest_pratt` (`13.3 MiB/s`), and `pest` (`13.0 MiB/s`).
- **RNGLR deterministic fast path unlocked (`9.50×` speedup on `js_subset`)**: RN-closure eliminated all 19 bogus conflicts in `js.ehwaz` and 2 in `json.ehwaz`, bringing `ehwaz_glr` from `4.976 ms` (`16.5 MiB/s`) down to `523.84 µs` (`156.6 MiB/s`).
- **Linear-time Packrat beats uncached `peg` on unbounded lookahead**: `ehwaz_packrat` hits `225.4 MiB/s` on `ts_arrow_unbounded`, **1.35× faster than uncached `peg`** (`167.1 MiB/s`, exponential worst-case) and **3.42× faster than linear-time `peg_cached`** (`66.0 MiB/s`), while remaining guaranteed $O(N)$ even on adversarial inputs.

---

## Test Environment & Methodology

### Machine & Toolchain

| Component | Version / Spec |
|---|---|
| CPU | Intel Core Ultra 7 258V (`x86_64`, 8 cores) |
| OS | Linux `7.3.7-arch1-1` |
| Rust | `rustc 1.99.1 (58cf8f9c3 2026-10-13)`, Edition 2024 |
| Harness | Criterion `0.5.1` (`cargo bench` release profile, sequential runs) |

### Competitor Versions

Measured in the isolated local comparison harness (`bench/h2h/`, gitignored from the root workspace so competitor crates never enter `Cargo.lock`):

| Crate | Version | Role |
|---|---|---|
| `logos` | `0.15.1` | Standalone lexer (`lexers`) + custom external lexer for `lalrpop_logos` and `logos_lex` |
| `lexgen` | `0.16.0` | Standalone lexer (`lexers`) |
| `lalrpop` / `lalrpop-util` | `0.23.2` | LR(1) parser generator (both default built-in lexer and custom `logos` lexer) |
| `peg` | `0.8.6` | PEG parser generator (`precedence! {}`, plus `#[cache]` variant on `ts_arrow_unbounded`) |
| `pest` / `pest_derive` | `2.9.7` | PEG parser generator (silent wrappers, plus `PrattParser` variant on `js_subset`) |
| `winnow` | `0.7.15` | Hand-written zero-copy combinator parser (`dispatch!` on `js_subset`) |
| `serde_json` | `1.0.150` | Production JSON parser (`serde_json::Value` reference point) |

### Representative Competitor Setup & Fairness Notes

Before recording the `before` Criterion baseline, competitor benchmarks were upgraded to follow idiomatic fast patterns so the comparison reflects realistic production usage rather than strawman grammars:

- **LALRPOP**: Added `lalrpop_logos` variants feeding a `Copy` `logos` token stream through LALRPOP's `extern` lexer API, and replaced LALRPOP's double-allocating `Comma<T>` macro with left-recursive `CommaNonEmpty<T>` in both `json` and `js_subset`.
- **`peg`**: Fixed an `assign_expr` double-parse bug (which previously re-parsed every expression statement twice), migrated JS arithmetic/unary/call precedence to `precedence! {}`, single-scanned identifiers/keywords, and added `peg_cached` (`#[cache]` on `expr`) on `ts_arrow_unbounded` to compare guaranteed-linear PEG memoization fairly against Ehwaz Packrat.
- **`pest`**: Marked `expr` and `primary` silent (`_{}`) in `js.pest`, and added `pest_pratt` using flat precedence rules with `LazyLock<PrattParser<Rule>>` and atomic keyword rules (`@{ ... }`).
- **`winnow`**: Replaced sequential `alt(...)` statement dispatch with single-byte `dispatch!(peek(any); ...)`.
- **Lex-only breakdowns**: Added `ehwaz_lex` and `logos_lex` inside `parse/json`, `parse/js_subset`, and `parse/ts_arrow_unbounded` so lexing time is directly visible alongside full parse time.

**What each parser produces** (verified for equivalence before every benchmark run):

- **Ehwaz v2 (`ll`, `lalr`, `ielr`, `glr`, `packrat`)**: Lexes into a flat `Vec<Token>` + builds a full lossless-capable flat CST (`nodes`, `edges`, `tokens`, `FieldId` tags); all 5 engines assert identical `tree().format_sexpr()`.
- **`lalrpop`, `lalrpop_logos`, `peg`, `winnow`, `pest_pratt`**: Build owned Rust AST structs (`JsonValue`, `Vec<JsStmt>`, `Vec<ArrowStmt>`); all assert strict `PartialEq` AST equality against each other.
- **`pest`**: Produces `Pairs` token/rule stream (no typed AST construction, except `pest_pratt`).
- **`serde_json`**: Fully unescapes JSON strings and parses JSON numbers into `serde_json::Value` (additional decoding work beyond syntax tree construction).

### Payloads & Baseline Protocol

| Benchmark Group | Payload Size | Description |
|---|---:|---|
| `lex/javascript_subset` | `43,000 B` (42.0 KiB) | 100× `sample_payload.js` (keywords, identifiers, numbers, strings, operators, comments) |
| `parse/json` | `56,386 B` (55.1 KiB) | Array of 250 nested objects with escaped strings, floats/exponents, booleans, `null`, nested arrays/objects |
| `parse/js_subset` | `86,000 B` (84.0 KiB) | 200× `sample_payload.js` (1,400 statements: `const`/`let`/`var`, `function`, `if`/`else`, `while`, `return`, blocks, calls, 7-tier precedence expressions, comments) |
| `parse/ts_arrow_unbounded` | `48,070 B` (46.9 KiB) | 1,000 alternating 5-item arrow functions `(a, b, c, d, e) => (a, b, c);` and parenthesized tuples `(x, y, z, w, v);` requiring unbounded lookahead past `)` for `=>` |

Baselines were recorded strictly sequentially:
1. `before`: recorded with the upgraded competitor suite and untouched `crates/ehwaz/`.
2. `after`: recorded on the optimized `crates/ehwaz/` with `--baseline before`.

All tables report Criterion's linear-regression **slope** point estimate (matching Criterion's CLI summary). Minor ±1–9% variation on untouched competitors between runs reflects laptop thermal/frequency drift across the 6.5-minute benchmark run; all Ehwaz improvements are statistically significant (`p < 0.05`, `-24.8%` to `-89.5%`).

---

## Benchmark Results

### 1. Standalone Lexer (`lex/javascript_subset` — 43,000 B)

| Lexer | Before | After | Time Change | Speedup |
|---|---:|---:|---:|---:|
| **`ehwaz`** | `129.41 µs` (`316.9 MiB/s`) | **`49.89 µs` (`822.0 MiB/s`)** | **`-61.4%`** | **`2.59×`** |
| `logos` | `96.35 µs` (`425.6 MiB/s`) | `93.17 µs` (`440.1 MiB/s`) | `-3.3%` | — |
| `lexgen` | `539.31 µs` (`76.0 MiB/s`) | `519.23 µs` (`79.0 MiB/s`) | `-3.7%` | — |

Ehwaz's generated safe-Rust DFA lexer went from `0.74×` to **`1.87×` the speed of `logos`** and **`10.4×` the speed of `lexgen`**.

---

### 2. JSON (`parse/json` — 56,386 B)

| Engine | Before | After | Time Change | Speedup |
|---|---:|---:|---:|---:|
| *`ehwaz_lex` (lex only)* | *`163.86 µs` (`328.2 MiB/s`)* | ***`59.71 µs` (`900.7 MiB/s`)*** | ***`-63.6%`*** | ***`2.74×`*** |
| *`logos_lex` (lex only)* | *`152.18 µs` (`353.4 MiB/s`)* | *`157.68 µs` (`341.0 MiB/s`)* | *`+3.6%`* | — |
| **`ehwaz_ll`** | `261.68 µs` (`205.5 MiB/s`) | **`159.70 µs` (`336.7 MiB/s`)** | **`-39.0%`** | **`1.64×`** |
| **`ehwaz_packrat`** | `304.46 µs` (`176.6 MiB/s`) | **`163.71 µs` (`328.5 MiB/s`)** | **`-46.2%`** | **`1.86×`** |
| `peg` | `208.18 µs` (`258.3 MiB/s`) | `207.45 µs` (`259.2 MiB/s`) | `-0.4%` | — |
| `winnow` | `261.07 µs` (`206.0 MiB/s`) | `264.21 µs` (`203.5 MiB/s`) | `+1.2%` | — |
| **`ehwaz_glr`** | `413.27 µs` (`130.1 MiB/s`) | **`282.94 µs` (`190.1 MiB/s`)** | **`-31.5%`** | **`1.46×`** |
| **`ehwaz_lalr`** | `392.12 µs` (`137.1 MiB/s`) | **`285.31 µs` (`188.5 MiB/s`)** | **`-27.2%`** | **`1.37×`** |
| **`ehwaz_ielr`** | `389.50 µs` (`138.1 MiB/s`) | **`288.93 µs` (`186.1 MiB/s`)** | **`-25.8%`** | **`1.35×`** |
| `serde_json` | `357.20 µs` (`150.5 MiB/s`) | `388.46 µs` (`138.4 MiB/s`) | `+8.7%` | — |
| `lalrpop_logos` | `604.66 µs` (`88.9 MiB/s`) | `629.95 µs` (`85.4 MiB/s`) | `+4.2%` | — |
| `lalrpop` | `666.48 µs` (`80.7 MiB/s`) | `701.01 µs` (`76.7 MiB/s`) | `+5.2%` | — |
| `pest` | `1.616 ms` (`33.3 MiB/s`) | `1.639 ms` (`32.8 MiB/s`) | `+1.4%` | — |

Highlights on JSON:
- `ehwaz_ll` (`159.70 µs`) and `ehwaz_packrat` (`163.71 µs`, zero `MemoTable` emitted on disjoint LL(1) JSON) are **1.30× faster than `peg`**, **1.65× faster than `winnow`**, and **2.43× faster than `serde_json::Value`**.
- `ehwaz_lalr` / `ehwaz_ielr` / `ehwaz_glr` (`283–289 µs`) are **2.2× faster than `lalrpop_logos`** and **2.4× faster than default `lalrpop`**.
- Lexing share of `ehwaz_ll` dropped from **62.6% → 37.4%**.

---

### 3. JavaScript Subset (`parse/js_subset` — 86,000 B)

| Engine | Before | After | Time Change | Speedup |
|---|---:|---:|---:|---:|
| *`ehwaz_lex` (lex only)* | *`292.28 µs` (`280.6 MiB/s`)* | ***`95.16 µs` (`861.9 MiB/s`)*** | ***`-67.4%`*** | ***`3.07×`*** |
| *`logos_lex` (lex only)* | *`217.77 µs` (`376.6 MiB/s`)* | *`224.29 µs` (`365.7 MiB/s`)* | *`+3.0%`* | — |
| **`ehwaz_packrat`** | `554.65 µs` (`147.9 MiB/s`) | **`241.85 µs` (`339.1 MiB/s`)** | **`-56.4%`** | **`2.29×`** |
| **`ehwaz_ll`** | `440.28 µs` (`186.3 MiB/s`) | **`251.93 µs` (`325.6 MiB/s`)** | **`-42.8%`** | **`1.75×`** |
| **`ehwaz_ielr`** | `742.27 µs` (`110.5 MiB/s`) | **`409.93 µs` (`200.1 MiB/s`)** | **`-44.8%`** | **`1.81×`** |
| **`ehwaz_lalr`** | `764.92 µs` (`107.2 MiB/s`) | **`451.79 µs` (`181.5 MiB/s`)** | **`-40.9%`** | **`1.69×`** |
| **`ehwaz_glr`** | `4.976 ms` (`16.5 MiB/s`) | **`523.84 µs` (`156.6 MiB/s`)** | **`-89.5%`** | **`9.50×`** |
| `winnow` (`dispatch!`) | `821.82 µs` (`99.8 MiB/s`) | `817.91 µs` (`100.3 MiB/s`) | `-0.5%` | — |
| `peg` (`precedence! {}`) | `806.94 µs` (`101.6 MiB/s`) | `866.09 µs` (`94.7 MiB/s`) | `+7.3%` | — |
| `lalrpop_logos` | `1.129 ms` (`72.6 MiB/s`) | `1.236 ms` (`66.4 MiB/s`) | `+9.5%` | — |
| `lalrpop` | `1.500 ms` (`54.7 MiB/s`) | `1.520 ms` (`54.0 MiB/s`) | `+1.3%` | — |
| `pest_pratt` | `5.675 ms` (`14.5 MiB/s`) | `6.180 ms` (`13.3 MiB/s`) | `+8.9%` | — |
| `pest` | `6.329 ms` (`13.0 MiB/s`) | `6.329 ms` (`13.0 MiB/s`) | `0.0%` | — |

Highlights on JS subset:
- `ehwaz_packrat` (`241.85 µs`) and `ehwaz_ll` (`251.93 µs`) are **3.25×–3.38× faster than `winnow`**, **3.44×–3.58× faster than `peg`**, and **4.91×–5.11× faster than `lalrpop_logos`**.
- `ehwaz_ielr` (`409.93 µs`) and `ehwaz_lalr` (`451.79 µs`) are **2.74×–3.01× faster than `lalrpop_logos`** and **3.36×–3.71× faster than default `lalrpop`**.
- `ehwaz_glr` jumped **9.50×** (`4.976 ms → 523.84 µs`) because RN-closure removed all bogus right-nulled reduce/reduce conflicts so valid JS runs entirely in the deterministic fast path.
- Parse+CST time (excluding lexing): `ehwaz_packrat` dropped `262 µs → 147 µs` (`-44%`), `ehwaz_ielr` dropped `450 µs → 315 µs` (`-30%`), `ehwaz_lalr` dropped `473 µs → 357 µs` (`-25%`), and `ehwaz_glr` dropped `4.68 ms → 429 µs` (`-91%`).

---

### 4. TypeScript Arrow Unbounded Lookahead (`parse/ts_arrow_unbounded` — 48,070 B)

| Engine | Before | After | Time Change | Speedup |
|---|---:|---:|---:|---:|
| *`ehwaz_lex` (lex only)* | *`171.60 µs` (`267.2 MiB/s`)* | ***`53.32 µs` (`859.8 MiB/s`)*** | ***`-68.9%`*** | ***`3.22×`*** |
| **`ehwaz_packrat`** | `371.91 µs` (`123.3 MiB/s`) | **`203.38 µs` (`225.4 MiB/s`)** | **`-45.3%`** | **`1.83×`** |
| `peg` *(uncached, exp. worst-case)* | `314.85 µs` (`145.6 MiB/s`) | `274.36 µs` (`167.1 MiB/s`) | `-12.9%` | — |
| `peg_cached` (`#[cache]`) | `687.39 µs` (`66.7 MiB/s`) | `694.75 µs` (`66.0 MiB/s`) | `+1.1%` | — |
| **`ehwaz_glr`** | `2.431 ms` (`18.9 MiB/s`) | **`1.828 ms` (`25.1 MiB/s`)** | **`-24.8%`** | **`1.33×`** |
| `pest` | `1.975 ms` (`23.2 MiB/s`) | `2.010 ms` (`22.8 MiB/s`) | `+1.8%` | — |

Highlights on unbounded lookahead:
- `ehwaz_packrat` (`203.38 µs`) memoizes only `expr` (dominator-pruning `params` and `group`) and beats **even uncached `peg` by 1.35×** and **linear-time `peg_cached` by 3.42×**.
- `ehwaz_glr` (`1.828 ms`) improved by **1.33×** in full parallel GSS/SPPF mode and now beats `pest` (`2.010 ms`) while handling arbitrary general CFGs and strict ambiguity detection.

---

## Generated Artifact Sizes & Cold `rustc -O` Compile Times

Measured via `bench/h2h/benches/generation.rs` on the optimized emitters (`rustc --edition 2024 -O --crate-type lib` on each standalone zero-dependency Ehwaz module):

| Grammar | Generator | Bytes | Lines | Cold `rustc -O` (ms) |
|---|---|---:|---:|---:|
| `json` | `ehwaz/ll` | 66,849 | 2,078 | 470.6 |
| `json` | `ehwaz/lalr` | 70,636 | 2,094 | 382.2 |
| `json` | `ehwaz/ielr` | 70,636 | 2,094 | 383.4 |
| `json` | `ehwaz/glr` | 127,271 | 3,643 | 596.3 |
| `json` | `ehwaz/packrat` | 83,484 | 2,444 | 451.8 |
| `json` | `lalrpop` | 39,088 | 1,201 | *(requires `lalrpop-util`)* |
| `json` | `pest (derive)` | 11,501 | — | *(proc-macro TokenStream)* |
| `js_subset` | `ehwaz/ll` | 120,861 | 3,477 | 1,058.3 |
| `js_subset` | `ehwaz/lalr` | 135,060 | 3,372 | 474.4 |
| `js_subset` | `ehwaz/ielr` | 135,060 | 3,372 | 483.3 |
| `js_subset` | `ehwaz/glr` | 197,246 | 4,980 | 666.6 |
| `js_subset` | `ehwaz/packrat` | 165,949 | 4,536 | 1,162.8 |
| `js_subset` | `lalrpop` | 122,840 | 3,717 | *(requires `lalrpop-util`)* |
| `js_subset` | `pest (derive)` | 32,455 | — | *(proc-macro TokenStream)* |

---

## Summary of Optimizations

| Area | Files | Key Techniques |
|---|---|---|
| **RNGLR RN-Closure** | [lr0.rs](crates/ehwaz/src/engine/lr/lr0.rs), [glr.rs](crates/ehwaz/src/engine/lr/glr.rs) | `run_closure_rn` stops propagating parent lookaheads into nullable tails already covered by RN reductions, eliminating bogus conflicts while preserving spontaneous `FIRST(tail)`, hidden left recursion, and ambiguity detection. |
| **Lexer DFA Optimization** | [dfa.rs](crates/ehwaz/src/lex/dfa.rs) | Prunes `regex-automata` delayed-match zombie sink states, runs deterministic Moore state minimization, merges equivalent byte-class columns (halving transition table stride `128 → 64`), and partitions states (`0 = dead`, `1..=max_non_accept`, `> max_non_accept` accepting). |
| **Safe Rust Lexer Codegen** | [lexer.rs](crates/ehwaz/src/emit/rust/lexer.rs) | Bounds-check-free `u8` state/class loop (`[[u8; STRIDE]; 256]`), direct `LEX_OUTCOME: [(TokenKind, u8); 256]`, `LEX_ACT_PURE_SKIP` / `LEX_ACT_SINGLE_BASE`, pure self-loop `LEX_RUN_MASK` fast paths (`IDENT`/`UINT`), UTF-8-verified delimiter scanning (`iter().position(...)` for strings & comments), tighter capacity sizing, and `tokenize_with_sentinels::<N>`. |
| **CST `TreeBuilder`** | [cst.rs](crates/ehwaz/src/emit/rust/cst.rs) | Reduced initial over-allocation, sentinel-aware `new_with_sentinels` / `new_with_cap_and_sentinels` (stripping EOF sentinels only in `finish`), plus `wrap_with_field` and `tag_at`. |
| **LL(k) + Pratt** | [parser_ll.rs](crates/ehwaz/src/emit/rust/parser_ll.rs) | Two-pass `bool` strict fast path (`LlParser<RECOVERING, TRACK_ERRORS>`, no closures or `ParseError` allocations on the hot pass), `max_k` EOF sentinels + register-cached `cur: TokenKind`, single-check `bump_known`, `wrap_with_field`, and inlined thin/Pratt rules. |
| **LALR(1) / IELR(1)** | [parser_lr.rs](crates/ehwaz/src/emit/rust/parser_lr.rs) | 3-bit `LR_ACTION_UNIT` tag + compile-time fixed-point unique-outcome unit-chain shortcutting, register-tight unit-chain loop, in-place `rhs_len == 1` stack overwrite, 2D power-of-2 padded `LR_ACTION`/`LR_GOTO`, typed `LrProd`/`LR_SLOTS` (removing `from_u32` switches), and sentinel EOF. |
| **RNGLR Runtime** | [parser_glr.rs](crates/ehwaz/src/emit/rust/parser_glr.rs) | 2D padded tables, typed `Prod`/`SLOTS`, sentinel EOF, `ACTION_UNIT` loop + direct slot reads + low-capacity speculative bailout in `try_parse_deterministic`; in `GlrEngine`: O(1) `any_ambiguous_family` ambiguity skip, flat `cont_pool` + epoch-tagged `GssNode` (zero per-step `Vec` allocations), inline single-edge GSS walk with `SmallPrefix::push_in_place`, compact `u32` indices, and direct new-`NonTerm` interning. |
| **Packrat + Pratt** | [parser_packrat.rs](crates/ehwaz/src/emit/rust/parser_packrat.rs) | Static `FIRST_1`/`FOLLOW_1` backtrack-site analysis + fixed-offset single-caller dominator pruning (omitting `MemoTable` completely on LL(1) grammars), lazy-on-first-backtrack `MemoTable` (0 bytes / 0 hashes when no rollback occurs, strict $O(N)$ worst case on adversarial inputs), sentinel EOF + cached `cur: TokenKind`, single-check `bump_known`, and `wrap_with_field`. |

---

## Reproducing

If you have the local `bench/h2h/` harness present:

```sh
# Verify cross-engine CST and competitor AST equivalence
cargo bench --manifest-path bench/h2h/Cargo.toml --bench lexers -- --test
cargo bench --manifest-path bench/h2h/Cargo.toml --bench parsers -- --test

# Record a baseline before changes
cargo bench --manifest-path bench/h2h/Cargo.toml --bench lexers -- --save-baseline before
cargo bench --manifest-path bench/h2h/Cargo.toml --bench parsers -- --save-baseline before

# Compare after changes (run sequentially to avoid CPU contention)
cargo bench --manifest-path bench/h2h/Cargo.toml --bench lexers -- --baseline before
cargo bench --manifest-path bench/h2h/Cargo.toml --bench parsers -- --baseline before

# Inspect emitted artifact sizes and cold rustc -O compile times
cargo bench --manifest-path bench/h2h/Cargo.toml --bench generation -- --test
```
