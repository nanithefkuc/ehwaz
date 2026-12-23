# Python 3.14 Grammar Fixture for Ehwaz v2

This directory contains an Ehwaz v2 **Packrat + Pratt + Modal Off-Side Indentation Lexer** grammar for **Python 3.14**, derived directly from CPython 3.14's `Grammar/python.gram`:

- `python.ehwaz` — full Python 3.14 module grammar (`start file`, `167` rules, `104` terminals), targeting `--engine packrat` and compiling cleanly with zero warnings.

## Highlights Exercised in `--engine packrat`

- **Declarative Off-Side Indentation (`E3`)**:
  - `start mode BOL` with `indent(INDENT, DEDENT)` (8-column tab stops, `\f` form-feed column reset, Python 3 dual-counter `(col, altcol)` `TabError` mixed-tab/space detection, `IndentationError` unindent mismatch detection, blank/comment line skipping, and trailing-whitespace-at-EOF handling).
  - `eof dedent(DEDENT)` on both `DEFAULT` and `BOL` to flush all open indentation levels cleanly at EOF (with or without a trailing newline).
  - `mode INSIDE : DEFAULT` for implicit line joining inside `(...)`, `[...]`, and `{...}` (`eof error` on unclosed delimiters), plus `skip /\\(?:\r\n|\r|\n)/` for explicit line continuations.
- **PEP 701 Arbitrarily Nested F-Strings & PEP 750 T-Strings (Python 3.14)**:
  - Dedicated modal stacks for non-raw (`FS_DQ`/`FS_SQ`/`FS_TDQ`/`FS_TSQ`, `TS_DQ`/`TS_SQ`/`TS_TDQ`/`TS_TSQ`, supporting `\N{...}` Unicode named escapes) vs. raw (`FS_RDQ`..`FS_RTSQ`, `TS_RDQ`..`TS_RTSQ`, where `\{` opens a replacement field rather than escaping `{`) f-strings and t-strings.
  - Per-quote expression and format-spec modes (`FS_EXPR_*` / `FS_FMT_*`), handling `:=` sign-aware format specifiers (`f"{x:=10f}"` via `COLONEQ -> as COLON keep(1) goto(FS_FMT_*)`), `=` debug expressions (`f"{x = !r:>10}"`), nested `{width}` format specs, and comments inside `{...}` while forbidding bare unparenthesized lambdas/walruses and unescaped outer quotes/newlines inside single-quoted format specs.
- **Full Python 3.14 Syntax**:
  - **PEP 634** structural pattern matching (`match` / `case`, guards, OR/AS/sequence/mapping/class/value/literal/star patterns).
  - **PEP 695** `type` statements and generic type parameter lists (`[T: Bound = Default, *Ts = *tuple[int], **P = ...]`).
  - **PEP 758** unparenthesized multi-exception clauses (`except A, B:` and `except* A, B:`).
  - Exact Python operator precedence (`-2 ** -3 == -(2 ** (-3))` + Pratt tiers for all 6 binary arithmetic/bitwise levels), walrus `:=`, decorators, positional-only `/` & keyword-only `*` parameters, comprehensions/generators, `async`/`await`/`yield from`, soft keywords (`match`, `case`, `type`, `_`), and strict CPython assignment/`del` target validation (`t_primary`).

## Verification Against Python 3.14 (`ast.parse` / `ast.dump` & Deep AST Parity)

Verified with the generated Rust Packrat parser (`ehwaz generate crates/ehwaz/tests/fixtures/python/python.ehwaz --engine packrat`, compiled with `rustc --edition 2024 -O -D warnings`) against local **`python3 3.14.10`** (`ast.parse` + `ast.dump`) across three corpora:

| Corpus | Total | TP (`both_ok`) | TN (`both_err`) | FR | FA | Recall | Specificity | Agreement | Deep AST Match |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Local `/usr/lib/python3.14` (full stdlib + site-packages, 118.57 MB) | 9,908 | 9,908 | 0 | 0 | 0 | **100.00%** | — | **100.00%** | **9,908 / 9,908 (100.00%)** |
| CPython `3.14` (`0764d85`) `Lib/test` (23.90 MB) | 1,157 | 1,154 | 1 | 0 | 2 | **100.00%** | 33.33% | **99.83%** | **1,151 / 1,154 (99.74%)** |
| Extracted `Lib/test` syntax snippets (`test_syntax`, `test_grammar`, `test_fstring`, `test_tstring`, `test_type_params`, `test_except_star`, `test_named_expressions`) | 269 | 102 | 164 | 1 | 2 | **99.03%** | **98.80%** | **98.88%** | **102 / 102 (100.00%)** |
| **Combined** | **11,334** | **11,164** | **165** | **1** | **4** | **99.99%** | **97.63%** | **99.96%** | **11,161 / 11,164 (99.97%)** |

- **Throughput**: stdlib `23.6 MB/s` (`5.03s` vs. `31.42s`, **6.2× faster** than CPython `ast.parse+dump`); `Lib/test` `18.1 MB/s` (`1.32s` vs. `8.18s`, **6.2× faster**).
- **CST-to-AST Structural Parity** (`175.4 MB` canonical S-expression output, all statements and recursive expressions incl. `Pow` right-assoc = 60,053, `MatMult` = 1,451, `Call` = 1,371,713, `Attr` = 1,356,541, `JoinedStr` = 20,112, `TemplateStr` = 73): **0 genuine grammar precedence, associativity, or off-side indentation bugs**.
  - Normalizations: transparent `Group` paren unwrap, `BoolOp` flattening (`a and b and c`), `SimpleStmts` / `block` unwrapping, `elif` kept as nested `If` in `orelse`, docstrings retained, adjacent string/f-string/t-string literal chunk merging, starred subscript `Tuple(Starred)` wrap, literal values abstracted to kind only (`Int|Float|Complex|Str|Bytes|Bool|None|Ellipsis`). Omitted: `type_params`, parameter names/annotations/defaults, class kwargs, match `pattern` ASTs, string text contents.
  - All 3 remaining AST mismatches (all in `Lib/test`): 2 Unicode NFKC identifier normalizations (`test_traceback.py` `ｗｉｄｔｈ` -> `width`, `test_unicode_identifiers.py` `µ` -> `μ`) and 1 triple-quoted f-string `\\\n` empty-chunk escape (`test_json/test_tool.py`).
- *(1 non-UTF-8 legacy encoding fixture `tokenizedata/bad_coding.py` in `Lib/test` that cannot be decoded to UTF-8 by `tokenize.open` is excluded before parsing.)*

## Known Boundaries

Every divergence across all **11,334** files/snippets is explicitly accounted for:

1. **CPython `3.14` `Lib/test` (`FA = 2`)**:
   - `tokenizedata/bad_coding2.py`: Tests a PEP 263 coding-cookie vs. UTF-8 BOM conflict (`invalid non-printable character U+FEFF`), which is an encoding-decoder error prior to UTF-8 lexing.
   - `test_patma.py`: Upstream `3.14` HEAD (`0764d85`) includes `case C(p, _=x, b=y):`, a post-3.14.10 fix that `python.ehwaz` accepts and `python3 3.14.10` still rejected.
2. **Extracted `Lib/test` syntax snippets (`FR = 1`, `FA = 2`)**:
   - `FR` (`1`): `test_syntax.py:3349` (`1<>2` under `from __future__ import barry_as_FLUFL`).
   - `FA` (`2`): `test_syntax.py:3128` (`"A.\u03bc\\\n"` — trailing `\` line continuation immediately followed by EOF with no following line) and `test_syntax.py:3353` (`1 != 2` under `barry_as_FLUFL`).
