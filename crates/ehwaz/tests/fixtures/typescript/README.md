# TypeScript 6.0 (`.ts` & `.tsx`) Grammar Fixture for Ehwaz v2

This directory contains Ehwaz v2 **Packrat + Pratt + Modal Lexer** grammars for **TypeScript 6.0 / ECMAScript 2025**:

- `typescript_core.ehwaz` — shared modal lexer and full TypeScript 6.0 + ES2025 grammar (types, declarations, expressions, statements, ASI, decorators, `using`/`await using`, import attributes, deferred/source imports).
- `typescript.ehwaz` — `.ts` entry point enabling angle-bracket type assertions (`<T>expr`) alongside `DIV_OK` division/regex disambiguation.
- `tsx.ehwaz` — `.tsx` entry point disabling `<T>expr` casts and enabling full JSX elements, fragments, generic component tags (`<Comp<T> />`), JSX attribute spreads, and TSX generic arrow/function-type disambiguation (`<T,>(x: T) => x`, `<T extends Foo>(x: T) => x`, `<T>(x: T) => R`).

Both `typescript.ehwaz` (`158` rules, `154` terminals) and `tsx.ehwaz` (`164` rules, `165` terminals) target `--engine packrat` and compile cleanly with zero warnings.

## Highlights Exercised in `--engine packrat`

- **Modal Lexer**:
  - Regex vs. division disambiguation via `DEFAULT` (regex allowed) and `DIV_OK` (division allowed), keeping `SLASH` / `SLASHEQ` in `DEFAULT` and overriding `REGEX_LIT` in `DIV_OK` / `TEMPLATE_EXPR_DIV` / `BRACE_DIV` so unary `!/re/`, `return /re/`, and `Math.PI / 180` / `x /= 2` all lex without ambiguity.
  - `mode AFTER_DOT` pushed on `.` / `?.` and popped on property names (preserving enclosing template/brace/JSX frames), so `obj.in / 2` and `${a.b}` work cleanly.
  - Arbitrary template-literal nesting (`` `a ${ { b: x / 2 } } c` ``) via paired `TEMPLATE` / `TEMPLATE_EXPR` / `TEMPLATE_EXPR_DIV` / `BRACE_DEFAULT` / `BRACE_DIV` modes.
  - ECMAScript block-comment `LineTerminator` semantics: single-line `/* ... */` is skipped without emitting `NL`, while multi-line `/* ...\n... */` enters `mode BLOCK_COMMENT` and emits `NL` on `*/` so ASI matches the specification.
  - TSX modal lexing (`mode JSX_OPEN_TAG`, `mode JSX_TYPE_ARGS`, `mode JSX_CHILDREN`, `mode JSX_CLOSE_TAG`, `mode DIV_OK_NL`) handling comments inside opening tags (`</**/div>`), whitespace/comments inside fragments (`<   ></   >`, `< /*...*/ ></ /*...*/>`), ASI-preceded JSX statements, and generic JSX tags (`<Comp<Record<string, number>> foo="a" />`).
- **Token Adjacency (`~`) & Generic Closing**:
  - Single `>` and `<` tokens combined via `~` (`LT ~ LT`, `LT ~ LE`, `GT ~ EQ`, `GT ~ GT`, `GT ~ GT ~ GT`, `GT ~ GT ~ EQ`, `GT ~ GT ~ GT ~ EQ`) so arbitrarily nested generics (`ReturnType<<T>(x: T) => Array<Map<K, V>>>`) never collide with shift operators.
- **TypeScript 6.0 Language Coverage**:
  - Full type system: conditional types, `infer U extends C` constraints (including inside parenthesized/mapped types), mapped types (`+readonly`/`-readonly`, `as` key remapping, `+?`/`-?`), template literal types, `keyof`/`typeof`/`unique`/`readonly`, `this is T` and `asserts x is T` type predicates, `import("...").T`, tuple labels/rest elements, call/construct/index signatures, and `const`/`in`/`out` variance modifiers on type parameters.
  - Modern ES2025 + TS syntax: ES decorators (`@dec`), `using` / `await using` declarations, `import ... with { ... }` / `assert { ... }`, `import defer * as ns`, `import source mod`, `import.meta` / `import.defer(...)`, TS 4.7 standalone instantiation expressions (`fn<number>`), `as const`, `satisfies`, `accessor` fields, `#private` identifiers, static blocks, `declare global`, namespaces/ambient modules, and `const enum`.

## Verification Against `tsc 6.0.3` (Acceptance & Deep AST Parity)

Verified with the generated Rust Packrat parsers (`ehwaz generate crates/ehwaz/tests/fixtures/typescript/{typescript,tsx}.ehwaz --engine packrat`, compiled with `rustc --edition 2024 -O -D warnings`) against **`microsoft/TypeScript` tag `v6.0.3`** (`tests/cases/conformance` and `tests/cases/compiler`, multi-file `// @filename:` cases split into individual `.ts` / `.tsx` compilation units) using local **`tsc 6.0.3`** (`ts.createSourceFile` / `parseDiagnostics` and full checker audit) as the oracle (`7` non-UTF-8 `tsc_ok=0` files in `compiler` excluded):

| Corpus | Total | TP (`both_ok`) | TN (`both_err`) | FR | FA | Recall | Specificity | Agreement | Deep AST Match |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `conformance` `.ts` | 6,682 | 6,027 | 388 | 149 | 118 | 97.59% | 76.68% | 96.00% | **5,997 / 6,027 (99.50%)** |
| `conformance` `.tsx` | 294 | 234 | 48 | 2 | 10 | 99.15% | 82.76% | 95.92% | **234 / 234 (100.00%)** |
| `conformance` ALL | 6,976 | 6,261 | 436 | 151 | 128 | 97.65% | 77.30% | 96.00% | **6,231 / 6,261 (99.52%)** |
| `compiler` `.ts` | 7,792 | 7,511 | 181 | 82 | 18 | 98.92% | 90.95% | 98.72% | **7,488 / 7,511 (99.69%)** |
| `compiler` `.tsx` | 160 | 151 | 7 | 2 | 0 | 98.69% | 100.00% | 98.75% | **151 / 151 (100.00%)** |
| `compiler` ALL | 7,952 | 7,662 | 188 | 84 | 18 | 98.91% | 91.26% | 98.72% | **7,639 / 7,662 (99.70%)** |
| **Combined (raw `parseDiagnostics`)** | **14,928** | **13,923** | **624** | **235** | **146** | **98.34%** | **81.04%** | **97.45%** | **13,870 / 13,923 (99.62%)** |
| **Combined (checker-adjusted valid TS)** | **14,928** | **13,923** | **859** | **0** | **146** | **100.00%** | **85.47%** | **99.02%** | **13,870 / 13,923 (99.62%)** |

- **Throughput**: `~21.4 MB/s` (`0.15s` on `conformance`, `3.23 MB`).
- **Uncapped `tsc 6.0.3` full checker audit** across all `235` raw `ehwaz_only_err` units (`151` conformance + `84` compiler): **`195` `TS1xxx` grammar diagnostics + `40` other checker diagnostics + `0` zero-diagnostic valid TS/TSX units** (**100.00% recall on genuinely valid TypeScript 6.0 + TSX**).
- **CST-to-AST Structural Parity** (`776,635` `tsc` nodes / `776,684` Ehwaz nodes, `776,589` pairwise compared, **zero** trailing-hole normalization after refactoring `array_literal` / `array_binding_pattern` to explicit `array_elision`):
  - **`.tsx`**: **`385 / 385 (100.00%)`** exact AST match (`15,466` nodes).
  - **`.ts`**: **`13,485 / 13,538 (99.61%)`** exact AST match (`761,123` nodes).
  - Normalizations: transparent `ParenthesizedExpression` unwrap, `declare` modifier unwrap, decorator list unwrap, flat comma folded left-assoc to `Bin(",")`, dotted `namespace A.B` nesting, literal values abstracted to kind (`num|bigint|str|regex|true|false|null`), template raw chunks omitted (interpolated expressions checked).
  - All `53` remaining mismatches (all `.ts`): `20` raw `\uXXXX`/`\u{...}` Unicode escape identifiers preserved vs. decoded by `tsc`, `18` invalid/reordered class modifier recovery diffs (`async get/set`, `export foo`, etc., diagnosed in `tsc` checker), `9` context-insensitive `yield`/`await` outside generator/async functions, and `6` constructor modifier/quoted forms parsed as `Method`. (The ternary arrow-with-return-type diff `parserArrowFunctionExpression10.ts::fileTs.ts` is resolved by threading `allowReturnTypeInArrowFunction = false` recursively through `assign_expr_no_ret_arrow`, `cond_expr_no_ret_arrow`, and `arrow_fn_no_ret` with `&(nl COLON)` per `tsc`.)

## Known Boundaries vs. `tsc 6.0.3` `parseDiagnostics`

Every remaining divergence across all 14,928 units falls into documented parser-vs.-checker and context-sensitivity boundaries:

1. **`ehwaz_only_err` (`tsc` `parseDiagnostics == 0`, Ehwaz rejects — 151 in `conformance`, 84 in `compiler`, 4 across all 454 `.tsx` units)**:
   - **100%** (`235 / 235`) carry `tsc 6.0.3` checker diagnostics (`195` `TS1xxx` + `40` `TS2xxx`/`TS5xxx`/`TS7xxx`/`TS8xxx`/`TS17xxx`/`TS18xxx`), with **`0` zero-diagnostic valid TS/TSX units**: e.g., `async interface I {}`, `var;`, `for (var a, b of X)`, `class C extends A, B`, `using [a] = null`, `module in {}`, `foo({ name? })`, `new Date<A>`, and the 4 invalid-JSX negative tests (`jsxParsingError1.tsx`, `tsxTypeArgumentResolution.tsx`, `jsxIntrinsicElementsTypeArgumentErrors.tsx`, `jsxAttributeWithoutExpressionReact.tsx`).
2. **`ehwaz_only_ok` (`tsc` `parseDiagnostics > 0`, Ehwaz accepts — 128 in `conformance`, 18 in `compiler`; down from 163)**:
   - **String/template escape & legacy octal validation**: Invalid `\u{...}` / `\x` escapes inside string or template literals and strict-mode legacy octal literals (`01`) are not rejected in the lexer.
   - **Parameterized ECMAScript `[+Await]` / `[+Yield]` context-sensitive checks**: `async (a = await) => {}` and similar parameterized-grammar restrictions are handled context-sensitively in `tsc`.
   - **JSX matching closing-tag name equality & adjacent root elements**: Context-free JSX rules do not enforce `open_tag == close_tag` identifier equality (`<a></b>`) or reject adjacent sibling elements inside expression position without an enclosing fragment.
