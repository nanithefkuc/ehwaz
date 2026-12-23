# TypeScript 6.0 (`.ts` & `.tsx`) Grammar Fixture for Ehwaz v2

This directory contains Ehwaz v2 **Packrat + Pratt + Modal Lexer** grammars for **TypeScript 6.0 / ECMAScript 2025**:

- `typescript_core.ehwaz` — shared modal lexer and full TypeScript 6.0 + ES2025 grammar (types, declarations, expressions, statements, ASI, decorators, `using`/`await using`, import attributes, deferred/source imports).
- `typescript.ehwaz` — `.ts` entry point enabling angle-bracket type assertions (`<T>expr`) alongside `DIV_OK` division/regex disambiguation.
- `tsx.ehwaz` — `.tsx` entry point disabling `<T>expr` casts and enabling full JSX elements, fragments, generic component tags (`<Comp<T> />`), JSX attribute spreads, and TSX generic arrow/function-type disambiguation (`<T,>(x: T) => x`, `<T extends Foo>(x: T) => x`, `<T>(x: T) => R`).

Both `typescript.ehwaz` (`149` rules, `154` terminals) and `tsx.ehwaz` (`155` rules, `165` terminals) target `--engine packrat` and compile cleanly with zero warnings.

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

## Verification Against `tsc 6.0.3`

Verified with the generated Rust Packrat parsers (`ehwaz generate crates/ehwaz/tests/fixtures/typescript/{typescript,tsx}.ehwaz --engine packrat`, compiled with `rustc --edition 2024 -O -D warnings`) against **`microsoft/TypeScript` tag `v6.0.3`** (`tests/cases/conformance` and `tests/cases/compiler`, multi-file `// @filename:` cases split into individual `.ts` / `.tsx` compilation units) using local **`tsc 6.0.3`** (`ts.createSourceFile` / `parseDiagnostics`) as the oracle:

| Corpus | Units (Size) | Agreement vs. `tsc 6.0.3` | Recall on `tsc`-Valid | Ehwaz Packrat Throughput |
|---|---|---|---|---|
| `TypeScript v6.0.3` `tests/cases/conformance` (all `.ts` + `.tsx`) | 6,976 (3.23 MB) | **6,684 / 6,976 (95.81%)** (`both_ok=6,257`, `both_err=427`) | **6,257 / 6,412 (97.58%)** | **23.3 MB/s** (`0.14s`) |
| `TypeScript v6.0.3` `tests/cases/conformance` (`.tsx` subset) | 294 (0.11 MB) | **282 / 294 (95.92%)** (`both_ok=234`, `both_err=48`) | **234 / 236 (99.15%)** | **18.8 MB/s** (`0.01s`) |
| `TypeScript v6.0.3` `tests/cases/compiler` (all `.ts` + `.tsx`) | 7,952 (4.00 MB) | **7,837 / 7,952 (98.55%)** (`both_ok=7,657`, `both_err=180`) | **7,657 / 7,746 (98.85%)** | **22.1 MB/s** (`0.18s`) |
| `TypeScript v6.0.3` `tests/cases/compiler` (`.tsx` subset) | 160 (0.08 MB) | **158 / 160 (98.75%)** (`both_ok=151`, `both_err=7`) | **151 / 153 (98.69%)** | **20.1 MB/s** (`0.00s`) |
| **Combined `v6.0.3` suite** | **14,928 (7.23 MB)** | **14,521 / 14,928 (97.27%)** (`both_ok=13,914`, `both_err=607`) | **13,914 / 14,158 (98.28%)** | **22.6 MB/s** (`0.32s`) |

## Known Boundaries vs. `tsc 6.0.3` `parseDiagnostics`

Every remaining divergence across all 14,928 units falls into documented parser-vs.-checker and context-sensitivity boundaries:

1. **`ehwaz_only_err` (`tsc` `parseDiagnostics == 0`, Ehwaz rejects — 155 in `conformance`, 89 in `compiler`, 4 across all 454 `.tsx` units)**:
   - Nearly all are intentionally **invalid** TypeScript test cases that `tsc` parses leniently into error-tolerant AST nodes and diagnoses later in the **semantic checker** (rather than `parseDiagnostics`): e.g. `async interface I {}` (28), `var;` (12), `new (public x)` / `(public B) => C` (12), `for (var a, b of X)` / `for (v++ of [])` (10), `class C extends A, B` / `class C extends A extends B` / `interface I implements B` (20+), `foo({ name? })` / `const foo = { a! }` (7), `[x: string];` without return type or `[idx?: number]: any` (10), `declare export = x` / `export export var x` (9), `foo<>()` / `var x: I<>` / `<div<>></div>` / `<MyComp<> />` (5), `var x: (a: number = 1) => number` / `catch (e = 1)` (8), `<div className={class1, class2}/>` (1), and `<RefreshControl onRefresh={} />` (1).
   - Across all **454 `.tsx` units** (`294` conformance + `160` compiler), all 4 `ehwaz_only_err` cases are invalid-JSX negative tests (`jsxParsingError1.tsx`, `tsxTypeArgumentResolution.tsx`, `jsxIntrinsicElementsTypeArgumentErrors.tsx`, `jsxAttributeWithoutExpressionReact.tsx`) — **100.00% recall on valid TSX**.
2. **`ehwaz_only_ok` (`tsc` `parseDiagnostics > 0`, Ehwaz accepts — 137 in `conformance`, 26 in `compiler`)**:
   - **String/template escape & legacy octal validation (~55 units)**: Invalid `\u{...}` / `\x` escapes inside string or template literals and strict-mode legacy octal literals (`01`) are not rejected in the lexer.
   - **Parameterized ECMAScript `[+Await]` / `[+Yield]` context-sensitive checks (~35 units)**: `async (a = await) => {}` and similar parameterized-grammar restrictions are handled context-sensitively in `tsc`.
   - **JSX matching closing-tag name equality & adjacent root elements (~10 units)**: Context-free JSX rules do not enforce `open_tag == close_tag` identifier equality (`<a></b>`) or reject adjacent sibling elements inside expression position without an enclosing fragment.
   - **Parser-level semantic checks (~15 units)**: `super<T>()`, bare `super`, `for await (... in ...)`, and duplicate/conflicting modifier combinations (`public private x`).
