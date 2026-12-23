# Kotlin 2.5.0 Grammar Fixtures for Ehwaz v2

This directory contains Ehwaz v2 Packrat + Pratt + Modal Lexer grammars for **Kotlin 2.5.0**:

- `kotlin_core.ehwaz` — shared lexer modes, tokens, expressions, types, declarations, and statements
- `kotlin.ehwaz` — `.kt` compilation unit entry point (`start kotlin_file`)
- `kotlin_script.ehwaz` — `.kts` script entry point (`start kotlin_script`)

## Verification Against `JetBrains/kotlin` (`v2.5.0`)

Verified with generated Rust 2024 parsers (`ehwaz generate --engine packrat`, compiled with `rustc --edition 2024 -O -D warnings`) against `JetBrains/kotlin` tag `v2.5.0` (`9e595e8c8769c928d75875e38cf9daa27f10105e`):

| Suite | Result |
|---|---|
| `compiler/tests-spec/testData/psi` | **109 / 109 (100.00%)** — 60/60 valid, 49/49 invalid |
| `compiler/psi/psi-impl/testData/psi` | **761 / 767 (99.22%)** — 454/455 valid (99.78%), 307/312 invalid (98.40%) |
| `compiler/testData/codegen/box` (7,740 files, 9,221 `.kt`/`.kts` units) | **9,220 / 9,221 (99.99%)** *(9,192 / 9,221 raw before stripping `<!DIAG!>` test-harness tags)* |

## Known Upstream `kotlinc` Bugs & Parser Boundaries

Across all 10,097 parsed Kotlin 2.5.0 units, every remaining non-match is attributed to an upstream `kotlinc` parser bug, a broken upstream test file, or the second-pass KDoc sub-parser boundary (0 Ehwaz grammar bugs):

### 1. Upstream `kotlinc` Type-Argument vs. Comparison Recovery Bug (`complicateLTGT.kt`)

- **Test**: `compiler/psi/psi-impl/testData/psi/complicateLTGT.kt`
  ```kotlin
  fun test(x: Int, y: Int) {
      if (x < (if (y > 115) 1 else 2)) {}
  }
  ```
- **Attribution**: **Upstream `kotlinc` parser bug** — tracked in Kotlin YouTrack by **`KT-89331`** (*Open*, explicitly diagnosing `x < (if (y > 0) 1 else -1)` vs. `>=` under Issue #3 "Recovery"), **`KT-8263`** (*Open*, cited on `compiler/testData/diagnostics/tests/syntax/complicatedLTGT.kt` and commit `67f9025f9eee`), **`KT-65087`** (*Open*, identical cascade on `false < ((2 != y) > false)`), **`KT-35811`** (*Open*), fixed sibling **`KT-52684`** (`complicateLTGTE.kt`), and **`Kotlin/KEEP#343`**.
- **Root cause in `kotlinc` v2.5.0**:
  - `KotlinExpressionParsing.java:409-420` (`parseCallSuffix`) commits to a `TYPE_ARGUMENT_LIST` solely when `tryParseTypeArgumentList()` returns `atGT` (`KotlinParsing.java:2536-2544`), without checking whether inner `PsiErrorElement`s were emitted.
  - `KotlinParsing.java:2282` (`parseTypeRefContents`, `LPAR` branch) passes `TokenSet.EMPTY` instead of `extraRecoverySet` (`TYPE_ARGUMENT_LIST_STOPPERS`), then rolls back to `(` and enters `parseFunctionType()`, which recovers past `if` and `(`, parses `y` as return type, and halts at `y > 115`'s `>` (`GT`). `tryParseTypeArgumentList()` sees `at(GT) == true`, consumes `>`, and commits (cascading 6 `PsiErrorElement`s).
  - By contrast, sibling `complicateLTGTE.kt` (`if (x < (if (y >= 115) 1 else 2)) {}`) parses with 0 errors in `kotlinc` only because `>=` is lexed as `GTEQ` instead of `GT`.
- **Ehwaz behavior**: Parses cleanly as a valid binary comparison per the official Kotlin Language Specification (`KotlinParser.g4`). Intentionally not emulated.

### 2. Upstream `kotlinc` Receiver-Annotation Oversight (`AnnotatedIntersections.kt`, Line 10)

- **Test**: `compiler/psi/psi-impl/testData/psi/AnnotatedIntersections.kt` line 10:
  ```kotlin
  fun <T> @ann (T & Any).foo8() {}
  ```
- **Attribution**: **Upstream `kotlinc` parser oversight** left behind by **`KT-31734`** (*Fixed*, commit `6a679d86ab37`).
- **Root cause in `kotlinc` v2.5.0**:
  - Commit `6a679d86ab37` (`KT-31734`) switched `parseTypeModifierList()` (`KotlinParsing.java:579-581`) from `DEFAULT` to `TYPE_CONTEXT` and added whitespace-rollback retry in `doParseModifierListBody()` (`KotlinParsing.java:597-613`) + `parseAnnotation()` (`KotlinParsing.java:971-992`), which is why `foo4(x: @ann (T & Any))` and `foo11(x: @ann (T & Any).() -> Unit)` parse with 0 errors in the same file.
  - However, `parseReceiverType()` (`KotlinParsing.java:1906-1925`) was missed and still calls `parseAnnotations(DEFAULT)` directly. On `@ann (T & Any).foo8()`, `DEFAULT` mode enters `(` as `VALUE_ARGUMENT_LIST`, errors on `&` without rolling back, stops at `Any`, causes `lastDotAfterReceiver()` to return `-1`, and emits 8 cascading `PsiErrorElement`s (`Annotations are not allowed in this position`).
  - Commit `302eacbf59fe` (`KT-26245`, 2021-08-09) originally added `AnnotatedIntersections.kt` **without** `// COMPILATION_ERRORS`; commit `55e1146048b2` (`KT-71787`, 2025-02-28) mechanically prepended `// COMPILATION_ERRORS` because its `.txt` snapshot contained `PsiErrorElement`s.
- **Ehwaz behavior**: Accepts `fun <T> @ann (T & Any).foo8() {}` cleanly, consistent with `foo4`/`foo11` and the official Kotlin Language Specification (`KotlinParser.g4`: `receiverType : typeModifiers? (parenthesizedType | nullableType | typeReference)`). Intentionally not emulated.

### 3. Upstream Broken Box Test File (`withExtensionReceiverInType.kt`)

- **Test**: `compiler/testData/codegen/box/contextParameters/withExtensionReceiverInType.kt` (lines 44 & 46):
  ```kotlin
  (with(C("!")){ property1( C("O"), C("K")) == "OK!")}) &&
  (with(C("!")){ test4()( C("O"), C("K")) == "OK!")})) "OK"
  ```
- **Attribution**: **Broken upstream test file** (no divergence; both `kotlinc` and Ehwaz reject the stray `)` inside `{ ... }` at `44:59` and `46:57`). Introduced in commit `4998637dbb6d` (`KQA-1566`, 2024-12-18) with `// IGNORE_BACKEND_K1: ANY`, `// IGNORE_BACKEND_K2: ANY` (later `// IGNORE_BACKEND: ANY` in `8ad92f175e7b` / `KT-85292`), and `// ISSUE: KT-74081` (*Fixed*), which masked the syntax error from CI.

### 4. KDoc Sub-Parser Boundary (4 `psi/kdoc/*` Tests)

- **Internal KDoc syntax errors (3 false accepts)**: `kdoc/IdentifiersWithBackticks.kt`, `kdoc/MarkdownLinkWithError.kt`, `kdoc/SeeEmpty.kt`. `kotlinc` runs an independent second-pass lexer/parser (`KDoc.flex` + `KDocParser.java` + `KDocLinkParser.kt`) on `DOC_COMMENT` tokens; `kotlin_core.ehwaz` skips `/** ... */` in `mode BLOCK_COMMENT`.
- **Unclosed nested comment inside KDoc (`kdoc/Simple.kt`, 1 false reject)**: Opens three nested comments (`/**`, `/*`, `/**`) and closes only two (`*/`, `*/`) at EOF. `Kotlin.flex` silently emits `DOC_COMMENT` on `<<EOF>>` and `KDocLexer` (non-nesting) accepts the trailing `*/`; Ehwaz's `mode BLOCK_COMMENT` enforces `eof error` (matching all 11 other `Unclosed comment` PSI tests).

### 5. General Structural Notes

- **Accept/reject parity vs. PSI tree shape**: Corpus validation verifies syntax validity agreement (absence vs. presence of `PsiErrorElement`) and 100% Ehwaz interpreter ↔ generated-Rust CST parity, not node-for-node isomorphism with `kotlinc`'s PSI tree or IntelliJ completion-oriented error-recovery shapes.
- **Newline suppression**: `kotlinc` toggles newlines dynamically from the parser via `SemanticWhitespaceAwarePsiBuilder.{disableNewlines, enableNewlines}`; `kotlin_core.ehwaz` models this via lexer `mode INSIDE` inside `(...)`/`[...]`, `expr_when` for `when` conditions, and explicit `nl` in type/argument/supertype rules (`super<...>`).
