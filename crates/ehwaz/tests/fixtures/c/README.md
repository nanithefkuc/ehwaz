# C (C11 / C17 / C23 + GNU C) Grammar Fixture

This fixture is a stress-test grammar for Ehwaz v2 targeting the **RNGLR over IELR(1)** engine (`--engine glr`) with declarative SPPF disambiguation (`@prefer`, `@avoid`, `@longest(field)`) and hybrid deterministic fast-path collapse.

## Scope

`c.ehwaz` covers preprocessed ISO C11 / C17 / C23 translation units (`clang -E` / `cpp` output, skipping `#line` markers) plus common GNU C and C89/K&R constructs encountered in real C codebases and compiler torture suites:

- **C11 / C17 / C23 features**: `_Generic` (including Clang's type-operand extension), `_Static_assert` / `static_assert`, `_Alignas` / `alignas`, `_Alignof` / `alignof`, `_Atomic` qualifier and `_Atomic(type)` specifier, `_Thread_local` / `thread_local`, `_BitInt(N)`, `typeof` / `typeof_unqual` (and GNU spellings), `constexpr`, `nullptr`, C23 `[[attr]]` standard attributes, C23 labels before declarations and before `}`, C23 `'` numeric digit separators, `0b` binary literals, `enum` underlying types (`enum E : T`), and empty `{}` initializers.
- **GNU C & legacy extensions**: `__attribute__((...))`, `__declspec(...)`, `__extension__`, `({ ... })` statement expressions, `__asm__` / `asm` inline assembly and symbol-label bindings, omitted middle ternary (`a ?: b`), `&&label` computed goto, `__label__` local label declarations, `case a ... b:` ranges, `[a ... b] = v` and `field: v` designated initializers, `__real` / `__imag`, `i`/`j` imaginary and `bf16` / `_Float*` / `_Decimal*` numeric suffixes, nested functions, K&R function definitions, calling convention qualifiers (`__cdecl`, `__stdcall`, etc.), and type-taking builtins (`__builtin_va_arg`, `__builtin_offsetof` / `offsetof`, `__builtin_types_compatible_p`, `__builtin_bit_cast`).
- **Declarative GLR disambiguation (zero lexer feedback hack)**:
  - Disjoint `decl_spec_builtin` vs. `decl_spec_typedef` vs. `decl_spec_implicit` factoring eliminates spurious declaration-specifier ambiguities without a typedef symbol table in the lexer.
  - Dangling `else` is resolved via `@longest(then_body)` on `selection_stmt`.
  - Statement vs. declaration in `block_item` (`T * p;` vs. `free(*p);` vs. `T (*fp)(int);`) is resolved via node-local `@prefer` / `@avoid` (`BlockTypedefDecl @prefer` > `BlockStmt` > `BlockTypedefParenDecl @avoid`).
  - Binary operator vs. unary cast (`(a) - b`, `(a) + b`, `(a) * b`, `(a) & b`) and chained expressions (`(a) + (b) - 1`) are resolved via `@prefer @longest(lhs)` on `Mul`/`Add`/`Sub`/`BitAnd`, while `(a)(b)` is resolved in favor of call via `@avoid` on `Cast` — preserving all unambiguous casts (`(int) -b`, `(T *) p`, `(T) x`).

## Grammar & Engine Metrics

- **File**: `c.ehwaz` (101 rules, 169 terminals; width-100 formatted, zero diagnostics under `--engine glr`)
- **IELR(1) / RNGLR table**: `1,084` states, `1,142` conflict ranges, hybrid deterministic fast-path collapse with iterative heap-stack SPPF materialization
- **Compile time**: `~0.03s` (`ehwaz check --engine glr`), `~1.59s` (`rustc --release` under `#![deny(warnings)]`)

## Oracle Verification

Verified against **Clang 23.1.7** (`-E -std=gnu23`, `-fsyntax-only -std=gnu23`, and `-Xclang -ast-dump=json`) and **GCC 16.2.1** (`-fsyntax-only -std=gnu17 -fpermissive` / `-std=gnu23`) across three external corpora:

1. **Clang Parser Test Suite** (`llvm/llvm-project` commit `785696b`, `clang/test/Parser/*.c`): 116 preprocessed files (34 Clang-valid, 82 Clang-rejected).
2. **GCC C Torture — Compile** (`gcc` commit `7a1ed45`, `gcc/testsuite/gcc.c-torture/compile`): 2,014 preprocessed files (`36.30 MB`).
3. **GCC C Torture — Execute** (`gcc` commit `7a1ed45`, `gcc/testsuite/gcc.c-torture/execute`): 1,922 preprocessed files (`10.03 MB`).

| Corpus | Oracle | Files | Size | Oracle-Valid Recall | Throughput |
| --- | --- | ---: | ---: | ---: | ---: |
| `clang/test/Parser` | Clang 23.1.7 (`-std=gnu23`) | 116 | 0.09 MB | **34 / 34 (100.00%)** | 31.35 MB/s (`0.003s`) |
| `gcc.c-torture/compile` | Clang 23.1.7 (`-std=gnu23`) | 2,014 | 36.30 MB | **1,524 / 1,524 (100.00%)** | 28.35 MB/s (`1.280s`) |
| `gcc.c-torture/execute` | Clang 23.1.7 (`-std=gnu23`) | 1,922 | 10.03 MB | **1,701 / 1,701 (100.00%)** | 13.62 MB/s (`0.737s`) |
| **Combined (Clang-valid)** | **Clang 23.1.7** | **4,052** | **46.42 MB** | **3,259 / 3,259 (100.00%)** | **23.0 MB/s (`2.02s`)** |
| `gcc.c-torture/compile` | GCC 16.2.1 (`gnu17`/`gnu23`) | 2,014 | 36.30 MB | **1,988 / 1,992 (99.80%)** | 26.85 MB/s (`1.352s`) |
| `gcc.c-torture/execute` | GCC 16.2.1 (`gnu17`/`gnu23`) | 1,922 | 10.03 MB | **1,848 / 1,848 (100.00%)** | 13.07 MB/s (`0.768s`) |

- **Zero `E_PARSE_AMBIGUOUS` errors** across all 4,052 files.
- **Clang `-Xclang -ast-dump=json` structural parity**: **10 / 10** passed on canonical disambiguation, C23, and GNU extension cases (verifying outer-`IfOnly` / inner-`IfElse` dangling else, `VarDecl` vs. `CallExpr` on `T *p;` / `free(*p);` / `T (*fp)(int);`, `BinaryOperator` vs. `CStyleCastExpr` on `(a) - b`, `(a) + (b) - 1`, `(int) -b + (T) b + *(T *) p`, and `(a)(b)`).

## Documented Syntactic vs. Semantic Boundaries

- **Context-free typedef disambiguation**: Because Ehwaz parses purely syntactically without a typedef symbol table, `T * p;` inside a block resolves to a pointer declaration (`BlockTypedefDecl`), `f(x);` / `free(*p);` resolve to call expression statements (`BlockStmt`), and `(a) - b` / `(a) * b` / `(a)(b)` resolve to binary/call expressions while `(int) -b`, `(T *) p`, and `(T) x` resolve to casts. If a codebase declares a typedef `T` and writes `(T) -x` or `(T) *p`, a syntactic parser without symbol feedback interprets it as subtraction/multiplication; conversely, `a * b;` at statement start without a symbol table parses as a declaration.
- **Zero-specifier C89 implicit-int globals**: The only 4 GCC-17-valid misses in `gcc.c-torture/compile` (`931013-1.c`, `pr72802.c`, `pr90275.c`, `20101216-1.c`) are pre-C99 file-scope declarations with neither a type specifier nor a storage class (`c;`, `a, b, c;`, `g ();`), which are invalid in ISO C99/C11/C17/C23 and intentionally not accepted.
- **Negative tests (`clang/test/Parser`)**: 54 of 82 Clang-rejected tests are rejected syntactically; the remaining 28 fail Clang semantic or flag-gated checks (undeclared identifiers, type mismatches, redefinitions, pragma scope, or `-fdeclspec` / `-fenable-matrix` feature flags).
