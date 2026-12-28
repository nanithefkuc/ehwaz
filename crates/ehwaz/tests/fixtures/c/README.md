# C (C11 / C17 / C23 + GNU C) Grammar Fixture

Use **`c_packrat.ehwaz` with `--engine packrat`** for the C frontend. `c.ehwaz` with `--engine glr` remains the reference for checking ambiguities. Both grammars are standalone.

```sh
# From the repository root, with Ehwaz v2 on PATH:
ehwaz generate crates/ehwaz/tests/fixtures/c/c_packrat.ehwaz --engine packrat --target rust --out c.rs
clang -E -std=gnu23 input.c -o input.i
ehwaz parse crates/ehwaz/tests/fixtures/c/c_packrat.ehwaz input.i --engine packrat --tree
```

### Tree and ambiguity contract

Both engines nest one `PostfixExpr` per suffix. The `operand` field points to the preceding expression: in `p->a[i]++` the operands are `p->a[i]`, `p->a`, then `p`. A primary or compound literal has no `operand`. Consumers comparing older GLR trees should expect this additional field, not an additional node.

Packrat commits to one syntactic reading without consulting a typedef table. GLR can instead report `E_PARSE_AMBIGUOUS`. In particular:

- In `struct S { enum E : N + 1; };` and `: N * 2;`, both engines parse the complete width as an unnamed bit-field. If both readings work (`: N;`), Packrat chooses the underlying type `N`.
- In `int _Atomic (x);`, Packrat takes `_Atomic(x)` as a type specifier. `_Atomic` remains a qualifier when no complete parenthesized type follows.

Use GLR when detecting such ties matters. Neither frontend checks that a chosen name really denotes a type. Error locations can agree even when expected tokens or error codes differ.

## Scope

Both grammars cover preprocessed ISO C11 / C17 / C23 translation units (`clang -E` / `cpp` output, skipping `#line` markers) plus common GNU C and C89/K&R constructs encountered in real C codebases and compiler torture suites:

- **C11 / C17 / C23 features**: `_Generic` (including Clang's type-operand extension), `_Static_assert` / `static_assert`, `_Alignas` / `alignas`, `_Alignof` / `alignof`, `_Atomic` qualifier and `_Atomic(type)` specifier, `_Thread_local` / `thread_local`, `_BitInt(N)`, `typeof` / `typeof_unqual` (and GNU spellings), `constexpr`, `nullptr`, C23 `[[attr]]` standard attributes, C23 labels before declarations and before `}`, C23 `'` numeric digit separators, `0b` binary literals, `enum` underlying types (`enum E : T`), and empty `{}` initializers.
- **GNU C & legacy extensions**: `__attribute__((...))`, `__declspec(...)`, `__extension__`, `({ ... })` statement expressions, `__asm__` / `asm` inline assembly and symbol-label bindings, omitted middle ternary (`a ?: b`), `&&label` computed goto, `__label__` local label declarations, `case a ... b:` ranges, `[a ... b] = v` and `field: v` designated initializers, `__real` / `__imag`, `i`/`j` imaginary and `bf16` / `_Float*` / `_Decimal*` numeric suffixes, nested functions, K&R function definitions, calling convention qualifiers (`__cdecl`, `__stdcall`, etc.), and type-taking builtins (`__builtin_va_arg`, `__builtin_offsetof` / `offsetof`, `__builtin_types_compatible_p`, `__builtin_bit_cast`).
- **Declarative GLR disambiguation (zero lexer feedback hack)**:
  - Disjoint `decl_spec_builtin` vs. `decl_spec_typedef` vs. `decl_spec_implicit` factoring eliminates spurious declaration-specifier ambiguities without a typedef symbol table in the lexer.
  - Dangling `else` is resolved via `@longest(then_body)` on `selection_stmt`.
  - Statement vs. declaration in `block_item` (`T * p;` vs. `free(*p);` vs. `T (*fp)(int);`) is resolved via node-local `@prefer` / `@avoid` (`BlockTypedefDecl @prefer` > `BlockStmt` > `BlockTypedefParenDecl @avoid`).
  - Binary operator vs. unary cast (`(a) - b`, `(a) + b`, `(a) * b`, `(a) & b`) and chained expressions (`(a) + (b) - 1`) are resolved via `@prefer @longest(lhs)` on `Mul`/`Add`/`Sub`/`BitAnd`, while `(a)(b)` is resolved in favor of call via `@avoid` on `Cast` — preserving all unambiguous casts (`(int) -b`, `(T *) p`, `(T) x`).

## GLR Reference Metrics

- **File**: `c.ehwaz` (`101` rules, `164` terminals; width-100 formatted, zero diagnostics under `--engine glr`)
- **IELR(1) / RNGLR table**: `1,074` states, hybrid deterministic fast-path collapse with iterative heap-stack SPPF materialization
- **Compile time**: `~0.03s` (`ehwaz check --engine glr`), `~1.15s` (`rustc --release` under `#![deny(warnings)]`)

## GLR Reference Oracle Verification & Deep AST Parity

Verified against **Clang 23.1.7** (`-E -std=gnu23`, `-fsyntax-only -std=gnu23`, and `-Xclang -ast-dump=json`) and **GCC 16.2.1** (`-fsyntax-only -std=gnu17 -fpermissive` / `-std=gnu23`) across three external corpora:

1. **Clang Parser Test Suite** (`llvm/llvm-project` commit `785696b`, `clang/test/Parser/*.c`): 116 preprocessed files (34 Clang-valid, 82 Clang-rejected).
2. **GCC C Torture — Compile** (`gcc` commit `7a1ed45`, `gcc/testsuite/gcc.c-torture/compile`): 2,014 preprocessed files (`36.30 MB`).
3. **GCC C Torture — Execute** (`gcc` commit `7a1ed45`, `gcc/testsuite/gcc.c-torture/execute`): 1,922 preprocessed files (`10.03 MB`).

| Corpus | Oracle | Total | TP | TN | FR | FA | Recall | Specificity | Agreement | Strict AST Match | Excl. Typedef-Only |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `clang/test/Parser` | Clang 23.1.7 | 116 | 34 | 54 | 0 | 28 | **100.00%** | 65.85% | 75.86% | **31 / 34 (91.18%)** | **31 / 34 (91.18%)** |
| `gcc.c-torture/compile` | Clang 23.1.7 | 2,014 | 1,524 | 6 | 0 | 484 | **100.00%** | 1.22% | 75.97% | **1,428 / 1,523 (93.76%)** | **1,463 / 1,523 (96.06%)** |
| `gcc.c-torture/execute` | Clang 23.1.7 | 1,922 | 1,701 | 0 | 0 | 221 | **100.00%** | 0.00% | 88.50% | **1,528 / 1,701 (89.83%)** | **1,674 / 1,701 (98.41%)** |
| **Combined (Clang)** | **Clang 23.1.7** | **4,052** | **3,259** | **60** | **0** | **733** | **100.00%** | **7.57%** | **81.91%** | **2,987 / 3,258 (91.68%)** | **3,168 / 3,258 (97.24%)** |
| `gcc.c-torture/compile` | GCC 16.2.1 | 2,014 | 1,988 | 2 | 4 | 20 | **99.80%** | 9.09% | 98.81% | — | — |
| `gcc.c-torture/execute` | GCC 16.2.1 | 1,922 | 1,848 | 0 | 0 | 74 | **100.00%** | 0.00% | 96.15% | — | — |

- **Zero `E_PARSE_AMBIGUOUS` errors** across all 4,052 files (`30.4–30.9 MB/s` on `clang/test/Parser` & `compile`).
- **Corpus-wide Clang `-Xclang -ast-dump=json` structural parity** (`3,258 / 3,259` compared; 1 timeout `limits-caselabels.c >5s`; `3,066,957` total nodes compared, `632,391` in exact-match files):
  - **0 genuine `c.ehwaz` grammar, keyword, precedence, associativity, or dangling-else bugs** (after removing hardcoded `_Float32`/`_Float64`/`_Float128`/`_Float32x`/`_Float64x` keywords that collided with glibc `typedef __float128 _Float128;` and moving `__extension__ cast_expr` to `unary_expr` for `extension.c`).
  - **`181` documented context-free typedef disambiguation differences**: `86` `sizeof(ident)`, `82` `(T)(x)` call vs. cast, `6` `(T) op x` bin vs. cast, `4` typedef-fn-type var vs. func, `2` `alignof(ident)`, `1` `*(B *)&a`.
  - **`90` Clang semantic/desugaring differences**: `50` context-sensitive forward `RecordDecl`/`EnumDecl`, `25` semantic `InitListExpr` (brace elision / designator reordering / GNU range expansion), `7` `__sync_*` byte-width renaming, `3` C23 `true`/`false`, `1` inline tag hoisted from `sizeof`/cast (`920928-4.c`), `1` `AtomicExpr` arg order, `1` `__transparent_union__` implicit compound lit, `1` `__builtin_convertvector` type arg, `1` `pr110386-2.c` (`a_typedef_call_vs_cast` on `__v2di`/`__m64`).
  - *(Normalizations: skip implicit Clang builtins / `EmptyDecl` / `FileScopeAsmDecl` / attrs; unwrap `ImplicitCastExpr`/`ParenExpr`/`ConstantExpr`/`FullExpr`/`ExprWithCleanups`/`MaterializeTemporaryExpr`/`__extension__`/anon-record `MemberExpr`; unwrap `DeclStmt`; flatten compound labels/cases and drop C23 trailing-label `NullStmt`; wrap expr stmts; skip `ImplicitValueInitExpr`; normalize `a ?: b`, `PredefinedExpr`, `AtomicExpr`, `__real`/`__imag`, `alignof`/`__alignof__`.)*

## Documented Syntactic vs. Semantic Boundaries

- **Context-free typedef disambiguation**: Because Ehwaz parses purely syntactically without a typedef symbol table, `T * p;` inside a block resolves to a pointer declaration (`BlockTypedefDecl`), `f(x);` / `free(*p);` resolve to call expression statements (`BlockStmt`), and `(a) - b` / `(a) * b` / `(a)(b)` resolve to binary/call expressions while `(int) -b`, `(T *) p`, and `(T) x` resolve to casts. If a codebase declares a typedef `T` and writes `(T) -x` or `(T) *p`, a syntactic parser without symbol feedback interprets it as subtraction/multiplication; conversely, `a * b;` at statement start without a symbol table parses as a declaration.
- **Zero-specifier C89 implicit-int globals**: The only 4 GCC-17-valid misses in `gcc.c-torture/compile` (`931013-1.c`, `pr72802.c`, `pr90275.c`, `20101216-1.c`) are pre-C99 file-scope declarations with neither a type specifier nor a storage class (`c;`, `a, b, c;`, `g ();`), which are invalid in ISO C99/C11/C17/C23 and intentionally not accepted.
- **Negative tests (`clang/test/Parser`)**: 54 of 82 Clang-rejected tests are rejected syntactically; the remaining 28 fail Clang semantic or flag-gated checks (undeclared identifiers, type mismatches, redefinitions, pragma scope, or `-fdeclspec` / `-fenable-matrix` feature flags).
