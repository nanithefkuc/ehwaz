# CLI Reference

Complete command-line interface reference for `ehwazc`, the Ehwaz parser generator compiler.

## Synopsis

```
ehwazc <input.ehwaz> [OPTIONS]
```

## Arguments

| Argument | Required | Description |
|----------|----------|-------------|
| `<input.ehwaz>` | Yes | Path to the `.ehwaz` grammar file to compile |

## Options

### `--target <rust|kotlin>`

Target language for generated code.

- **Default:** `rust`
- **Values:** `rust`, `kotlin`

```sh
ehwazc grammar.ehwaz --target rust
ehwazc grammar.ehwaz --target kotlin
```

### `--out-dir <dir>`

Output directory for generated files.

- **Default:** `.` (current directory)

```sh
ehwazc grammar.ehwaz --out-dir out
ehwazc grammar.ehwaz --out-dir gen/parser
```

The directory is created if it does not exist.

### `--lib`

Treat the input grammar as a library. No top-level `parse()` entry point is generated. This is useful for grammars that only define terminals and rules for import by other grammars.

```sh
ehwazc std.ehwaz --lib --out-dir out
```

Cannot be used together with `--entry`.

### `--entry <rule>`

Override the parser entry point rule. By default, the entry point is taken from `%start` in the grammar.

The rule can be specified as a short name or a fully-qualified ID:

```sh
# Short name
ehwazc json.ehwaz --entry pair

# Full ID
ehwazc json.ehwaz --entry rule:Json.pair
```

If `%start` is missing and `--entry` is not provided, a warning is emitted and only lexer/symbol artifacts are generated without a `parse()` entry point.

Cannot be used together with `--lib`.

### `--package <name>`

Kotlin package name for generated code. Only meaningful with `--target kotlin`.

- **Default:** `com.ehwaz.generated`

```sh
ehwazc grammar.ehwaz --target kotlin --package com.example.parser
```

### `--keep-trivia`

Keep `@trivia` terminals in the generated AST (they are always kept in the CST). By default, trivia terminals (e.g., comments, whitespace marked with `@trivia`) are excluded from the AST. Use this flag to include them, which is useful for linters, formatters, and LSPs that need to preserve comments and whitespace in the semantic tree.

```sh
ehwazc grammar.ehwaz --keep-trivia
```

### `--emit-ir`

Accepted for backward compatibility. `ir.json` is always emitted regardless of this flag.

```sh
ehwazc grammar.ehwaz --emit-ir  # no-op; ir.json is always emitted
```

### `--skip-passes <passes>`

Skip specific optimization pass groups. **Hidden flag** intended for per-pass performance profiling.

- **Format:** Comma-separated uppercase letters: `C`, `A`, `L`
- **C:** Skip canonicalizer passes (C1–C4)
- **A:** Skip analyzer passes (A1–A5)
- **L:** Skip lowerer passes (L1–L4)

```sh
# Skip analyzer passes only
ehwazc grammar.ehwaz --skip-passes A

# Skip all passes
ehwazc grammar.ehwaz --skip-passes C,A,L
```

## Exit Codes

| Code | Meaning |
|------|---------|
| 0 | Success |
| 1 | Error (any failure) |

## Validation Errors

`ehwazc` validates CLI arguments before running the pipeline:

| Error | Cause |
|-------|-------|
| `Input file does not exist: <path>` | The input file path is not found |
| `Unsupported target '<target>'. Supported targets: rust, kotlin` | `--target` is not `rust` or `kotlin` |
| `--lib cannot be used together with --entry` | Both `--lib` and `--entry` were provided |

## Pipeline Errors

Errors during compilation are reported to stderr with context:

```
Error: analysis failed with diagnostics:
- LL(1) conflict: multiple alternatives can start with the same token.
- Left-recursive cycle detected: expr -> term -> factor -> expr
```

### Warnings

Warnings are emitted to stderr but do not abort the pipeline:

```
warning: grammar has no %start rule and --lib was not provided; generating lexer/symbols without top-level parser entry point
```

## Environment

`ehwazc` does not use any environment variables. All configuration is through CLI arguments and the grammar file itself.

## Examples

### Basic usage

```sh
# Generate a Rust parser
ehwazc grammar.ehwaz --out-dir out

# The generated file is at out/parser.rs
```

### Library mode

```sh
# Define terminals for reuse
ehwazc tokens.ehwaz --lib --out-dir out

# Import in another grammar
# tokens.ehwaz:  %grammar Tokens
# main.ehwaz:    @import "tokens.ehwaz"
```

### Kotlin target

```sh
ehwazc grammar.ehwaz --target kotlin --out-dir gen --package com.myapp.parser

# Generated file: gen/Parser.kt
# Package: com.myapp.parser
```

### Entry point override

```sh
# Grammar has %start expr, but you want to parse individual statements
ehwazc grammar.ehwaz --entry statement --out-dir out
```

### Using with cargo run

```sh
# From the Ehwaz project root
cargo run -- tests/fixtures/arith.ehwaz --out-dir out
cargo run -- tests/fixtures/json.ehwaz --target kotlin --out-dir out
```

## Output Files

After a successful run, the output directory contains:

| File | Always? | Description |
|------|---------|-------------|
| `parser.rs` | With `--target rust` | Generated Rust parser |
| `Parser.kt` | With `--target kotlin` | Generated Kotlin parser |
| `ir.json` | Always | Lowered IR in JSON |
| `manifest.json` | Always | Generation manifest with hashes |