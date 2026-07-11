# CLI reference

The Cargo binary is `ehwaz`. From a source checkout, invoke the same CLI with `cargo run --`:

```text
ehwaz [OPTIONS] <INPUT>
cargo run -- [OPTIONS] <INPUT>
```

`INPUT` must be an existing `.ehwaz` grammar file.

## Options

| Option | Default | Description |
|---|---|---|
| `--target <rust|kotlin>` | `rust` | Generated language |
| `--out-dir <DIR>` | `.` | Output directory; created when missing |
| `--entry <RULE>` | grammar `%start` | Override the top-level parser entry |
| `--lib` | off | Omit the top-level `parse()` method |
| `--package <NAME>` | `com.ehwaz.generated` | Kotlin package name |
| `--keep-trivia` | off | Include `@trivia` terminals in AST handling |
| `--emit-ir` | — | Compatibility no-op; `ir.json` is always emitted |
| `-h`, `--help` | — | Print built-in help |

### Target

```sh
cargo run -- tests/fixtures/json.ehwaz --target rust --out-dir generated/json
cargo run -- tests/fixtures/json.ehwaz --target kotlin --out-dir generated/json-kotlin
```

Only lowercase `rust` and `kotlin` are accepted.

### Entry point

Without `--entry`, Ehwaz uses `%start`:

```ehwaz
%grammar Json
%start value
```

Override it with either a short rule name or a fully qualified rule ID:

```sh
cargo run -- tests/fixtures/json.ehwaz --entry pair --out-dir generated/pair
cargo run -- tests/fixtures/json.ehwaz --entry rule:Json.pair --out-dir generated/pair
```

If no `%start` or `--entry` exists, generation succeeds with a warning and the output has no top-level `parse()` method.

### Library mode

`--lib` intentionally omits `parse()` and is useful for terminal/rule libraries:

```sh
cargo run -- tests/fixtures/std.ehwaz --lib --out-dir generated/std
```

`--lib` and `--entry` are mutually exclusive and produce a CLI validation error when combined.

### Kotlin package

```sh
cargo run -- tests/fixtures/language.ehwaz \
  --target kotlin \
  --package com.example.language \
  --out-dir generated/kotlin
```

`--package` is accepted for Rust generation but has no effect there.

### Trivia

`--keep-trivia` affects terminals declared with `@trivia`; it does not undo `%skip`. A skipped token never reaches the parser, whereas trivia is available to CST/AST generation according to grammar metadata.

### Profiling-only pass control

A hidden `--skip-passes` option exists for compiler profiling and debugging. It accepts comma-separated pass groups:

- `C`: canonicalization optimizations
- `A`: analysis optimizations
- `L`: lowering optimizations

```sh
cargo run -- grammar.ehwaz --skip-passes C,A,L
```

Do not use this option for normal generation: disabling passes can change generated structure and performance.

## Output files

| File | Condition | Purpose |
|---|---|---|
| `parser.rs` | Rust target | Self-contained generated lexer/parser |
| `Parser.kt` | Kotlin target | Self-contained generated lexer/parser |
| `ir.json` | Always | Full compiler IR after analysis/lowering |
| `manifest.json` | Always | Target/version and generated-region hashes |

Existing generated files in the selected output directory may be overwritten. Use a dedicated directory rather than the repository root.

## Exit behavior

Ehwaz returns success only after grammar parsing, canonicalization, analysis, lowering, and code generation complete.

Typical failures include:

- missing input file;
- unsupported target;
- invalid grammar syntax or imports;
- undefined symbols or invalid regexes;
- LL conflicts or unsupported left recursion;
- unresolved LALR shift/reduce or reduce/reduce conflicts;
- output I/O failures.

Warnings (for example, a missing `%start`) are printed to stderr but do not fail generation.

## Copy/paste workflows

### Generate and compile Rust output

```sh
rm -rf generated/rust
cargo run -- tests/fixtures/language.ehwaz --target rust --out-dir generated/rust
rustc --edition 2024 generated/rust/parser.rs --crate-type lib
```

The generated file is usually included as a module in an application rather than executed directly.

### Generate and compile Kotlin output

```sh
rm -rf generated/kotlin
cargo run -- tests/fixtures/language.ehwaz \
  --target kotlin \
  --package com.example.generated \
  --out-dir generated/kotlin
kotlinc generated/kotlin/Parser.kt -d generated/kotlin/parser.jar
```

### Inspect IR without changing the grammar

```sh
cargo run -- tests/fixtures/lalr-prec-expr.ehwaz --out-dir generated/lalr
```

Then inspect `generated/lalr/ir.json`. `--emit-ir` is unnecessary.
