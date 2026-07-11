# Ehwaz (MVP)

Ehwaz is a parser-generator prototype that compiles a subset of `.ehwaz` grammar files into generated Rust lexer/parser code.

## Build

```sh
cargo build
```

## Test

```sh
cargo test
```

## Usage

```sh
ehwazc <input.ehwaz> [--target rust] [--out-dir <dir>] [--emit-ir] [--lib] [--entry <rule>]
```

`--emit-ir` is kept for compatibility; `ir.json` is emitted by default.

Examples:

```sh
# Generate Rust parser + manifest + IR
cargo run -- tests/fixtures/arith.ehwaz --out-dir out

# Generate library-style output (no top-level parse entry)
cargo run -- tests/fixtures/std.ehwaz --out-dir out --lib

# Override entry rule
cargo run -- tests/fixtures/json.ehwaz --out-dir out --entry value
```

## Generated Files

Output directory contains (always):

- `parser.rs` — generated Rust source
- `manifest.json` — generation manifest and region hashes
- `ir.json` — lowered IR JSON

## Current MVP Scope

- Lexer + parser for MVP `.ehwaz` subset
- Canonical, analyzed, and executable IR pipeline
- Rust backend code generation
- LL(1) conflict + left-recursion diagnostics

See `docs/schema-grammar.md` for the supported grammar subset.

## CLI Notes

- If `%start` is missing and `--lib` is not provided, `ehwazc` emits a warning and generates lexer/symbol artifacts without a top-level `parse()` entry.
- `--entry <rule>` overrides `%start` for generated parser entry selection.
- `--lib` and `--entry` are mutually exclusive.
