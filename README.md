# Ehwaz

Ehwaz is a parser generator that compiles `.ehwaz` grammar files into generated lexer/parser code. It supports **Rust** and **Kotlin** targets and produces recursive-descent parsers from an EBNF-like grammar language.

## Quick Start

```sh
# Build
cargo build

# Generate a parser from a grammar
cargo run -- tests/fixtures/arith.ehwaz --out-dir out

# Use the generated parser in your Rust project
```

The generated output includes a complete lexer (DFA-based), a CST, an AST, and a recursive-descent parser — all in a single file.

## CLI Usage

```
ehwazc <input.ehwaz> [OPTIONS]
```

| Flag | Description |
|------|-------------|
| `--target <rust\|kotlin>` | Target language (default: `rust`) |
| `--out-dir <dir>` | Output directory (default: `.`) |
| `--lib` | Treat grammar as a library — no top-level `parse()` entry point |
| `--entry <rule>` | Override the parser entry point rule |
| `--emit-ir` | Accepted for compatibility; `ir.json` is always emitted |
| `--package <name>` | Kotlin package name (default: `com.ehwaz.generated`) |
| `--keep-trivia` | Keep `@trivia` terminals in the generated AST |
| `--skip-passes C,A,L` | Skip optimization pass groups (hidden, for profiling) |

### Examples

```sh
# Generate a Rust parser with default entry point
cargo run -- tests/fixtures/json.ehwaz --out-dir out

# Generate as a library (no parse() entry point)
cargo run -- tests/fixtures/std.ehwaz --out-dir out --lib

# Override the entry rule
cargo run -- tests/fixtures/json.ehwaz --out-dir out --entry pair

# Generate Kotlin code
cargo run -- tests/fixtures/arith.ehwaz --target kotlin --out-dir out --package com.example.parser
```

`--lib` and `--entry` are mutually exclusive.

## Generated Output

The output directory contains:

| File | Description |
|------|-------------|
| `parser.rs` / `Parser.kt` | Generated source: tokens, lexer (DFA-based), CST, AST, and recursive-descent parser |
| `ir.json` | Lowered IR in JSON — a complete, self-contained representation of the grammar |
| `manifest.json` | Generation manifest with SHA-256 hashes for each generated region and the IR |

## Grammar Language (`.ehwaz`)

A `.ehwaz` file is an EBNF-like grammar with directives and annotations:

```ehwaz
%grammar Arith
%start expr
%skip WHITESPACE

@import std.NUMBER
@import std.WHITESPACE

expr   = term (("+" | "-") term)*
term   = factor (("*" | "/") factor)*
factor = NUMBER | "(" expr ")"
```

### Directives

| Directive | Purpose |
|-----------|---------|
| `%grammar <Name>` | Declare the grammar name (required) |
| `%start <rule>` | Set the parser entry point |
| `%skip <TERMINAL>` | Mark a terminal as skipped whitespace |
| `%version <N>` | Grammar version number |
| `%type LL(<k>)` | Declare parser type and lookahead |
| `%op { name = [...] }` | Declare operator groups with binding power and associativity for Pratt parsing |

### Annotations

| Annotation | Purpose |
|------------|---------|
| `@import std.<TERMINAL>` | Import a built-in terminal definition |
| `@import "<file>"` | Include another `.ehwaz` file |
| `@inline <rule>` | Suppress CST node wrapping for a rule |
| `@expect <rule> "msg"` | Custom parse-failure message |
| `@node <rule> Name` | Declare an AST node type for a rule |
| `@field <rule> { ... }` | Override AST field declarations |
| `@trivia <TERMINAL>` | Keep terminal in CST but exclude from AST by default |
| `@list <rule> { separator, allowTrailing }` | Declare a list pattern |
| `@pratt <rule>` | Lower the rule as a Pratt (precedence-climbing) parser |
| `@since(<N>)` / `@deprecated(<N>)` | Version tracking on terminals |

### Expressions

| Form | Meaning |
|------|---------|
| `a b c` | Sequence |
| `a \| b` | Alternative |
| `a?` | Optional (0 or 1) |
| `a*` | Zero or more |
| `a+` | One or more |
| `"literal"` | String literal terminal |
| `/regex/` | Regex terminal |
| `name:expr` | Labeled sub-expression (field binding) |
| `expr@op` | Operator annotation |
| `UPPERCASE` | Named terminal reference |

### Built-in Standard Terminals (`std`)

The standard library provides these pre-defined terminals:

`NUMBER`, `INTEGER`, `HEX`, `OCT`, `BIN`, `IDENT`, `STRING_DQ`, `STRING_SQ`, `WHITESPACE`, `NEWLINE`, `WS_INLINE`, `COMMENT_SL`, `COMMENT_ML`

## Pipeline Architecture

```
Source (.ehwaz)
  │
  ▼
Lexer ──► Parser ──► Surface IR
                        │
                        ▼
                   Canonicalizer ──► Canonical IR (ir.json)
                        │
                        ▼
                     Analyzer ──► Analyzed IR (FIRST/FOLLOW, decisions, diagnostics)
                        │
                        ▼
                     Lowerer ──► Executable Parser IR
                        │
                        ▼
               Backend (Rust / Kotlin)
                        │
                        ▼
            Generated Code (parser.rs / Parser.kt)
```

## Testing

```sh
cargo test
```

Integration tests compile and run generated parsers against fixture grammars and payload inputs.

## Documentation

- [Schema Grammar Reference](docs/schema-grammar.md) — full `.ehwaz` language specification
- [Pipeline & Architecture](docs/overview.md) — compiler pipeline and module architecture
- [IR Specification](docs/ir.md) — Canonical IR JSON format
- [Backends](docs/backends.md) — code generation details for Rust and Kotlin
- [CLI Reference](docs/cli.md) — full command-line interface reference
