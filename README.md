# Ehwaz

Ehwaz compiles an EBNF-like `.ehwaz` grammar into a self-contained lexer and parser for **Rust** or **Kotlin**. It supports three parsing strategies:

- **LL(k)** recursive descent (the default)
- **Pratt parsing** for expression rules with operator precedence
- **LALR(1)** table-driven parsing, including left-recursive grammars and precedence-based conflict resolution

Generated parsers expose a concrete syntax tree (CST), source spans, descriptive parse errors, and typed AST conversion for labeled LL grammars.

## Requirements

- Rust stable with Cargo; the minimum supported Rust version is **1.88** (edition 2024)
- Kotlin/JVM **2.1.21** with JDK **17** is the CI reference pair for generated Kotlin code

## Quick start

From the repository root:

```sh
cargo build
cargo run -- tests/fixtures/language.ehwaz --out-dir generated --target rust
```

Successful generation creates:

```text
generated/
├── parser.rs       # Parser.kt for --target kotlin
├── ir.json         # analyzed and lowered intermediate representation
└── manifest.json   # target, version, and generated-region hashes
```

Use the generated Rust parser:

```rust
mod generated {
    include!("generated/parser.rs");
}

fn main() {
    let input = "let answer: int = 42;";
    let mut parser = generated::Parser::from_source(input).expect("lexing failed");
    let cst = parser.parse().expect("parsing failed");

    println!("root: {}", cst.kind(cst.root()).as_str());
    if let Some(ast) = generated::cst_to_ast(&cst) {
        println!("{ast:#?}");
    }
}
```

`Parser::from_source` can fail during lexing; `Parser::parse` can fail with a `ParseError` containing a stable code, message, and byte span. LALR unexpected-token errors also expose the found token, expected token kinds, and parser context (state plus relevant grammar rules). Keep the input string alive as long as the Rust parser/CST because generated tokens borrow it.

## A complete grammar

```ehwaz
%grammar Language
%start module
%skip WHITESPACE
%skip COMMENT_SL

@import std.NUMBER
@import std.IDENT
@import std.WHITESPACE
@import std.COMMENT_SL

module = declarations:declaration declarations:declaration*

declaration = "let" name:IDENT
              (":" annotation:IDENT)?
              ("=" value:NUMBER)?
              ";"
```

Conventions:

- lowercase names define parser rules;
- UPPERCASE names define or reference terminals;
- string literals create exact-match terminals;
- labels such as `name:IDENT` become AST fields;
- `?`, `*`, and `+` mean optional, zero-or-more, and one-or-more;
- newlines normally terminate declarations, while explicit `;` is also accepted.

## Choosing a parser strategy

### LL(k): default

Use LL for ordinary predictive grammars. If `%type` is omitted, Ehwaz starts at LL(1) and automatically tries lookahead up to LL(4). An explicit `%type LL(k)` fixes the requested lookahead at exactly `k`.

```ehwaz
%type LL(1)
value = NUMBER | IDENT | "(" value ")"
```

LL grammars must not be left-recursive. Factor precedence into rules or use Pratt/LALR.

### Pratt: expressions inside an LL grammar

Use `@pratt` with `%op` when most of the grammar is predictive but one expression rule needs precedence and associativity.

```ehwaz
%op {
  infix(1, left)  { "+": Add, "-": Sub }
  infix(2, left)  { "*": Mul, "/": Div }
  infix(3, right) { "^": Pow }
}

@pratt expr
expr = primary (("+" | "-" | "*" | "/" | "^") primary)*
primary = NUMBER | "(" expr ")"
```

The Pratt rule must have the shape `atom (operator atom)*`.

### LALR(1): left recursion and grammar-wide precedence

Use `%type LALR` for table-driven parsing. LALR lookahead is always one token.

```ehwaz
%type LALR
%op {
  infix(1, left) { "+": Add }
  infix(2, left) { "*": Mul }
}

expr = expr "+" expr
     | expr "*" expr
     | "(" expr ")"
     | NUMBER
```

`%op` resolves shift/reduce conflicts using the rightmost terminal in a production and the declared associativity. Unresolved shift/reduce or reduce/reduce conflicts stop generation with diagnostics. `@pratt` cannot be combined with `%type LALR`.

LALR parsers keep `parse()` fail-fast and also provide opt-in recovery. Rust callers use `parse_recovering(RecoveryOptions::default())`; Kotlin callers use `parseRecovering()`. Both return a `ParseReport` containing the recovered CST and structured errors. Recovery discards unexpected tokens until parsing can resume and may insert a zero-width expected token for incomplete input at EOF. `RecoveryOptions.max_errors` / `maxErrors` bounds cascading diagnostics.

## CLI

```text
ehwaz <INPUT> [OPTIONS]
```

When working from this repository, replace `ehwaz` with `cargo run --`.

| Option | Default | Meaning |
|---|---:|---|
| `--target rust\|kotlin` | `rust` | Generated language |
| `--out-dir <DIR>` | `.` | Output directory (created if necessary) |
| `--entry <RULE>` | `%start` | Override the generated `parse()` entry rule |
| `--lib` | off | Generate without a top-level `parse()` entry |
| `--package <NAME>` | `com.ehwaz.generated` | Kotlin package |
| `--keep-trivia` | off | Include `@trivia` terminals in AST handling |
| `--emit-ir` | — | Compatibility no-op; `ir.json` is always emitted |

`--lib` and `--entry` are mutually exclusive. If neither `%start` nor `--entry` is present, generation succeeds with a warning but no top-level `parse()` method.

Examples:

```sh
# Rust LL parser
cargo run -- tests/fixtures/json.ehwaz --out-dir generated/json

# Kotlin parser
cargo run -- tests/fixtures/language.ehwaz \
  --target kotlin \
  --package com.example.language \
  --out-dir generated/kotlin

# LALR parser
cargo run -- tests/fixtures/lalr-prec-expr.ehwaz --out-dir generated/lalr

# Generate a grammar library without parse()
cargo run -- tests/fixtures/std.ehwaz --lib --out-dir generated/std
```

## Grammar reference at a glance

### Directives

| Directive | Purpose |
|---|---|
| `%grammar Name` | Required grammar namespace |
| `%start rule` | Default parse entry |
| `%type LL(k)` / `%type LALR` | Parser strategy |
| `%skip TERMINAL` | Remove matching tokens before parsing |
| `%version N` | Grammar version metadata |
| `%op { ... }` | Operator mapping, precedence, and associativity |

### Common annotations

| Annotation | Purpose |
|---|---|
| `@import std.NAME` | Import a built-in terminal |
| `@import "file.ehwaz"` | Import another grammar file |
| `@inline rule` | Inline a wrapper rule in the CST |
| `@expect rule "message"` | Customize an LL rule failure message |
| `@node`, `@field` | Customize generated AST metadata |
| `@trivia TERMINAL` | Preserve a token in CST while treating it as trivia |
| `@list rule { ... }` | Declare list metadata |
| `@pratt rule` | Select Pratt lowering for one LL rule |
| `@since(N)`, `@deprecated(N)` | Version metadata |

Built-in terminals: `NUMBER`, `INTEGER`, `HEX`, `OCT`, `BIN`, `IDENT`, `STRING_DQ`, `STRING_SQ`, `WHITESPACE`, `NEWLINE`, `WS_INLINE`, `COMMENT_SL`, and `COMMENT_ML`.

## Current limitations

- Generated parsers are fail-fast; they return the first lexer or parser error and do not recover to report multiple source errors.
- LL rules cannot be left-recursive unless the expression is handled through the supported Pratt shape.
- LALR currently has CST parity with LL, but labeled AST field capture is not yet equivalent to the LL backend.
- Typed AST inference works best when a label has one consistent target type/cardinality. Use explicit AST annotations for more complex shapes.
- The regex compiler does not support Unicode word-boundary assertions (`\b` and `\B`).

## Testing and benchmarks

```sh
cargo fmt --all -- --check
cargo clippy --workspace --all-targets --all-features --locked -- -D warnings
cargo test --workspace --all-targets --locked
scripts/ci/check-generated.sh
cargo bench -p ehwaz-bench
```

Integration tests generate, compile, and execute Rust and Kotlin parsers for representative LL/AST, JSON, Pratt, and LALR grammars.

## Documentation

- [Grammar reference](docs/schema-grammar.md)
- [CLI reference](docs/cli.md)
- [Generated backends and APIs](docs/backends.md)
- [Pipeline and architecture](docs/overview.md)
- [IR specification](docs/ir.md)
- [State review and roadmap](docs/roadmap.md)
