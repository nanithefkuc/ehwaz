# Generated backends and APIs

Ehwaz supports `rust` and `kotlin`. Each backend emits one self-contained source file plus `ir.json` and `manifest.json`.

| Target | Source file | Default package/module behavior |
|---|---|---|
| Rust | `parser.rs` | Include or compile as a Rust module |
| Kotlin | `Parser.kt` | Package `com.ehwaz.generated`, configurable with `--package` |

The source file is divided into deterministic `tokens`, `lexer`, `cst`, `ast`, and `parser` regions. `manifest.json` records each region's SHA-256 hash; it is metadata, not an incremental build engine by itself.

## Shared behavior

Both targets generate:

- token kinds and byte spans;
- a DFA lexer with longest-match semantics;
- an arena-backed CST;
- AST types/conversion derived from labels and AST annotations;
- either an LL/Pratt driver or an LALR table driver;
- fail-fast `ParseError` values containing a message and source byte span.

`%skip` terminals still have token kinds because the lexer must recognize them, but skipped tokens are filtered from the parser stream. `@trivia` is different: trivia can be retained in the CST and handled separately from semantic AST fields.

## Rust API

### Include the generated file

```rust
mod generated {
    include!("path/to/parser.rs");
}
```

For generated code committed under `src/`, a normal `mod generated;` declaration also works.

### Lex and parse

```rust
let input = "let answer = 42;";
let mut parser = generated::Parser::from_source(input)?;
let cst = parser.parse()?;
```

Verified public shape:

```rust
pub struct Token<'a> {
    pub kind: TokenKind,
    pub text: &'a str,
    pub span: Span,
}

pub struct Parser<'a> { /* private fields */ }

impl<'a> Parser<'a> {
    pub fn from_source(input: &'a str) -> ParseResult<Self>;
    pub fn new(tokens: Vec<Token<'a>>) -> Self;
    pub fn parse(&mut self) -> ParseResult<Cst<'a>>; // omitted in --lib mode
}

pub type ParseResult<T> = Result<T, ParseError>;
```

The parser, tokens, and CST borrow `input`; do not drop or mutate the input while they are in use.

### Inspect the CST

```rust
let root = cst.root();
println!("{}", cst.kind(root).as_str());

for child in cst.children(root) {
    let node = cst.node(child);
    println!("{}", node.kind.as_str());
}
```

A `CstNode` stores a `NodeKind` plus either branch child-range data or a leaf token. Child IDs live in a shared flat arena; nodes do not contain parent/sibling pointers.

### Convert to the typed AST

```rust
if let Some(ast) = generated::cst_to_ast(&cst) {
    println!("{ast:#?}");
}
```

The function returns `None` when the root does not map to a generated AST node. Generated AST field names and cardinality come from labels such as `name:IDENT`, repeated labels, and explicit AST annotations.

### Handle errors

```rust
match generated::Parser::from_source(input) {
    Ok(mut parser) => match parser.parse() {
        Ok(cst) => { /* use cst */ }
        Err(error) => eprintln!(
            "parse error at bytes {}..{}: {}",
            error.span.start,
            error.span.end,
            error.message,
        ),
    },
    Err(error) => eprintln!("lex error: {}", error.message),
}
```

LL mismatches name the expected and found token. LALR errors derive all valid terminals from the current ACTION-table state and report `expected one of ..., found ...` when several continuations are possible.

## Kotlin API

### Compile and import

```sh
cargo run -- grammar.ehwaz \
  --target kotlin \
  --package com.example.generated \
  --out-dir generated

kotlinc generated/Parser.kt Main.kt -include-runtime -d parser.jar
```

### Lex and parse

```kotlin
import com.example.generated.ParseResult
import com.example.generated.Parser

val input = "let answer = 42;"
val parser = when (val result = Parser.fromSource(input)) {
    is ParseResult.Ok -> result.value
    is ParseResult.Err -> error(result.error.message)
}
val cst = when (val result = parser.parse()) {
    is ParseResult.Ok -> result.value
    is ParseResult.Err -> error(result.error.message)
}
```

A convenience extension is generated:

```kotlin
val parser = Parser.fromSource(input).getOrElse { error(it.message) }
val cst = parser.parse().getOrElse { error(it.message) }
```

Verified public shape:

```kotlin
data class Token(
    val kind: TokenKind,
    val start: UInt,
    val end: UInt,
)

class Parser(val input: String, private val tokens: List<Token>) {
    companion object {
        fun fromSource(input: String): ParseResult<Parser>
    }

    fun parse(): ParseResult<Cst> // omitted in --lib mode
}
```

Token text is recovered with `token.text(input)`.

### Inspect the CST and AST

```kotlin
val root = cst.root
println(cst.kind(root).asStr())

for (child in cst.children(root)) {
    println(cst.node(child).kind.asStr())
}

val ast = cstToAst(cst, input)
println(ast)
```

Kotlin AST conversion needs the original input because tokens store spans rather than copied strings.

## Parser strategies

### LL(k)

The backend emits one method per rule and dispatches choices using analyzed lookahead sets. It does not backtrack. Optionals and repetitions inspect lookahead before consuming input.

### Pratt

An `@pratt` rule emits a precedence-climbing loop driven by `%op` metadata. The surrounding grammar remains LL.

### LALR(1)

The backend emits compact ACTION/GOTO/production tables and a state-stack driver:

- shift: consume a token and push the target state;
- reduce: pop the production length, create a CST branch, then follow GOTO;
- accept: return the completed CST;
- error: report the current token, byte span, and valid terminals for the state.

## Lexer behavior

The generated lexer combines terminal patterns into a DFA and uses longest match. If two terminals accept the same longest span, terminal priority breaks the tie; exact literals normally outrank regex terminals. A byte that cannot begin any token returns a lexer error rather than being silently skipped.

## Output metadata

`manifest.json` has this shape:

```json
{
  "ir_hash": "sha256:...",
  "target": "rust",
  "backend_version": "0.1.0",
  "generated_files": [
    {
      "path": "parser.rs",
      "regions": [
        {
          "owner": "parser",
          "start_marker": "// <ehwaz:region parser:start>",
          "end_marker": "// <ehwaz:region parser:end>",
          "content_hash": "sha256:..."
        }
      ]
    }
  ]
}
```

`ir_hash` is based on serialized IR and is therefore independent of the selected target. Region hashes allow external tooling to detect changes or verify generated content.

## Current portability constraints

- Rust output and the compiler use edition 2024; the project MSRV is Rust 1.88.
- Kotlin output uses unsigned integer types (`UInt`). CI validates it with Kotlin/JVM 2.1.21 and JDK 17, including `kotlinc -Werror`.
- Generated source has no runtime dependency on the Ehwaz crate.
- Generated parsers report one error at a time; synchronization/recovery is not yet implemented.
