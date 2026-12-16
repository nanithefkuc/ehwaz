# CLI, Library & Generated API Reference

This document covers the `ehwaz` command-line tool (`ehwaz-cli`), the `ehwaz` Rust library crate, and the public API of generated Rust parser modules.

---

## 1. CLI Reference (`ehwaz`)

Install locally with `cargo install --path crates/ehwaz-cli` or run directly via `cargo run -p ehwaz-cli -- <SUBCOMMAND>`.

### `ehwaz generate`

Compile a grammar and emit parser source code.

```sh
ehwaz generate <INPUT> --engine <ll|lalr|ielr|glr|packrat> [OPTIONS]
```

| Option | Default | Description |
|---|---|---|
| `<INPUT>` | *(required)* | Path to the `.ehwaz` grammar file |
| `--engine <ll\|lalr\|ielr\|glr\|packrat>` | *(required)* | Parser strategy to generate |
| `--target <rust>` | `rust` | Target output language |
| `--out <FILE>` | stdout | Write generated parser to a specific file (creates parent dirs; conflicts with `--out-dir`) |
| `--out-dir <DIR>` | stdout | Write generated parser to `<DIR>/<snake_name>.rs` (conflicts with `--out`) |
| `--name <NAME>` | input file stem | Override grammar module name (used in header comment and `--out-dir` filename) |

If neither `--out` nor `--out-dir` is supplied, generated code is written to stdout. Any non-fatal compiler warnings (`W_GRAMMAR_UNREACHABLE`, `W_PEG_SHADOWED_ARM`) are rendered in human format to `stderr` so stdout stays clean valid code.

### `ehwaz check`

Validate a grammar across one or more parser engines without emitting code.

```sh
ehwaz check <INPUT> [--engine ll,lalr|...|all] [--diagnostic-format human|json]
```

| Option | Default | Description |
|---|---|---|
| `<INPUT>` | *(required)* | Path to the `.ehwaz` grammar file |
| `--engine <LIST>` | `ll,lalr` | Comma-separated list of engines (`ll`, `lalr`, `ielr`, `glr`, `packrat`), or `all` to check all five |
| `--diagnostic-format <human\|json>` | `human` | Format for diagnostics (both warnings and errors) written to stderr |

On success, prints deduplicated compiler warnings (if any) to stderr using `--diagnostic-format`, prints a summary to stdout (`ok: <name> (<R> rules, <T> terminals; checked: ...)`), and exits `0`. On error, prints diagnostics to stderr and exits `1`.

JSON diagnostics have the schema:

```json
[
  {
    "code": "E_LL_LEFT_RECURSION",
    "severity": "error",
    "message": "left recursion detected in LL grammar: a -> a",
    "labels": [
      {
        "file": "bad.ehwaz",
        "start": 40,
        "end": 62,
        "line": 3,
        "col": 1,
        "primary": true,
        "message": "left-recursive cycle starts here"
      }
    ],
    "notes": []
  }
]
```

### `ehwaz fmt`

Format an `.ehwaz` grammar file.

```sh
ehwaz fmt <INPUT> [--check | --write] [--width 100]
```

| Option | Default | Description |
|---|---|---|
| `<INPUT>` | *(required)* | Path to the `.ehwaz` grammar file |
| `--check` | off | Exit `1` if the file differs from formatted output (conflicts with `--write`) |
| `--write` | off | Overwrite `<INPUT>` in place if formatting changed (conflicts with `--check`) |
| `--width <N>` | `100` | Maximum target line width (clamped to at least `20`) |

Without `--check` or `--write`, formatted output is printed to stdout.

### `ehwaz parse`

Compile a grammar and run the built-in interpreter directly against a sample input file.

```sh
ehwaz parse <INPUT> <SAMPLE> [--engine ll|lalr|ielr|glr|packrat] [--tree] [--recover]
```

| Option | Default | Description |
|---|---|---|
| `<INPUT>` | *(required)* | Path to the `.ehwaz` grammar file |
| `<SAMPLE>` | *(required)* | Path to the sample input file to parse |
| `--engine <ll\|lalr\|ielr\|glr\|packrat>` | `ll` | Engine to interpret |
| `--tree` | off | Print the resulting CST as a canonical S-expression |
| `--recover` | off | Continue parsing after errors using `RecoveryOptions::default()` |

- On clean parse, prints `ok: <N> tokens, <M> nodes` (or the S-expression with `--tree`) and exits `0`.
- On parse errors, prints `<sample>:<line>:<col>: <error>` lines to stderr and exits `1` (with `--recover --tree`, the recovered S-expression is still printed to stdout before exiting `1`).

### `ehwaz inspect`

Inspect compiler analysis facts, parser tables, lexer DFA, and inferred AST schema.

```sh
ehwaz inspect <INPUT> [--engine ll|lalr|ielr|glr|packrat] [--facts] [--states] [--dfa] [--schema]
```

| Option | Default | Description |
|---|---|---|
| `<INPUT>` | *(required)* | Path to the `.ehwaz` grammar file |
| `--engine <ll\|lalr\|ielr|glr|packrat>` | `ll` | Engine to compile and inspect |
| `--facts` | all if none set | Print per-rule `nullable`, `productive`, `reachable`, `visibility`, and left-recursive cycles |
| `--states` | all if none set | Print engine table summary (LL: `max_k`, `decisions`, `pratt`; LALR/IELR: states, terminals, nonterminals, productions, action/goto lengths; GLR: RNGLR states, reductions, conflict cells, epsilon SPPF nodes; Packrat: rules, pratt; plus any compiler warnings) |
| `--dfa` | all if none set | Print lexer mode DFA statistics and terminal table with channels |
| `--schema` | all if none set | Print inferred `struct`/`enum` types, variants, delegating targets, and field cardinalities |

---

## 2. `ehwaz` Library Crate API

Top-level re-exports in `crates/ehwaz/src/lib.rs`:

```rust
pub const DEFAULT_MAX_K: u8 = 4;

pub fn compile_source(
    name: &str,
    root_path: &str,
    source: &str,
    engine: EngineKind,
    provider: &dyn SourceProvider,
) -> Result<CompiledGrammar, (SourceMap, Diagnostics)>;

pub fn check_source(
    name: &str,
    root_path: &str,
    source: &str,
    engines: &[EngineKind],
    provider: &dyn SourceProvider,
) -> Result<Vec<CompiledGrammar>, (SourceMap, Diagnostics)>;

pub fn format_source(source: &str, width: usize) -> Result<String, Diagnostics>;

pub fn parse_source<'src>(
    compiled: &CompiledGrammar,
    source: &'src str,
) -> Result<Tree<'src>, ParseError>;

pub fn parse_source_recovering<'src>(
    compiled: &CompiledGrammar,
    source: &'src str,
    options: RecoveryOptions,
) -> ParseReport<'src>;

pub fn emit_rust(compiled: &CompiledGrammar) -> Result<String, Diagnostics>;
```

### Source Providers

Implement `SourceProvider` to supply imported files (`use "other.ehwaz"`) from any backing store:

- `FsSourceProvider` — resolves paths relative to the importer on the filesystem.
- `MemorySourceProvider` — in-memory `BTreeMap<String, String>` useful for tests and embedded tooling.

### Engine & Plan Types

- `EngineKind`: `Ll`, `Lalr`, `Ielr`, `Glr`, `Packrat`
- `LrKind`: `Lalr`, `Ielr` (carried inside `LrPlan::kind`)
- `CompiledGrammar::warnings`: `Diagnostics` containing non-fatal compiler warnings (such as `W_GRAMMAR_UNREACHABLE` and `W_PEG_SHADOWED_ARM`)

### Diagnostics Rendering

`Diagnostics` provides both terminal-friendly and machine-readable rendering against the returned `SourceMap`:

- `diags.render_human(&files, ansi: bool) -> String`
- `diags.render_json(&files) -> String`
- `diags.has_errors()`, `diags.errors()`, `diags.warnings()`

---

## 3. Generated Rust Parser API

`emit_rust(&compiled)` directly emits a standalone Rust Edition 2024 module with **zero external crate dependencies**, compiling cleanly under `rustc --edition 2024 -D warnings` both as a `--crate-type lib` and when included in a binary.

### Entry Points

```rust
pub fn parse<'src>(source: &'src str) -> Result<Parsed<'src>, ParseError>
pub fn parse_recovering<'src>(source: &'src str, options: RecoveryOptions) -> ParseReport<'src>
```

- `Parsed<'src>` owns the `Tree<'src>` and borrows slices from `source`:
  - `parsed.root() -> <StartType><'_, 'src>` (or `Node<'_, 'src>` if the start rule has no schema type)
  - `parsed.tree() -> &Tree<'src>`
  - `parsed.into_tree() -> Tree<'src>`
- `ParseReport<'src>` contains `pub tree: Tree<'src>` and `pub errors: Vec<ParseError>`:
  - `report.root() -> <StartType><'_, 'src>`
  - `report.tree() -> &Tree<'src>`
  - `report.errors() -> &[ParseError]`
  - `report.has_errors() -> bool`
- `RecoveryOptions { pub max_errors: usize }` (`Default`: `max_errors: 64`).

### Lexer API

```rust
pub struct Lexer<'src> { /* ... */ }

impl<'src> Lexer<'src> {
    pub fn new(source: &'src str) -> Self;
    /// Yields `Some(Ok((token, is_trivia)))`, `Some(Err(ParseError))`, or `None` at EOF.
    /// `skip` tokens are consumed transparently.
    pub fn next_token(&mut self) -> Option<Result<(Token, bool), ParseError>>;
    pub fn tokenize(source: &'src str) -> Result<(Vec<Token>, Vec<bool>), ParseError>;
    pub fn tokenize_recovering(
        source: &'src str,
        max_errors: usize,
    ) -> (Vec<Token>, Vec<bool>, Vec<ParseError>);
}
```

### CST Types

Every generated module defines the following core CST types:

- **`TokenKind`** (`#[repr(u16)]`): One variant per grammar terminal (in `PascalCase`, collision-free) plus `Eof` (with raw discriminant `EOF_KIND`). Methods: `as_u16()`, `from_u16(u16)`, `from_u16_lossy(u16)`, `as_str()` (raw terminal name), `display()` (human display label, `"<EOF>"` for EOF).
- **`NodeKind`** (`#[repr(u32)]`): `Error = 0` followed by every rule, inline variant, and terminal node kind. Methods: `as_u32()`, `from_u32(u32)`, `as_str()` (raw grammar name, preserved even when Rust identifiers are escaped).
- **`FieldId`** (`#[repr(u32)]`): `None = u32::MAX` followed by every interned field label. Methods: `is_none()`, `as_u32()`, `from_u32(u32)`, `as_str()` (raw grammar field name, `""` for `None`).
- **`Span { pub start: u32, pub end: u32 }`**: Byte offsets into `source`. Methods: `len()`, `is_empty()`, `as_str(source)`.
- **`Token { pub kind: TokenKind, pub start: u32, pub end: u32 }`**: Methods: `span()`, `text(source)`.
- **`ElementId(pub u32)`**: Bit 31 distinguishes nodes (`is_node()`) from token indices (`is_token()`).
- **`Edge { pub child: ElementId, pub field: FieldId }`** and **`NodeData { pub kind: NodeKind, pub first_edge: u32, pub edge_count: u32 }`**.
- **`Tree<'src>`**: Flat arena holding `source`, `tokens`, `trivia_mask`, `nodes`, `edges`, `root`. Methods: `source()`, `root_node()`, `get_node(u32)`, `token_text(u32)`, `is_trivia(usize)`, `node(u32)`, `node_edges(u32)`, `node_span(u32)`, `node_text(u32)`, `format_sexpr()`.
- **`Node<'tree, 'src>`**: Cheap `Copy` handle into `Tree<'src>`. Methods: `tree()`, `index()`, `kind()`, `span()`, `text()`, `edges()`, `children()`, `child_node(FieldId)`, `child_nodes(FieldId)`, `child_token(FieldId)`, `child_tokens(FieldId)`, `format_sexpr()`.

### Zero-Copy Borrowed Typed AST

All AST types are `Copy` newtype wrappers around `Node<'tree, 'src>`—accessing fields performs zero heap allocations:

- **Common methods on every Struct, Enum, and Inline-Variant wrapper**:
  - `span(&self) -> Span`
  - `text(&self) -> &'src str`
  - `node(&self) -> Node<'tree, 'src>`
- **Enum rules**:
  - Wrapper `<Rule><'tree, 'src>` exposes `kind(&self) -> <Rule>Kind<'tree, 'src>`.
  - Enum `<Rule>Kind<'tree, 'src>` contains one variant per arm (wrapping `<Rule><Variant><'tree, 'src>` for inline variants or `<TargetRule><'tree, 'src>` for delegating variants) plus `ErrorVariant(Node<'tree, 'src>)` for error-recovered nodes.
- **Field getters by `FieldType` and `Cardinality`**:

| Field Type | `One` | `Optional` | `Many` / `OneOrMore` |
|---|---|---|---|
| `FieldType::Token` | `-> &'src str` (defaults to `""` on error-recovered trees) | `-> Option<&'src str>` | `-> <Owner><Field>Iter<'tree, 'src>` (`Iterator<Item = &'src str>`) |
| `FieldType::Node(T)` | `-> T<'tree, 'src>` (defaults to `self.0` on error-recovered trees) | `-> Option<T<'tree, 'src>>` | `-> <Owner><Field>Iter<'tree, 'src>` (`Iterator<Item = T<'tree, 'src>>`) |

- **Identifier hygiene**: Rust keywords (e.g., `type`, `match`, `fn`, `in`, `self`, `Self`) and collisions with reserved wrapper methods (`span`, `text`, `node`) or runtime types (`Tree`, `Node`, `Token`, etc.) are automatically suffixed (e.g., `type_()`, `Self_`, `node_2()`). Meanwhile `NodeKind::as_str()`, `FieldId::as_str()`, and `Tree::format_sexpr()` always preserve the **unmodified raw grammar names**.

### Error Reporting (`ParseError`)

```rust
pub struct ParseError {
    pub code: &'static str,       // e.g. "E_LEX_UNEXPECTED", "E_PARSE_UNEXPECTED", "E_PARSE_NONASSOC", "E_PARSE_TRAILING", "E_PARSE_AMBIGUOUS"
    pub message: String,
    pub start: u32,               // byte offset
    pub end: u32,                 // byte offset
    pub found: Option<String>,
    pub expected: Vec<String>,
    pub rules: Vec<String>,       // active rule stack (LL/Packrat), state rule context (LR/GLR), or ambiguous rule
}

impl ParseError {
    /// UTF-8 safe 1-based `(line, col)` where `col` counts Unicode scalar values.
    pub fn line_col(&self, source: &str) -> (u32, u32);
}
```
