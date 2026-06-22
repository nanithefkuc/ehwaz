# Backends

Ehwaz generates lexer/parser code for two target languages: **Rust** and **Kotlin**. Both backends produce a single self-contained source file with five sections and a companion `manifest.json`.

## Generated File Structure

Each backend produces a single file with five regions, delimited by marker comments:

| Region | Marker | Contents |
|--------|--------|----------|
| Tokens | `<ehwaz:region tokens>` | `TokenKind` enum/class, `Token` struct |
| Lexer | `<ehwaz:region lexer>` | DFA-based lexer |
| CST | `<ehwaz:region cst>` | Concrete Syntax Tree arena |
| AST | `<ehwaz:region ast>` | Abstract Syntax Tree types and CST→AST conversion |
| Parser | `<ehwaz:region parser>` | Recursive-descent parser functions |

Each region's content hash is recorded in `manifest.json` for incremental generation.

## Rust Backend

### Output

A single file, typically `parser.rs`. Output defaults to `--out-dir` (default `.`).

### Token Module

```rust
/// Token kind for every terminal defined in the grammar.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TokenKind {
    // ... one variant per terminal ...
    Number,
    Plus,
    Minus,
    // ...
}

impl fmt::Display for TokenKind {
    // "NUMBER" for TokenKind::Number, etc.
}

pub struct Token {
    pub kind: TokenKind,
    pub text: String,
}
```

Skipped terminals (from `%skip`) are excluded from the `TokenKind` enum.

### Lexer Module

The generated lexer uses a DFA compiled from terminal regexes:

- **Byte class table:** Maps 256 bytes to equivalence classes
- **Transition table:** Flat `state × class_count → next_state` table
- **Accept state table:** Maps states to terminal indices
- **Longest-match strategy:** Advances to the last accept state, falls back to the last known match
- **Priority tie-breaking:** When multiple terminals match at the same position, the one with the highest priority wins (literal terminals default to priority 1, regex to priority 0)

```rust
impl Lexer {
    pub fn lex(source: &str) -> Vec<Token> { ... }
}
```

### CST Module

The generated CST is an arena-allocated tree:

```rust
pub struct Cst {
    nodes: Vec<CstNode>,
}

pub struct CstNode {
    pub kind: String,
    pub parent: Option<NodeId>,
    pub first_child: Option<NodeId>,
    pub last_child: Option<NodeId>,
    pub prev_sibling: Option<NodeId>,
    pub next_sibling: Option<NodeId>,
    pub token: Option<Token>,
}

impl Cst {
    pub fn root(&self) -> NodeId { ... }
    pub fn node(&self, id: NodeId) -> &CstNode { ... }
    pub fn children(&self, id: NodeId) -> impl Iterator<Item = NodeId> { ... }
}
```

### AST Module

AST types are generated from rule definitions. Each rule with CST output produces an AST node struct implementing `AstNode`:

```rust
pub trait AstNode: fmt::Debug {
    fn kind(&self) -> AstKind;
    fn accept<V: AstVisitor>(&self, visitor: &mut V);
}

pub enum AstKind {
    Expr(ExprNode),
    Term(TermNode),
    Factor(FactorNode),
    // ... one variant per rule ...
}

pub struct ExprNode {
    // Fields derived from labeled sub-expressions
}
```

### Parser Module

The parser is a recursive-descent parser:

```rust
pub struct Parser {
    lexer: Lexer,
    tokens: Vec<Token>,
    pos: usize,
    cst: Cst,
    errors: Vec<ParseError>,
}

impl Parser {
    pub fn parse(source: &str) -> Result<(Cst, Option<AstNode>), Vec<ParseError>> { ... }
    fn parse_expr(&mut self) -> NodeId { ... }
    // ... one parse function per rule ...
}
```

Each parse function follows the same pattern:
1. Begin a CST node
2. Execute parser operations (expect, call, choice, optional, repeat)
3. Finish the CST node
4. Return the `NodeId`

## Kotlin Backend

### Output

A single file, typically `Parser.kt`. Output defaults to `--out-dir` (default `.`). The `--package` flag controls the package declaration (default `com.ehwaz.generated`).

### Token Module

```kotlin
sealed class TokenKind {
    object Number : TokenKind()
    object Plus : TokenKind()
    // ...
    
    override fun toString(): String = this::class.simpleName!!.uppercase()
}

data class Token(val kind: TokenKind, val text: String)
```

### Lexer Module

The Kotlin lexer uses the same DFA-based approach as Rust:
- Byte class table as `IntArray`
- Transition table as `IntArray`
- Longest-match with priority tie-breaking

```kotlin
class Lexer(private val source: String) {
    fun lex(): List<Token> { ... }
}
```

### CST Module

```kotlin
class Cst {
    data class Node(
        val kind: String,
        var parent: Int?,       // -1 = none
        var firstChild: Int?,
        var lastChild: Int?,
        var prevSibling: Int?,
        var nextSibling: Int?,
        val token: Token?
    )
    
    private val nodes = mutableListOf<Node>()
    
    fun root(): Int = 0
    fun node(id: Int): Node = nodes[id]
    fun children(id: Int): List<Int> { ... }
}
```

### AST Module

```kotlin
sealed class AstNode {
    data class ExprNode(...) : AstNode()
    data class TermNode(...) : AstNode()
    // ...
}

fun cstToAst(cst: Cst): AstNode { ... }
```

### Parser Module

```kotlin
class Parser(private val tokens: List<Token>) {
    private var pos = 0
    private val cst = Cst()
    private val errors = mutableListOf<ParseError>()
    
    fun parse(): Pair<Cst, AstNode?> { ... }
    private fun parseExpr(): Int { ... }
    // ...
}
```

## Generation Manifest

Both backends produce a `manifest.json`:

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
          "owner": "tokens",
          "start_marker": "// <ehwaz:region tokens:start>",
          "end_marker": "// <ehwaz:region tokens:end>",
          "content_hash": "sha256:..."
        },
        ...
      ]
    }
  ]
}
```

The manifest enables:
- **Deterministic builds:** Identical IR produces identical hashes
- **Incremental generation:** Compare hashes to skip unchanged regions
- **Auditability:** Each region's content is independently verifiable

## Lexer DFA Details

Both backends generate a DFA-based lexer with these components:

### Byte Equivalence Classes

Bytes that have identical transition behavior across all states are grouped into classes. This reduces the transition table size from `states × 256` to `states × class_count`.

### Transition Table

A flat `Vec<u32>` (Rust) / `IntArray` (Kotlin) where `table[state * class_count + class]` gives the next state. State 0 is the dead state.

### Longest Match

The lexer scans each token by:
1. Starting in the start state
2. For each input byte, transitioning through the DFA
3. Tracking the last accept state encountered
4. When a transition fails (dead state), returning the token at the last accept state
5. If no accept state was encountered, the lexer advances one byte and tries again (error recovery)

### Priority Tie-Breaking

When multiple terminals match the same span, the one with the highest `priority` wins. By default, literal terminals have priority 1 and regex terminals have priority 0, meaning string literals take precedence over regex patterns when both match.

## Parser Operation Details

The generated recursive-descent parser executes `ParserOp` operations from the lowered IR:

### `expect(terminal)`

Consumes the next token, asserting it matches the given terminal kind. On mismatch, records a parse error with the expected terminal.

### `call(rule)`

Invokes another parse function. The call graph is exactly the rule dependency graph.

### `choice(arms)`

Looks ahead `k` tokens and dispatches to the matching arm. The lookahead is performed by peeking at the token stream without consuming tokens. If no arm matches, the parser backtracks or records an error.

### `optional(body)`

Attempts to parse `body`. If the lookahead doesn't match, returns without consuming tokens.

### `repeat(min, max, body)`

Parses `body` repeatedly. Stops when the lookahead no longer matches or `max` is reached. Errors if fewer than `min` repetitions were parsed.

### `start_node(kind)` / `finish_node()`

Begins and ends a CST node of the given kind. All tokens and child nodes between start and finish become children of this node.

### `emit_token()`

Emits the current token as a leaf node in the CST.

### `match_token(text)` / `emit_token()`

Match: consumes a literal text token (from string literals in the grammar) but does not emit it to the CST. Emit: adds the matched token to the CST.

### `start_field(name)` / `finish_field()`

Begins and ends a named field within the current CST node. Fields are used by the AST converter to populate AST node fields.

### `emit_op(group)`

Emits an operator binding from the current token using the operator group mappings defined in `%op`.