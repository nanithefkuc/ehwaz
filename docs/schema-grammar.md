# Schema Grammar Reference

The `.ehwaz` grammar language describes grammars in an EBNF-like syntax with directives, annotations, and expression forms. This document is the authoritative specification of the language as implemented.

## File Structure

A `.ehwaz` file is a sequence of **directives**, **annotations**, **terminal definitions**, and **rule definitions**, separated by optional semicolons or newlines. The lexer performs automatic semicolon insertion (ASI), so explicit `;` is rarely needed.

Statements must begin with `%` (directives), `@` (annotations), lowercase identifiers (rule definitions), or UPPERCASE identifiers (terminal definitions).

## Directives

Directives are top-level declarations beginning with `%`.

### `%grammar <Name>`

**Required.** Declares the grammar name. The name is a PascalCase identifier used as the namespace for all generated symbols (rules, terminals, AST nodes).

```ehwaz
%grammar Arith
```

### `%start <rule>`

Declares the parser entry point. If omitted, the generated parser will have no top-level `parse()` function unless `--entry` is provided on the CLI.

```ehwaz
%start expr
```

### `%skip <TERMINAL>`

Marks a terminal as skipped whitespace. The terminal is consumed by the lexer but never passed to the parser. Multiple `%skip` directives are allowed.

```ehwaz
%skip WHITESPACE
%skip COMMENT_SL
```

### `%version <N>`

Declares the grammar version as an integer. Used for version tracking with `@since` and `@deprecated` annotations.

```ehwaz
%version 1
```

### `%type <FAMILY>(<k>)`

Declares the parser family and (for LL) the lookahead depth.

**`LL(<k>)`** — recursive-descent LL(k). `k` is the fixed lookahead token count. If `%type` is omitted, Ehwaz starts at LL(1) and automatically tries up to LL(4) to resolve decisions.

```ehwaz
%type LL(1)
%type LL(2)
```

**`LALR`** — LALR(1) table-driven. The grammar is flattened to BNF, LR(1) item sets are constructed and merged to LALR(1), and action/goto tables are emitted. Left recursion is the natural form under LALR and produces no error. `k` is inherently 1; `%type LALR(2)` is rejected.

```ehwaz
%type LALR
```

Operator precedence for LALR is resolved via `%op` groups (yacc-style: a production's precedence is its rightmost terminal's binding power; shift/reduce conflicts on equal precedence resolve by associativity). `@pratt` is rejected under `%type LALR` since LALR handles precedence natively.

### `%op { ... }`

Declares operator mappings used by Pratt parsing and LALR conflict resolution. Each entry maps token spellings to generated operator names and can carry binding power and associativity.

```ehwaz
%op {
  infix(1, left)  { "+": Add, "-": Sub }
  infix(2, left)  { "*": Mul, "/": Div }
  infix(3, right) { "^": Pow }
  prefix(4)       { "-": Neg, "!": Not }
}
```

The group header `<fixity>(<binding_power>, <associativity>)` is optional. When omitted, `binding_power` defaults to `0` and `associativity` defaults to `"left"`. `associativity` is one of `"left"`, `"right"`, or `"none"`.

Per-operator overrides allow mixed precedences within one group:

```ehwaz
%op {
  infix(1, left) {
    "+": Add,
    "^": Pow(3, right),  // overrides the group default
  }
}
```

Bare groups without `(bp, assoc)` are accepted with defaults. Prefer explicit binding power and associativity in new grammars so precedence is visible and deterministic.

## Annotations

Annotations are top-level declarations beginning with `@`. They are applied to the grammar, rules, or terminals.

### `@import std.<TERMINAL>`

Imports a terminal definition from the built-in standard library. The terminal is available for use in rules and other terminals without an explicit definition.

```ehwaz
@import std.NUMBER
@import std.WHITESPACE
@import std.IDENT
```

**Available std terminals:** `NUMBER`, `INTEGER`, `HEX`, `OCT`, `BIN`, `IDENT`, `STRING_DQ`, `STRING_SQ`, `WHITESPACE`, `NEWLINE`, `WS_INLINE`, `COMMENT_SL`, `COMMENT_ML`

### `@import "<file>"`

Includes another `.ehwaz` grammar file. The included file is parsed as a separate grammar and its terminals and rules are merged into the importing grammar.

```ehwaz
@import "tokens.ehwaz"
```

### `@inline <rule>`

Suppresses CST node wrapping for the target rule. The rule's children are inlined into the parent CST node. This is useful for wrapper rules that exist only to add structure to the grammar.

```ehwaz
@inline type_specifier
```

### `@expect <rule> "message"`

Supplies a custom failure message for the target rule in the LL lowering path. LALR runtime errors are derived from the current parse-table state and list the valid next terminals.

```ehwaz
@expect statement "expected a statement (declaration, if, while, return, or expression)"
```

### `@node <rule> <PascalName>`

Declares a custom AST node type name for the given rule. By default, AST nodes are named `<RuleName>Node`; this overrides that.

```ehwaz
@node binary_expr BinaryExpression
```

### `@field <rule> { ... }`

Overrides AST field declarations for the target rule. Fields can be renamed, typed, or have their source expression specified.

```ehwaz
@field binary_expr { left: expr, op: String, right: expr }
```

### `@trivia <TERMINAL>`

Marks a terminal as trivia. Trivia terminals are included in the CST but excluded from the AST by default. Use `--keep-trivia` on the CLI to include them in the AST as well.

```ehwaz
@trivia COMMENT_SL
@trivia COMMENT_ML
```

### `@list <rule> { separator, allowTrailing }`

Declares a list pattern for a rule that produces a repeated structure with a separator.

```ehwaz
@list params { separator: ",", allowTrailing: false }
```

### `@pratt <rule>`

Marks a rule for Pratt (precedence-climbing) lowering. Instead of generating recursive-descent code for the rule, the lowerer emits a `pratt` op that the backend expands into a precedence-climbing loop driven by the `%op` operator table. Left-recursion errors are suppressed for `@pratt` rules (Pratt parsing handles left-associative recursion natively).

```ehwaz
@pratt expr
expr = primary (("+" | "-" | "*" | "/") primary)*
```

The rule's expression should have the shape `atom (op atom)*`. The atom is the first item of the sequence (a rule reference).

### `@since(<N>)` / `@deprecated(<N>)`

Version tracking annotations on terminal definitions. `@since(N)` marks the version where the terminal was introduced; `@deprecated(N)` marks the version where it was deprecated.

```ehwaz
@since(2)
STRING_UTF8 = /.../

@deprecated(3)
OLD_TERMINAL = /.../
```

## Rule Definitions

A rule definition associates a name with an expression:

```
<rule-name> = <expression>
```

Rule names are lowercase identifiers (e.g., `expr`, `statement`, `binary_op`).

```ehwaz
expr = term (("+" | "-") term)*
```

## Terminal Definitions

A terminal definition associates an UPPERCASE name with a regex pattern or literal:

```
<TERMINAL-NAME> = /<regex>/
<TERMINAL-NAME> = /<regex>/<flags>
```

The regex is compiled into a DFA during generation. Supported flags are `i` (case-insensitive) and `s` (dot-all). A tokenization error is returned when no terminal matches the next input byte.

```ehwaz
STRING = /"(?:[^"\\]|\\.)*"/
NUMBER = /-?(?:0|[1-9][0-9]*)(?:\.[0-9]+)?(?:[eE][+-]?[0-9]+)?/
IDENT  = /[a-zA-Z_][a-zA-Z0-9_]*/
```

**Regex limitations:** Unicode word boundaries (`\b`, `\B`) are not supported. The regex engine is `regex-automata` with dense DFA compilation.

## Expressions

### Sequence: `a b c`

Matches `a`, `b`, and `c` in order.

```ehwaz
pair = STRING ":" value
```

### Alternative: `a | b | c`

Matches exactly one alternative. LL parsers select an arm from analyzed lookahead sets without backtracking; LALR parsers select through the generated ACTION table.

```ehwaz
ty = "int" | "float" | "void"
```

### Optional: `a?`

Matches `a` zero or one time.

```ehwaz
decl = name:IDENT ("=" init:NUMBER)?
```

### Zero or more: `a*`

Matches `a` zero or more times.

```ehwaz
stmts = stmt*
```

### One or more: `a+`

Matches `a` one or more times.

```ehwaz
items = item ("," item)*
```

### Grouping: `(a)`

Parentheses for grouping sub-expressions.

```ehwaz
expr = term (("+" | "-") term)*
```

### String Literal: `"text"`

Defines an anonymous string literal terminal. The literal characters are matched exactly.

```ehwaz
"true" | "false" | "null"
```

### Named Terminal: `UPPERCASE`

References a named terminal defined elsewhere (std import or local definition).

```ehwaz
factor = NUMBER | IDENT | STRING
```

### Labeled Expression: `name:expr`

Binds a name to a sub-expression. Labels become AST fields and are used in CST node construction.

```ehwaz
func_decl = type:ty name:IDENT "(" params:params? ")" body:block
```

### Operator Annotation: `expr@op` / `expr@op(group)`

Marks an expression as an operator. The operator token within the marked expression is bound to an operator group declared with `%op`.

```ehwaz
add_expr = left:mul_expr (op:("+" | "-")@op right:mul_expr)*
```

With a named group:

```ehwaz
prefix_expr = op:("-" | "!")@op(prefix) operand:primary_expr
```

## Comments

Line comments start with `//` and extend to the end of the line. Block comments are enclosed in `/* ... */`. Both are skipped by the lexer.

```ehwaz
// This is a line comment
/* This is a block comment */
```

## ASI (Automatic Semicolon Insertion)

The lexer inserts virtual semicolons at statement boundaries. ASI is suppressed inside `{ ... }` blocks (brace depth > 0). Explicit `;` can be used to disambiguate when needed.

```ehwaz
%grammar Arith
%start expr
%skip WHITESPACE  // ASI inserts semicolons between these directives
```