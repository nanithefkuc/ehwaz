---
title: Ehwaz Grammar Schema — Language Specification
version: 0.1
revision: r1
date: 2026-06-17
---

# Ehwaz Grammar Schema - Language Specification

## 1. Overview

The Ehwaz grammar schema is a domain-specific language for defining context-free
grammars. It uses an EBNF-based syntax with two sigils for metadata:

| Sigil | Role | Purpose |
|-------|------|---------|
| `%`   | Directive | Compiler properties — name, start rule, skip rules, grammar type |
| `@`   | Annotation | AST modifications — tree/behavior modifiers, imports |

Rules and terminals are bare definitions with no prefix.

The schema is designed for LL-based parser generation. The generated parsers are
recursive descent, targeting Rust and Kotlin as the initial implementation
languages.

---

## 2. Lexical Structure

### 2.1 Comments

Comments follow C++-style line comments:

```
// This is a comment
```

Comments are skipped during lexical analysis and are ignored for indentation
measurement used by ASI.

### 2.2 Statement Termination — Optional Semicolons

Semicolons are **optional**. Newlines act as statement terminators by default.
The lexer performs **explicit semicolon insertion**: whenever the ASI rules
decide that a newline terminates a statement, a virtual `;` token is inserted
into the token stream. This gives the parser a single source of truth for
statement boundaries.

**ASI (Automatic Semicolon Insertion) Rules:**

1. A newline terminates the current statement **unless** the next non-comment,
   non-whitespace token is indented relative to the statement's start column.
2. A newline also terminates if the next non-comment, non-whitespace token begins:
   - A new rule (`identifier = ...`)
   - A directive (`%identifier`)
   - An annotation (`@identifier`)
3. `;` always terminates — it overrides all other rules.
4. Blank lines (whitespace-only or comment-only) do not trigger ASI.
5. A dedent (decrease in indentation) does **not** terminate a statement.
6. If ASI produces an ambiguous statement boundary, the lexer MUST emit an error.

All source files are expected to be format-normalized so that mixed newline and
explicit `;` terminations eventually conform to a consistent `;`-terminated style.

**Examples:**

```
// Single line — newline terminates (virtual ; inserted)
expr = term (("+" | "-") term)*

// Multi-line — continuation via indentation
expr = term
     | (("+" | "-") term)*

// Explicit semicolons for compact notation
expr = term (("+" | "-") term)*; term = factor (("*" | "/") factor)*

// Also valid — semicolons for clarity
object = "{" (pair ("," pair)*)? "}";
pair = STRING ":" value;
```

### 2.3 Identifiers

Identifiers follow C-style rules:

```
[a-zA-Z_][a-zA-Z0-9_]*
```

**Case convention:**
- **lowercase** identifiers are **rules** (non-terminals)
- **UPPERCASE** identifiers are **terminals**

This distinction affects parse tree generation and lexer construction.

### 2.4 String Literals

String literals are enclosed in double quotes and use Rust-style escape
sequences:

```
"if"
"then"
"{"
"=="
"line\n"
"quote: \""
```

String literals in rule bodies are **auto-promoted** to anonymous terminals.
No explicit terminal definition is required.

```
if_stmt = "if" expr "then" block    // "if" and "then" are auto-terminals
```

### 2.5 Regular Expressions

Regex literals are delimited by `/`. The body between the delimiters is a Rust
regex pattern; a literal `/` inside the body must be escaped as `\/`:

```
/[0-9]+/
/[a-zA-Z_][a-zA-Z0-9_]*/
/"(?:[^"\\]|\\.)*"/
/\/\/.*/        // matches "//" followed by anything
```

Regex syntax follows the Rust `regex` crate. This guarantees:
- **Linear time matching** (no backtracking, no exponential blowup)
- No lookaheads or lookbehinds
- No backreferences

Flags can be appended after the closing `/`:

```
/select/i        // Case-insensitive
/.+/s            // Dot matches newline
```

Supported flags are `i`, `s`, `m`, `x`, and `u`. Flags are compiled into the
terminal's DFA at build time.

The following features are **not supported** in terminal regexes and will be
rejected by the compiler:

- Unicode word boundaries (`\b`, `\B`)
- Lookahead/lookbehind assertions
- Backreferences

Generated parsers do not rely on the target language's regex engine. Instead,
each regex terminal is compiled into a portable DFA that is interpreted by the
generated lexer, ensuring identical matching behaviour across all backends.

### 2.6 Operators

| Operator | Meaning |
|----------|---------|
| `\|`     | Alternation (ordered — first matching arm wins) |
| `*`      | Zero or more |
| `+`      | One or more |
| `?`      | Zero or one (optional) |
| `()`     | Grouping |
| `=`      | Rule definition (separator between name and body) |

---

## 3. Directives

Directives use the `%` prefix and appear at the top of the file (by convention,
though ordering is not enforced).

### 3.1 `%grammar` — Grammar Name

```
%grammar Json
```

Optional. Names the grammar, which becomes the module name / class name in
generated code. The `%grammar` directive takes precedence over the filename.

If omitted, the grammar name is derived from the filename stem by converting
`snake_case` or `camelCase` to `PascalCase` (e.g., `json.ehwaz` → `Json`,
`my_grammar.ehwaz` → `MyGrammar`).

Valid grammar names follow the same rules as identifiers and SHOULD use
`PascalCase`.

### 3.2 `%start` — Start Rule

```
%start expr
```

Optional. Specifies which local rule is the entry point. If omitted, the
grammar is treated as a library grammar with no start rule. This is useful for
grammar modules such as `std` that define reusable symbols but are not themselves
executable parsers.

When a start rule is needed (for example, to generate a standalone parser), the
user MUST specify it explicitly with `%start <identifier>`.

### 3.3 `%skip` — Ignored Terminals

```
%skip WHITESPACE
%skip /\/\/.*/
```

Tells the parser to skip (ignore) the specified terminal during parsing. Can be
a named terminal reference or an inline regex. Multiple `%skip` directives are
allowed.

### 3.4 `%type` — Grammar Type

```
%type LL
```

Optional. Declares the parser generation strategy. When omitted, Ehwaz defaults
to LL(1) with automatic k-bumping — if LL(1) table construction produces
conflicts, Ehwaz tries LL(2), LL(3), etc. up to a configurable maximum.

The maximum lookahead `max_k` defaults to 4 and can be adjusted by the compiler
frontend. If `requested_k` is provided (future syntax `%type LL(k=N)`), the
compiler uses exactly that lookahead and reports an error if conflicts remain.

This directive is reserved for future use (e.g., `%type LR`) and is otherwise
a no-op in the MVP.

### 3.5 `%version` — Schema Version

```
%version 1
```

**Future feature — not in MVP.** Enables diff-based parser regeneration. When
the schema version is bumped, Ehwaz can generate a patch to the existing parser
rather than fully regenerating it.

---

## 4. Annotations

Annotations use the `@` prefix. They modify AST node properties, tree
structure, or parsing behavior. `@import` is the primary annotation for pulling
in external definitions; AST annotations like `@node`, `@skip`, `@op` are
planned for future use.

For the MVP, only `@import` has defined semantics. Other annotations MAY be
parsed but MUST be validated and rejected (or ignored with a warning) during
canonicalization.

### 4.1 `@import` — Import Definitions

```
@import std.NUMBER
@import std.IDENT
@import std.WHITESPACE
```

Imports a named terminal or rule from another grammar module. The `std`
namespace is a built-in standard library (see §6).

### 4.2 `@import` — Include File

```
@import "common/terminals.ehwaz"
```

When the argument is a string literal, `@import` includes the contents of
another `.ehwaz` file inline. Useful for splitting large grammars across files.

### 4.3 AST Annotations (Future)

```
// Not in MVP — shown for design context

expr = term (('+' @op) term @BinaryExpr)*
@node BinaryExpr { left: Expr, op: Token, right: Expr }
```

AST annotations control the shape of the generated parse tree. Planned
annotations include `@node`, `@skip`, and `@op`. See §8 for details.

---

## 5. Rules

### 5.1 Rule Definition

```
rule_name = expression
```

A rule is defined by a lowercase identifier, followed by `=`, followed by an
EBNF expression. The expression can span multiple lines (see ASI rules in §2.2).

### 5.2 EBNF Expressions

Expressions are built from:

- **Terminal references** — `NUMBER`, `STRING`, `IDENT`
- **String literals** — `"if"`, `"{"`, `"+"`
- **Rule references** — `expr`, `term`, `factor`
- **Alternation** — `a | b | c`
- **Sequence** — `a b c`
- **Repetition** — `a*`, `a+`
- **Optional** — `a?`
- **Grouping** — `(a | b) c`

### 5.3 Operator Precedence in Grammars

Precedence is expressed by **rule nesting** (not annotations):

```
expr   = term (("+" | "-") term)*
term   = factor (("*" | "/") factor)*
factor = NUMBER | "(" expr ")"
```

Higher precedence operators appear in rules deeper in the nesting. This is the
natural way to express precedence for LL parsers and is self-documenting.

### 5.4 Left Recursion — Forbidden

LL parsers cannot handle left recursion. The following is **invalid**:

```
expr = expr "+" term    // ERROR: left-recursive
     | term
```

Ehwaz detects left recursion during analysis and reports an error with a
suggested fix (right-recursive form or rule nesting for operator precedence).

---

## 6. Standard Library (`std`)

The `std` namespace provides commonly-used terminal definitions:

```
// std — Built-in terminal library

NUMBER      = /-?(?:0|[1-9][0-9]*)(?:\.[0-9]+)?(?:[eE][+-]?[0-9]+)?/
INTEGER     = /-?(?:0|[1-9][0-9]*)/
HEX         = /0x[0-9a-fA-F]+/
OCT         = /0o[0-7]+/
BIN         = /0b[01]+/

IDENT       = /[a-zA-Z_][a-zA-Z0-9_]*/

STRING_DQ   = /"(?:[^"\\]|\\.)*"/
STRING_SQ   = /'(?:[^'\\]|\\.)*'/

WHITESPACE  = /[ \t\n\r]+/
NEWLINE     = /\n/
WS_INLINE   = /[ \t]+/

COMMENT_SL  = /\/\/.*/
COMMENT_SH  = /#.*/
COMMENT_ML  = /\/\*[\s\S]*?\*\//
```

Users import what they need:

```
@import std.NUMBER
@import std.IDENT
@import std.WHITESPACE
@import std.COMMENT_SL
```

---

## 7. Complete Examples

### 7.1 JSON

```
%grammar Json
%start value
%skip WHITESPACE

@import std.NUMBER
@import std.WHITESPACE

value = object
      | array
      | STRING
      | NUMBER
      | "true"
      | "false"
      | "null"

object = "{" (pair ("," pair)*)? "}"
pair   = STRING ":" value
array  = "[" (value ("," value)*)? "]"

STRING = /"(?:[^"\\]|\\.)*"/
```

### 7.2 Arithmetic Expressions

```
%grammar Arith
%start expr
%skip WHITESPACE

@import std.NUMBER
@import std.WHITESPACE

expr   = term (("+" | "-") term)*
term   = factor (("*" | "/") factor)*
factor = NUMBER
       | "(" expr ")"
```

### 7.3 A C-like Language

```
%grammar CLite
%start decl
%skip WHITESPACE
%skip COMMENT_SL

@import std.NUMBER
@import std.IDENT
@import std.WHITESPACE
@import std.COMMENT_SL

decl = func_decl
     | var_decl

func_decl = type IDENT "(" params? ")" block
var_decl  = type IDENT ("=" expr)? ";"

type = "int" | "float" | "void" | IDENT

params = param ("," param)*
param  = type IDENT

block = "{" stmt* "}"

stmt = var_decl
     | if_stmt
     | while_stmt
     | return_stmt
     | expr ";"

if_stmt     = "if" "(" expr ")" stmt ("else" stmt)?
while_stmt  = "while" "(" expr ")" stmt
return_stmt = "return" expr? ";"

expr = assign
assign = IDENT "=" assign | logic_or
logic_or  = logic_and ("||" logic_and)*
logic_and = equality ("&&" equality)*
equality  = comp (("==" | "!=") comp)*
comp      = add (("<" | ">" | "<=" | ">=") add)*
add       = mul (("+" | "-") mul)*
mul       = unary (("*" | "/" | "%") unary)*
unary     = ("!" | "-") unary | call
call      = IDENT "(" (expr ("," expr)*)? ")" | primary
primary   = NUMBER | IDENT | STRING_DQ | "(" expr ")"
```

---

## 8. Future Features (Not in MVP)

- **AST annotations** — `@node`, `@field`, `@op` for advanced AST shape control
  beyond labels (labels are the primary field-naming mechanism; `@field` is
  reserved for overrides like `flatten` and explicit `kind: text`)
- **`%type LR`** — LR parser generation with `%left`, `%right`, `%prec`
  annotations
- **`%version`** — Diff-based parser regeneration
- **`%type LL(k=N)`** — Explicit lookahead control
- **Pratt parsing support** — `%pratt` directive for expression-heavy grammars
- **Error recovery** — `%sync` directive for synchronizing tokens
- **Parametric rules** — Template rules like Lark's `{param}` syntax
