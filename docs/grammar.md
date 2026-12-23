# Grammar Reference & Conventions

This document specifies the **Ehwaz v2** grammar language (`.ehwaz`), its standard library, semantic lowering rules, and canonical formatting conventions.

---

## 1. File Structure & Lexical Syntax

An `.ehwaz` file is a sequence of top-level declarations in any order (forward references between rules, terminals, and fragments are supported):

- `use` declarations (standard library items or relative grammar files)
- `skip` / `trivia` channel declarations
- `fragment` regex helper declarations
- Named `TERMINAL` declarations
- Parser `rule` declarations (plain, `start`, `inline`, parameterized `<...>`, and operator-precedence rules)

### Encoding & Comments

- An optional leading UTF-8 BOM (`\u{FEFF}`) is stripped.
- Source files must fit within `u32` byte offsets (**4 GiB** max; diagnostic `LEX000`).
- Line comments start with `//` and run to the end of the line.
- Block comments are delimited by `/* ... */` (non-nesting; unterminated block comments emit `LEX001`).

### String Literals

Double-quoted string literals (`"..."`) match exact UTF-8 text; appending the `i` suffix (`"..."i`, e.g. `"SELECT"i`) declares an **ASCII case-insensitive** keyword/literal terminal (priority **200**, literal tie-break rank, compiled with ASCII case folding `(?i-u:...)` and deduplicated case-insensitively across rules):

- Unescaped newlines inside a string literal are rejected (`LEX002`).
- Supported escape sequences:
  - `\"`, `\\`, `\n`, `\r`, `\t`, `\0`
  - `\xNN` (two ASCII hex digits -> Unicode scalar `0x00..=0xFF`)
  - `\u{...}` (1 to 6 hex digits denoting a valid Unicode scalar value)
- Any other escape sequence produces `LEX004`.

### Regex Literals

Regex literals use `/pattern/flags` syntax (unterminated regexes emit `LEX003`):

- Character classes `[...]` may contain unescaped `/` (with standard initial `]` handling such as `[]]` and `[^]]`).
- Backslash escapes (`\/`, `\\`, etc.) are preserved verbatim for `regex-syntax`.
- Supported flags immediately following the closing `/`:

| Flag | Meaning | Default |
|---|---|---|
| `i` | Case-insensitive matching | off |
| `s` | Dot (`.`) matches newline | off |
| `m` | Multi-line `^` and `$` | off |
| `x` | Ignore whitespace and `#` comments in pattern | off |
| `u` | Unicode mode | **on** |

Unknown flags emit `E2010`. Note that Unicode mode `u` is enabled by default; there is no surface flag to disable `u`, though inline regex flags like `(?-u:...)` follow standard `regex-syntax` rules. Word-boundary assertions (`\b`, `\B`) are forbidden (`E_LEX_WORD_BOUNDARY`) because dense byte DFAs cannot reliably enforce them.

### Identifier Casing & Contextual Keywords

Ehwaz v2 enforces casing conventions syntactically (`SYN003`, `SYN005`, `SYN006`, `SYN008`):

| Entity | Required Form | Recommended Convention | Examples |
|---|---|---|---|
| Terminal / Fragment | At least one ASCII uppercase letter, **no** ASCII lowercase letters | `SCREAMING_SNAKE_CASE` | `IDENT`, `C_LINE`, `HEX_INT`, `_TOK_1` |
| Parser Rule | Starts with ASCII lowercase or `_`, contains at least one ASCII lowercase letter | `snake_case` | `program`, `let_stmt`, `sep_by` |
| Field Label | Any valid identifier | `snake_case` | `name:IDENT`, `lhs:expr` |
| Variant Tag (`-> Name`) | Any valid identifier (normalized to `PascalCase` in `Schema`) | `PascalCase` | `-> Let`, `-> BinaryOp` |
| Template Parameter | Any valid identifier | `UPPERCASE` or `PascalCase` | `sep_by<T, SEP>` |

All grammar keywords (`use`, `skip`, `trivia`, `fragment`, `start`, `inline`, `prefix`, `postfix`, `left`, `right`, `nonassoc`) are **contextual**. They remain completely valid as rule names, field labels, or variant names whenever the surrounding grammar disambiguates them:

```ehwaz
start match = start:IDENT inline:IDENT
```

### Declaration Boundaries & Optional Semicolons

Declarations are terminated automatically without indentation sensitivity (ASI). A top-level declaration ends when:

1. An explicit `;` is encountered (optional; `ehwaz fmt` strips trailing semicolons except for empty rules `empty = ;`, where `;` is required), or
2. Outside parentheses `(...)` and angle brackets `<...>`, the parser sees either:
   - `<ident> =` or `<ident><...> =` (on the same line or a new line), or
   - a newline followed by a declaration starter (`use "..."`, `use mod.`, `skip UPPER|/re/`, `trivia UPPER|/re/`, `fragment NAME =`, `start ... =`, `inline ... =`).

Because `<ident> =` starts a new declaration even without a newline, keep `=` inside string literals (`"="`) when matching it as a token. Stray top-level semicolons emit `SYN002`.

---

## 2. Imports (`use`)

### Standard Library Imports

Import individual items or grouped items from `std` or a `std.<submodule>`:

```ehwaz
use std.sep_by
use std.{sep_by, delim}
use std.ascii.IDENT
use std.num.{UINT, DECIMAL}
use std.ws.WHITESPACE
use std.comment.{C_LINE, C_BLOCK,} // trailing comma allowed in { ... }
```

> **Note:** Glob imports (`use std.num.*`) are not accepted by the `.ehwaz` surface parser; list imported names explicitly inside `{ ... }`.

### File Imports

Import another `.ehwaz` file by relative path:

```ehwaz
use "lexer.ehwaz"
use "common/expr.ehwaz"
```

- Paths resolve relative to the importing file via `SourceProvider` (`FsSourceProvider` on disk).
- Duplicate imports of the same file within one file fail with `E2002`.
- Cyclic file imports fail with `E2003`.
- Missing or unreadable files fail with `E2001`.
- Importing the same `std` terminal across multiple files is allowed and deduplicated seamlessly; importing two different `std` terminals with the same short name (e.g., `std.ws.WHITESPACE` and `std.json.WHITESPACE`) fails with `E2007`.

---

## 3. Standard Library (`std`)

All standard library terminals have carefully tuned maximal-munch patterns and priorities (`50` or `60`, lower than user regexes at `100` and string literals at `200`):

### Built-in Terminals

| Module | Name | Pattern | Priority | Notes |
|---|---|---|---:|---|
| `std.ascii` | `IDENT` | `/[a-zA-Z_][a-zA-Z0-9_]*/` | 50 | ASCII identifier |
| `std.ascii` | `DIGITS` | `/[0-9]+/` | 50 | Raw digit sequence (allows leading zeros) |
| `std.ascii` | `HEX_DIGITS` | `/[0-9a-fA-F]+/` | 50 | Raw hex digits |
| `std.unicode` | `XID_IDENT` | `/[\p{XID_Start}_]\p{XID_Continue}*/` | 50 | Unicode UAX #31 identifier |
| `std.num` | `UINT` | `/0\|[1-9][0-9]*/` | 60 | Unsigned integer (no leading zeros); higher priority than `DECIMAL` so integers win ties |
| `std.num` | `DECIMAL` | `/(?:0\|[1-9][0-9]*)(?:\.[0-9]+)?(?:[eE][+-]?[0-9]+)?/` | 50 | Unsigned integer/float/exponent |
| `std.num` | `HEX_INT` | `/0[xX][0-9a-fA-F]+/` | 50 | `0x...` integer |
| `std.num` | `OCT_INT` | `/0[oO][0-7]+/` | 50 | `0o...` integer |
| `std.num` | `BIN_INT` | `/0[bB][01]+/` | 50 | `0b...` integer |
| `std.ws` | `WHITESPACE` | `/[ \t\n\r]+/` | 50 | All ASCII whitespace |
| `std.ws` | `HORIZONTAL` | `/[ \t]+/` | 60 | Spaces & tabs only (higher priority than `WHITESPACE` if both are used) |
| `std.ws` | `NEWLINE` | `/\r?\n/` | 50 | LF or CRLF |
| `std.comment` | `C_LINE` | `/\/\/[^\r\n]*/` | 50 | `//...` line comment (excludes newline) |
| `std.comment` | `C_BLOCK` | `/\/\*[^*]*(?:\*+[^*\/][^*]*)*\*+\//` | 50 | `/* ... */` block comment, maximal-munch safe without lazy `*?` |
| `std.comment` | `HASH_LINE` | `/#[^\r\n]*/` | 50 | `#...` line comment |
| `std.string` | `DOUBLE_QUOTED` | `/"(?:[^"\\]\|\\[\s\S])*"/` | 50 | Double-quoted string with backslash escapes |
| `std.string` | `SINGLE_QUOTED` | `/'(?:[^'\\]\|\\[\s\S])*'/` | 50 | Single-quoted string with backslash escapes |
| `std.json` | `NUMBER` | `/-?(?:0\|[1-9][0-9]*)(?:\.[0-9]+)?(?:[eE][+-]?[0-9]+)?/` | 50 | RFC 8259 **signed** JSON number |
| `std.json` | `STRING` | `/"(?:[^"\\\x00-\x1f]\|\\(?:["\\/bfnrt]\|u[0-9a-fA-F]{4}))*"/` | 50 | RFC 8259 JSON string |
| `std.json` | `WHITESPACE` | `/[ \t\n\r]+/` | 50 | RFC 8259 JSON whitespace |

**Design notes on `std` patterns:**
- **`std.num` is deliberately unsigned**: Parsing `2-3` in an expression language requires `2`, `-`, `3` (three tokens), not `2` followed by `-3`. Handle unary minus in a `> prefix` tier. Use `std.json.NUMBER` only in data formats where `-` is not an infix operator.
- **`std.comment.C_BLOCK` avoids lazy `*?`**: A maximal-munch DFA ignores laziness (`*?` behaves identically to `*` in maximal munch!), so `/\/\*[\s\S]*?\*\//` would greedily swallow from the first `/*` to the *last* `*/` in the file. Always use the negated-terminator pattern provided by `std.comment.C_BLOCK`.

### Built-in Rule Templates (`std`)

All `std` templates are `inline` parameterized rules:

| Template | Definition |
|---|---|
| `std.sep_by<T, SEP>` | `inline sep_by<T, SEP> = T (SEP T)*` |
| `std.sep_by_trailing<T, SEP>` | `inline sep_by_trailing<T, SEP> = T (SEP T)* SEP?` |
| `std.delim<OPEN, T, CLOSE>` | `inline delim<OPEN, T, CLOSE> = OPEN T CLOSE` |

---

## 4. Fragments, Terminals & Channels

### Fragments

Fragments are reusable regex building blocks that **never produce tokens** on their own:

```ehwaz
fragment DIGIT = /[0-9]/
fragment HEX   = /[0-9a-fA-F]/
HEX_LIT        = /0[xX]{HEX}+/
```

- Fragment declarations require a `/regex/` RHS (`SYN006`) and an `UPPERCASE` name.
- Reference fragments inside other fragments or terminal regexes with `{NAME}`.
- Expansion respects regex escapes (`\Q...\E`, `\p{...}`, `\P{...}`, `\u{...}`, `\U{...}`, `\x{...}`), character classes `[...]` (including nested classes), and `#` comments under the `x` flag—none of those are mistakenly expanded.
- When a fragment's flags differ from the enclosing regex's flags, Ehwaz wraps the expanded fragment in an inline flag group such as `(?i-s:...)`; otherwise it wraps it in `(?:...)`.
- Cyclic fragments fail with `E2012`; undefined fragments fail with `E2013`.
- Referencing a fragment in a parser rule (`E2011`) or channel (`E2014`) is an error.

### Terminals & Priorities

Terminals come from four sources:

1. Named literal declarations: `EQ = "="` (priority **200**)
2. Inline string literals in rules: `"let"`, `"+"` (promoted and deduplicated to anonymous terminals `__lit_N`, priority **200**)
3. Named or inline regexes: `IDENT = /[a-z]+/` or `/[0-9]+/` (inline regexes deduplicated by `(expanded_pattern, flags)` into `__re_N`, priority **100**)
4. Imported `std.*` terminals (priority **50** or **60**)

**Lexing resolution order:**
1. **Longest match (maximal munch)** always wins first (so `"letter"` matches `IDENT`, not `"let"` + `"ter"`, and `"=="` wins over `"="`).
2. **Tie-breaking on identical match length**: higher `priority` wins, then `Literal` beats `Regex`.
3. **Unresolved ties**: if two distinct terminals match the exact same prefix with the same priority and same kind (`Literal` vs `Regex`), compilation fails with `E_LEX_AMBIGUOUS`. Ehwaz intentionally does **not** use silent declaration-order precedence.

### Channels (`skip` and `trivia`)

```ehwaz
skip WHITESPACE, /\/\/[^\r\n]*/
trivia C_BLOCK
```

- **`normal` (default)**: Visible to the parser and recorded in `Tree::tokens` (`trivia_mask[i] == false`).
- **`skip`**: Matched and discarded immediately by the lexer. Never stored in `Tree::tokens` and never seen by the parser.
- **`trivia`**: Preserved in `Tree::tokens` with `trivia_mask[i] == true`, skipped by the parser during lookahead and consumption, and omitted by `format_sexpr()`.
- A terminal cannot belong to both `skip` and `trivia` (`E2015`).

### Stateful Lexer Modes, Actions, Counted/Tagged Delimiters & Off-Side Indentation

Grammars with nested comments, string interpolation, newline suppression inside delimiters, counted delimiters (such as Kotlin multi-dollar strings or Rust raw strings), tag-matched delimiters (such as PostgreSQL dollar-quoted strings `$$...$$` / `$tag$...$tag$`), or off-side indentation (such as Python) can declare lexer modes and per-rule actions (`-> <actions>`):

```ehwaz
eof dedent(DEDENT)
skip /#![^\r\n]*/ -> bof
skip "/*" -> push(BLOCK_COMMENT)
NEWLINE = /\r\n|\r|\n/ -> goto(BOL)
LPAREN = "(" -> push(INSIDE)
RPAREN = ")" -> pop
INTERP_PREFIX = /\$+"/ -> drop(1) push(STRING_PREFIX, count("$"))
DOLLAR_OPEN = /\$(?:[a-zA-Z_][a-zA-Z0-9_]*)?\$/ -> push(DOLLAR_STR, tag)

mode DOLLAR_STR {
    eof error
    DOLLAR_CLOSE = /\$(?:[a-zA-Z_][a-zA-Z0-9_]*)?\$/ -> match_tag(else: skip) pop
    skip /[^$]+/
    skip /\$/
}

start mode BOL {
    eof dedent(DEDENT)
    skip /[ \t\f]*(?:#[^\r\n]*)?(?:\r\n|\r|\n)/
    skip /[ \t\f]+/ -> indent(INDENT, DEDENT) goto(DEFAULT)
    skip /[^ \t\f\r\n#]/ -> keep(0) indent(INDENT, DEDENT) goto(DEFAULT)
}

mode BLOCK_COMMENT {
    eof error
    skip "/*" -> push(BLOCK_COMMENT)
    skip "*/" -> pop
    skip /[^*\/]+|[*\/]/
}

mode INSIDE : DEFAULT {
    eof error
    NEWLINE = /\r\n|\r|\n/
    skip NEWLINE
}
```

- **`[start] mode NAME [: PARENT] { ... }`**: Declares a lexer mode. Marking at most one mode `start mode` starts lexing in that mode while keeping `DEFAULT` as mode `0` for top-level terminals and inline string literals (duplicate `start mode` emits `E2029`). Inheriting from `: PARENT` (or `: DEFAULT`) copies parent rules unless overridden by name/pattern. Cycles (`E2027`) and undefined parent modes (`E2028`) are rejected.
- **EOF directives (`eof error` / `eof dedent(DEDENT)`)**: Allowed at top level (for `DEFAULT`) and inside any `mode { ... }`. `eof error` makes reaching EOF in that mode a lex error; `eof dedent(DEDENT)` flushes every open indentation level on the stack as zero-width `DEDENT` tokens before returning EOF.
- **Mode transitions**: `push(MODE [, count_expr | tag])`, `goto(MODE [, count_expr | tag])`, `pop`. Each stack frame carries an optional `u32` delimiter count (`INT`, `count("c")`, or `len_sub(N)`) and/or an optional captured source slice (`tag`, saving the matched opening delimiter slice on the mode stack for zero-allocation tag matching).
- **Match rewriting, guards & indentation**:
  - `as TERM`: Emit matched text under another terminal's token kind.
  - `drop(N)` / `keep(N | count)`: Trim the matched span before advancing (unmatched suffix is re-lexed in the target mode).
  - `bof`: Restrict the rule to byte offset `0` (beginning of file, e.g. shebang lines or UTF-8 BOM).
  - `when_count("c", else: TERM | skip)` / `match_count("c", else: TERM | skip)`: Guard a rule against the active mode frame's delimiter count (split-excess prefix vs. exact count).
  - `match_tag(else: TERM | skip)`: Guard a rule against the active mode frame's saved delimiter tag slice (exact byte equality); if the candidate closing tag differs from the opening tag, the rule stays in the current mode and emits `TERM` or skips the span.
  - `indent(INDENT, DEDENT [, tab: N])`: Measures leading whitespace columns (default `tab: 8`, `\f` form-feed reset, Python 3 dual-column `(col, altcol)` mixed-tab/space `TabError` and unindent `IndentationError` checks, and trailing-whitespace-at-EOF handling), emitting `INDENT` on deeper levels or one or more zero-width `DEDENT` tokens on dedent. Undeclared `INDENT` / `DEDENT` names are auto-registered as synthetic parser-visible terminals.
- Single-mode grammars without mode blocks or actions continue to compile to Ehwaz's zero-overhead single-mode DFA fast path; modal grammars without `indent(...)` / `eof dedent(...)` or `tag` emit zero indentation or tag-stack state/branches.

---

## 5. Rules, Modifiers & Parameterized Templates

### Modifiers: `start` and `inline`

```ehwaz
start program = stmts:stmt*
inline semi = ";"
```

- **`start`**: Designates the entry rule of the grammar.
  - At most one rule may be marked `start` (`E2025`).
  - If no rule is marked `start`, Ehwaz selects the **first non-inline rule in the root file** (falling back to the first non-inline rule in any imported file).
  - If no non-inline rule exists at all, compilation fails with `E2026`.
  - Parameterized rules cannot be marked `start` (`E2009`).
- **`inline`**: Transparent helper rule that emits **no CST node** and **no AST type**.
  - Any labeled fields inside an `inline` rule are **forwarded** into the enclosing non-inline rule (or variant) with appropriate cardinality widening (e.g., if `type_ann?` wraps `ty:IDENT`, the caller receives `ty: Option<&str>`).
  - You cannot directly apply a label to an `inline` rule (`ann:type_ann` fails with `E_SCHEMA_LABEL_INLINE`)—reference it bare so its internal fields forward cleanly.
  - Precedence rules cannot be `inline` (`E_SCHEMA_INLINE_OP`).

### Parameterized Rule Templates

Define generic grammar helpers with `<P1, P2, ...>`:

```ehwaz
inline comma_list<ITEM> = ITEM ("," ITEM)*

array = "[" comma_list<items:value>? "]"
```

- Parameter lists and argument lists cannot be empty (`<>` emits `SYN009`/`SYN016`) and do not allow trailing commas.
- Duplicate parameter names emit `E2010`; wrong call arity emits `E2018`.
- Arguments can be arbitrary surface expressions (including labels, literals, sequences, alternations, repeats, or nested template instantiations).
- Templates are **monomorphized on demand** into specialized HIR rules and memoized by `(template_name, canonical_args)`.
- Recursive template instantiation with identical arguments reuses the memoized rule; recursive instantiation with diverging arguments is rejected (`E2019`).

---

## 6. Expressions, Labels & Variants

### Expression Operators & Precedence

Inside a rule arm (from tightest to loosest binding):

1. **Atoms**: `"literal"`, `/regex/flags`, `IDENT`, `rule`, `template<arg1, arg2>`, `( expr )`, `()` (empty), `~` (token adjacency — Packrat and LL(k))
2. **Postfix repetition**: `e?` (optional, 0..1), `e*` (zero or more), `e+` (one or more) — stackable
3. **Prefix predicates & field labels**: `&e` (positive lookahead predicate — general `e` in Packrat; single-terminal or flat terminal-alternation `&T` / `&(A | B)` in LL(k)), `!e` (negative lookahead predicate — general `e` in Packrat; single-terminal or flat terminal-alternation `!T` / `!(A | B)` in LL(k)), `field:expr` (attaches to the postfix expression immediately following `:`; labels are disallowed inside predicates and on predicates themselves)
4. **Sequence**: `e1 e2 e3`
5. **Alternation**: `e1 | e2` (inside parentheses `(...)` or at top-level arm boundaries)

- **Lookahead predicates (`&e`, `!e`) and token adjacency (`~`)**: `&e` and `!e` test whether `e` matches at the current token position without consuming input; `~` succeeds iff the next non-trivia token starts at the exact byte offset where the previous token ended (no intervening whitespace, comments, or trivia — ideal for splitting operators like `>=`, `>>`, `>>=`, `+=`, `?.`, `!!`, `!in`, and `return@label`). Packrat supports arbitrary PEG predicates (`&e`, `!e`) and `~`; LL(k) supports `~` and single-terminal / flat terminal-alternation predicates (`&T`, `!T`, `&(A | B)`, `!(A | B)`), while rejecting multi-token/non-terminal predicates with `E_ENGINE_UNSUPPORTED_FEATURE`. Using `&`, `!`, or `~` under LR engines (`lalr`, `ielr`, `glr`) emits `E_ENGINE_UNSUPPORTED_FEATURE`.

An empty rule body is written explicitly with a semicolon (`empty = ;`), or an empty arm inside a tagged rule can be written `| -> Empty`.

### Labels & Inferred Field Types / Cardinalities

Only **labeled** subexpressions appear as typed AST fields. Valid label targets are:

- A terminal (`"kw"`, `/re/`, `IDENT`) -> `FieldType::Token`
- A non-inline rule (`expr`) -> `FieldType::Node(TypeId)`
- A repeat of a valid target (`items:expr*`, `opt:IDENT?`)
- A homogeneous alternation of valid targets (`op:("+" | "-")` -> `FieldType::Token`)

Labeling a sequence (`x:("a" "b")`), empty expression, nested label, inline rule, or heterogeneous alternation (`x:(IDENT | expr)`) is rejected (`E_SCHEMA_COMPLEX_LABEL` / `E_SCHEMA_LABEL_INLINE`).

When the same field label appears multiple times within one struct or variant, all captures must have the **same `FieldType`** (`E_SCHEMA_HETEROGENEOUS_FIELD`), and cardinalities combine algebraically:

- **In sequence**: `One + One -> Many`; `One + Optional/Many/OneOrMore -> OneOrMore`; `Optional + Optional -> Many`.
- **Across untagged alternatives**: present in all arms combines via `alt_join`; missing in at least one arm widens with zero (`One -> Optional`, `OneOrMore -> Many`).
- **Under repetition**: `e?` widens with zero; `e*` widens to `Many`; `e+` widens `One -> OneOrMore` and `Optional -> Many`.

### Struct Rules vs. Enum Rules (`-> Variant`)

Every non-inline rule produces either a **Struct** or an **Enum** in the inferred `Schema`:

- **Struct rule**: None of its top-level arms carry `-> Variant`. The rule gets a single CST `NodeKind` (`PascalCase(rule_name)`) and a single wrapper struct.
- **Enum rule**: **Every** top-level arm (and, for precedence rules, every atom and every tier arm) carries `-> Variant`.
  - Mixing tagged and untagged arms is an error (`E_SCHEMA_MIXED_VARIANTS`).
  - Variant names must be unique per rule (`E_SCHEMA_DUP_VARIANT`).
  - `-> Variant` is only valid on top-level rule/tier arms, never inside parentheses (`SYN015`).

#### Inline vs. Delegating Variants

Within an enum rule, each arm becomes either:

- **Delegating variant (zero-wrapper)**: When the arm's entire body is a bare reference to a single non-inline rule (`let_stmt -> Let`), no extra wrapper CST node is emitted—the CST node has `LetStmt`'s own `NodeKind`, and the enum's `.kind()` dispatches directly to `StmtKind::Let(LetStmt)`. Two variants in the same enum cannot delegate to the same target rule (`E_SCHEMA_DUP_DELEGATE`).
- **Inline variant**: Any other arm (e.g., `value:expr ";" -> ExprStmt` or `val:UINT -> Int`) allocates a dedicated CST `NodeKind` named `<RulePascal><VariantPascal>` (e.g. `StmtExprStmt`, `ExprInt`) and a wrapper struct of the same name.

### Declarative GLR Disambiguation (`@prefer`, `@avoid`, `@longest`, `@shortest`)

Top-level rule arms (including single-arm rules and `>` precedence tier arms) may carry optional GLR SPPF disambiguation annotations after any `-> Variant`:

```ehwaz
stmt = "if" "(" cond:expr ")" then_body:stmt "else" else_body:stmt -> IfElse @longest(then_body)
     | "if" "(" cond:expr ")" then_body:stmt                       -> IfOnly @longest(then_body)

block_item = decl_spec_typedef init_decl ";" -> TypedefDecl @prefer
           | stmt                            -> Stmt
```

- **Priority rank**: `@prefer` (`+1`) and `@avoid` (`-1`, default `0`) filter competing packed families strictly **node-locally** at each ambiguous SPPF node (`@prefer` on a child rule does not leak upward into an unannotated parent).
- **Extent tie-breaking**: `@longest(field)` and `@shortest(field)` break ties among rank-tied competing families when every rank-tied survivor specifies the same `(direction, field_name)` and captures that field from the same left token offset. The named field must bind a **single direct RHS slot** on that arm (`E_DISAMBIG_FIELD`).
- **Recognition preservation & strictness**: Disambiguation never rejects a parse when only one derivation exists; remaining unresolved ties or cycles still fail strictly with `E_PARSE_AMBIGUOUS`.
- **Engine gating**: Reachable disambiguation annotations are supported exclusively by `--engine glr`; compiling them under `ll`, `lalr`, `ielr`, or `packrat` emits `E_ENGINE_UNSUPPORTED_FEATURE`.

---

## 7. Operator Precedence Rules (`>`)

Any non-inline rule can declare base **atoms** followed by one or more precedence tiers separated by `>`, ordered from **tightest (highest precedence) to loosest (lowest precedence)**:

```ehwaz
expr = val:UINT                                     -> Int
     | name:IDENT                                   -> Var
     | "(" inner:expr ")"                           -> Paren
     > postfix
       callee:expr "(" (args:expr ("," args:expr)*)? ")" -> Call
     | arr:expr "[" idx:expr "]"                    -> Index
     > right
       lhs:expr "^" rhs:expr                        -> Pow
     > prefix
       "-" operand:expr                             -> Neg
     > left
       lhs:expr "*" rhs:expr                        -> Mul
     | lhs:expr "/" rhs:expr                        -> Div
     > left
       lhs:expr "+" rhs:expr                        -> Add
     | lhs:expr "-" rhs:expr                        -> Sub
     > nonassoc
       lhs:expr "<" rhs:expr                        -> Lt
     | lhs:expr "<=" rhs:expr                       -> Le
     > right
       cond:expr "?" then_val:expr ":" else_val:expr -> Cond
```

### Rules & Supported Operator Shapes

1. **Base atoms**: At least one atom arm must precede the first `>` (`SYN010`, `E2020`). Atoms may contain self-references **only when guarded** by leading/trailing tokens (e.g., `"(" inner:expr ")"`); unguarded self-recursion in an atom fails with `E2021`.
2. **Five tier fixities**: `prefix`, `postfix`, `left`, `right`, `nonassoc`.
3. **Arm shapes by fixity**:
   - `prefix`: `<head> [label:]<self>` (`E2022`). Default operand field name if unlabeled: `operand`.
   - `postfix`: `[label:]<self> <suffix>` (`E2023`). Default operand field name if unlabeled: `operand`.
   - `left` / `right` / `nonassoc` (binary): `[label:]<self> <op> [label:]<self>` (`E2024`). Default field names: `lhs`, `rhs`.
   - `left` / `right` / `nonassoc` (ternary): `[label:]<self> <first> [label:]<self> <second> [label:]<self>` (`E2024`). Default field names: `test`, `mid`, `rhs`. The middle operand always parses at the loosest precedence level (`expr`).
   - All operator heads/suffixes/separators may be multi-token expressions, may contain labels (such as `op:("+" | "-")`), and may not be empty or start/end with an unguarded self-reference.
4. **Right-associative + looser prefix interaction**: When a `right` tier is immediately followed by one or more looser `prefix` tiers (as in `> right lhs:expr "^" rhs:expr` followed by `> prefix "-" operand:expr`), both LL+Pratt and LALR(1) give identical mathematical/Lua semantics:
   - `-2 ^ 2` parses as `-(2 ^ 2)` (`Neg(Pow(2, 2))`)
   - `2 ^ -3` parses as `2 ^ (-3)` (`Pow(2, Neg(3))`)
   - `-2 ^ -3 ^ 4` parses as `-(2 ^ (-(3 ^ 4)))`
5. **Non-associative tiers**: Chaining any two operators in the same `nonassoc` tier (`a < b < c` or `a < b <= c`) is rejected at parse time in both engines (`E_PARSE_NONASSOC` in LL, syntax error in LALR). Parenthesizing `(a < b) < c` is accepted.
6. **Struct mode vs. Enum mode**: Precedence rules work both with `-> Variant` tags on all atoms and tier arms (producing an `Enum`) and with no `-> Variant` tags at all (producing a single `Struct` combining all labeled fields).

---

## 8. Formatting Conventions (`ehwaz fmt`)

`ehwaz fmt` defines the canonical style for `.ehwaz` files (default width: **100** columns, minimum effective width: **20**):

- **Item spacing**: Contiguous `use`, `skip`/`trivia`, and `TERMINAL`/`fragment` declarations stay tightly grouped; blank lines separate different declaration groups and surround every parser rule.
- **Terminal alignment**: Contiguous `TERMINAL`/`fragment` blocks (split on blank lines) align their `=` signs.
- **Pipe & tier alignment**: Multi-arm rules align `|` and `>` under the rule's `=`; leading `|` after `=` or `>` is normalized away; trailing semicolons are stripped (except on empty rules `rule = ;`).
- **Variant arrow alignment**: Consecutive arms with `-> Variant` align their `->` column, subject to outlier caps (`MAX_ALIGN_GAP = 24`, `MAX_ALIGN_COL = 48`) so one very long arm never pushes sibling arrows far off to the right.
- **Atomic labels**: Field captures `label:expr` are never line-broken between `label:` and `expr`.
- **Comments & idempotency**: Leading, inline, and trailing `//` and `/* ... */` comments are preserved; running `ehwaz fmt` twice always yields identical output.
