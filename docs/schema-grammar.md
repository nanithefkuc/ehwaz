# Ehwaz `.ehwaz` MVP Grammar Subset

This document describes the syntax currently supported by the MVP compiler pipeline.

## File Structure

An `.ehwaz` file is a sequence of statements:

- directives (`%...`)
- annotations (`@...`)
- terminal definitions (`UPPER = ...`)
- rule definitions (`lower = ...`)

Statements may be terminated with `;` or by ASI (automatic semicolon insertion).

## Directives

Supported directives:

- `%grammar <Ident>`
- `%start <ident>`
- `%skip <UPPER_IDENT>`
- `%skip /regex/`
- `%type LL` (validated, otherwise ignored in MVP)

## Imports

Supported annotation:

- `@import std.SYMBOL`
- `@import "relative/path/file.ehwaz"`

## Definitions

- Terminals use uppercase identifiers:
  - `NUMBER = /[0-9]+/`
- Rules use lowercase identifiers:
  - `expr = term ( ("+" | "-") term )*`

## Expressions (EBNF)

Primary forms:

- terminal reference: `NUMBER`
- rule reference: `expr`
- string literal: `"+"`
- regex literal: `/.../` (terminal definitions only; not allowed directly in rule bodies)
- grouping: `( ... )`

Labels:

- `name:expr` attaches a semantic label to a sub-expression.
  The label names the generated AST field. Labels bind looser than postfix
  operators, so `items:param*` labels the repetition and infer `many` cardinality.

Operators:

- postfix repetition: `*`, `+`, `?`
- sequence: adjacency
- alternation: `|`

Precedence (high → low):

1. primary
2. label (`name:expr`)
3. postfix
4. sequence
5. alternation

## Notes

- String literals in rule bodies are promoted to anonymous literal terminals.
- Inline `%skip /.../` is promoted to anonymous skip terminals.
- Annotation expressions are represented in canonical IR as `kind: "annotation"` and treated as no-ops by analysis/lowering/backend in MVP.
- Labels are encoded in IR as `kind: "annotation"` with `name: "label"` and `args: ["<label_name>"]`.
- Cardinality is inferred from the labeled expression's shape and surrounding `repeat` context.
- Repeated labels with the same name on a rule are merged into a `many` field.
- Grammars without `%start` are treated as library grammars.
- In CLI usage without `--lib`, a missing `%start` emits a warning and omits the top-level generated `parse()` entry method.
