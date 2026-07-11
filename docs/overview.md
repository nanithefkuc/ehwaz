# Pipeline & Architecture

This document describes the Ehwaz compiler pipeline and module architecture as implemented.

## Overview

Ehwaz is a multi-pass compiler that transforms `.ehwaz` grammar source files into generated lexer/parser code. The pipeline has six stages, each producing an intermediate representation (IR). All stages after the parser operate on the same `IrDocument` data structure, enriching it progressively.

## Module Map

```
src/
├── main.rs              # Entry point: parse CLI args, run pipeline
├── lib.rs               # Module declarations
├── cli.rs               # CLI argument parsing (clap)
├── pipeline.rs          # Pipeline orchestration
├── lexer/               # Ehwaz schema language lexer (hand-written)
│   ├── lexer.rs         # Lexer with ASI
│   └── token.rs         # Token, TokenKind, Span types
├── parser/              # Ehwaz schema language parser
│   ├── parser.rs        # Recursive-descent parser
│   ├── surface.rs       # Surface IR types
│   └── ast_convert.rs   # AST node conversion utilities
├── canonical/           # Canonicalizer: Surface IR → Canonical IR
│   ├── canonicalizer.rs # Main canonicalization logic
│   ├── ir.rs            # Canonical IR type definitions (shared across pipeline)
│   ├── passes.rs        # Optimization passes C1-C4
│   ├── finalize.rs      # Fingerprint/UID finalization
│   ├── stdlib.rs        # Built-in standard terminal library
│   └── expr_eq.rs       # Structural expression equality
├── analyze/             # Analyzer: FIRST/FOLLOW, decisions, diagnostics
│   ├── analyzer.rs      # Main analysis orchestration (passes A1-A5)
│   ├── first_follow.rs  # FIRST/FOLLOW computation
│   ├── decisions.rs     # Decision/conflict detection
│   ├── left_recursion.rs# Left-recursion cycle detection
│   ├── diagnostics.rs   # Diagnostic emission
│   └── ir.rs            # Re-exports canonical IR as analyzed IR
├── lower/               # Lowerer: Analyzed IR → Executable Parser IR
│   ├── lower.rs         # Lowering logic (passes L1-L4)
│   └── ir.rs            # Re-exports canonical IR as executable IR
├── lr/                  # LALR(1) construction (for %type LALR grammars)
│   ├── bnf.rs           # EBNF → BNF flattening
│   ├── items.rs         # LR(1) item-set construction (closure/goto)
│   ├── lalr.rs          # LALR(1) state merging
│   ├── precedence.rs    # %op-based conflict resolution
│   └── table.rs         # Action/goto table construction + conflicts
├── dfa_compiler/        # DFA compiler for terminal regexes
│   ├── compiler.rs      # Compile regex → dense DFA
│   └── dense.rs         # DFA extraction and optimization
├── backend/             # Code generation backends
│   ├── manifest.rs      # Generation manifest with region hashes
│   ├── rust/            # Rust backend
│   │   ├── generate.rs  # Main code generation orchestrator
│   │   ├── token.rs     # Token enum generation
│   │   ├── lexer.rs     # DFA-based lexer generation
│   │   ├── cst.rs       # CST struct generation
│   │   ├── ast.rs       # AST struct generation
│   │   └── parser.rs    # LL, Pratt, and LALR parser generation
│   └── kotlin/          # Kotlin backend (mirrors Rust structure)
│       ├── generate.rs
│       ├── token.rs
│       ├── lexer.rs
│       ├── cst.rs
│       ├── ast.rs
│       └── parser.rs
└── util/                # Shared utilities
    ├── fingerprint.rs   # SHA-256 fingerprinting
    ├── id.rs            # ID generation (rule:..., expr:..., etc.)
    └── uid.rs           # Unique ID generation with prefixes
```

## Pipeline Stages

### Stage 1: Lexing (`src/lexer/`)

The **hand-written lexer** tokenizes `.ehwaz` source text into a token stream. It performs automatic semicolon insertion (ASI) so that semicolons are optional between statements.

**Key features:**
- Recognizes directives (`%`), annotations (`@`), identifiers, operators, string/regex literals, integers
- ASI: inserts virtual `Semi` tokens at statement boundaries when the next token is a statement starter and the current column is ≤ the statement start column
- ASI is suppressed inside `{ ... }` blocks (tracked via `brace_depth`)
- Reports errors for unterminated strings, unterminated regexes, invalid escape sequences, ambiguous statement boundaries, and unexpected characters

**Token kinds:** `Semi`, `Directive`, `Annotation`, `Ident`, `UpperIdent`, `String`, `Regex`, `Pipe`, `Star`, `Plus`, `Question`, `LParen`, `RParen`, `Equals`, `Dot`, `Colon`, `LBrace`, `RBrace`, `Comma`, `LBracket`, `RBracket`, `Integer`, `Eof`

### Stage 2: Parsing (`src/parser/`)

The **recursive-descent parser** consumes the token stream and produces a **Surface IR** (`GrammarFile`). This is a close-to-source representation that preserves declaration order.

**Surface IR structure:**
- `directives`: `%grammar`, `%start`, `%skip`, `%version`, `%type`, `%op`
- `annotations`: `@import`, `@inline`, `@expect`, `@node`, `@field`, `@trivia`, `@list`, `@since`, `@deprecated`
- `rules`: named rule definitions with expressions
- `terminals`: named terminal definitions with regex patterns

**Expression forms in Surface IR:** `Empty`, `Terminal`, `StringLiteral`, `RegexLiteral`, `Rule`, `Sequence`, `Alternative`, `Repeat`, `Annotation`, `Label`, `OpAnnotation`

### Stage 3: Canonicalization (`src/canonical/`)

The **canonicalizer** transforms Surface IR into **Canonical Grammar IR** (`IrDocument`). This is the central data structure used by all subsequent stages.

**Responsibilities:**
- Validates uniqueness of rule and terminal names
- Resolves `@import std.<TERMINAL>` to built-in standard terminal definitions
- Resolves `@import "<file>"` by parsing the included file
- Compiles terminal regexes into DFAs via `regex-automata`
- Normalizes expressions: labels become `annotation` nodes, string literals become anonymous `terminal` nodes, inline alternatives for string groups become terminal alternatives
- Processes annotations: `@inline`, `@expect`, `@node`, `@field`, `@trivia`, `@list`, `@since`, `@deprecated`
- Assigns unique IDs to all nodes (`rule:`, `expr:`, `terminal:`, etc.)
- Assigns UIDs (optimistic unique IDs) to major structures
- Computes fingerprints (SHA-256) for all components

**Optimization passes (C1–C4):**
- **C1 — Empty Node Elimination:** Strips `empty` items from sequences
- **C2 — Singleton Alternative Unwrap:** Replaces single-arm alternatives with their body
- **C3 — Nested Sequence Flattening:** Flattens nested sequences
- **C4 — Equivalent Alternative Pruning:** Removes duplicate alternative arms

Passes run to a fixpoint. They can be skipped individually via `--skip-passes C`.

### Stage 4: Analysis (`src/analyze/`)

The **analyzer** computes grammar properties and detects errors.

**Computations:**
- **FIRST/FOLLOW sets:** Fixed-point computation over all rules. FIRST sets track which terminals can start an expression; FOLLOW sets track which terminals can follow a rule.
- **LL(k) lookahead:** Computes `first_k` sets for decision points, supporting configurable lookahead depth beyond k=1.
- **Decisions:** Identifies choice points (alternatives, repeats) and builds decision tables with lookahead sets.
- **Conflict detection:** Detects LL(k) conflicts where two alternatives share lookahead tokens.
- **Left-recursion detection:** Builds a call graph and detects cycles using DFS. Reports left-recursive cycles with suggestions.

**Optimization passes (A1–A5):**
- **A1 — Dead Arm Pruning:** Removes alternative arms whose FIRST set is empty (unreachable)
- **A2 — Common Prefix Factoring:** Factors out common terminal prefixes from alternative arms
- **A3 — Redundant Optional Collapse:** Converts `(a?)?` to `a?`
- **A4 — Terminal Sequence Merging:** Merges consecutive terminal-only sequences into single terminals
- **A5 — Inline Rule Expansion:** Inlines rules marked with `@inline`

Passes that modify the AST trigger re-analysis (FIRST/FOLLOW recomputation). They can be skipped with `--skip-passes A`.

**Diagnostics emitted:**
- `ll_conflict` (error): LL(k) conflict with conflicting arms and witnesses
- `left_recursion` (error): Left-recursive cycle with cycle path
- `unused_terminal` (warning): Defined terminal never referenced by any rule

**Auto-k selection:** When `%type` is omitted, analysis starts at LL(1) and tries up to LL(4), recording the successful depth in `GrammarClass.effective_k`. An explicit `%type LL(k)` fixes lookahead at the requested `k`; unresolved conflicts are errors rather than triggering a bump.

**LALR path (`%type LALR`):** When the parser family is `LALR`, the analyzer takes a separate path (`src/lr/`) instead of the LL(k) analysis above. It flattens EBNF to BNF, constructs LR(1) item sets, merges them to LALR(1), and builds action/goto tables (`LrTable`) attached to `ir.lr`. Left recursion is the natural form under LALR and produces no error. Shift/reduce conflicts are resolved using `%op` precedence (yacc-style: a production's precedence is its rightmost terminal's binding power); unresolved conflicts become `lr_shift_reduce_conflict` / `lr_reduce_reduce_conflict` diagnostics. `@pratt` is rejected under LALR.

### Stage 5: Lowering (`src/lower/`)

The **lowerer** transforms the analyzed IR into **Executable Parser IR** by generating parser operations.

**Process:**
- Each rule is lowered to a `ParserUnit` containing a sequence of `ParserOp` operations
- Expression forms are translated to parser operations:
  - Terminals → `expect` ops (consume a specific token)
  - Rule references → `call` ops (invoke another parse function)
  - Alternatives → `choice` ops (lookahead-based dispatch)
  - Optionals → `optional` ops
  - Repeats → `repeat` ops
  - Labels → `start_field`/`finish_field` ops
  - Annotations → `start_node`/`finish_node` ops
  - Literals → `match_token`/`emit_token` ops
- Rules marked `@pratt` are lowered to a single `pratt` op referencing the atom rule; the backend generates a precedence-climbing loop from the `%op` operator table
- Error recovery: `error` ops with custom messages from `@expect`

**Optimization passes (L1–L4):**
- **L1 — Empty Rule Call Pruning:** Removes calls to rules with empty bodies
- **L2 — Adjacent CST Node Collapse:** Merges consecutive CST node boundaries
- **L3 — Repeated Optional Collapse:** Converts repeated optional patterns to zero-or-more repeats
- **L4 — Terminal Sequence Optimization:** Merges adjacent terminal consumption ops

**Parser strategy:** For LL grammars, the generated strategy is `recursive_descent` with `lookahead_k` set to the effective k from analysis. For LALR grammars, the strategy is `lalr` and the lowerer skips `ParserOp` lowering entirely (the `LrTable` in `ir.lr` is the source of truth); the backend emits a table-driven driver instead.

### Stage 6: Backend Code Generation (`src/backend/`)

The **backend** generates source code from the executable IR. Two backends are implemented:

#### Rust Backend (`src/backend/rust/`)

Generates a single `parser.rs` file containing:
- **Token module:** `TokenKind` enum with all terminal kinds, `Token` struct, `Display` impl
- **Lexer module:** DFA-based lexer with transition tables, byte classes, accept states
- **CST module:** arena-allocated `CstNode` values, flat child-index storage, `NodeId`, and `NodeKind`
- **AST module:** typed structs/enum plus `cst_to_ast` conversion derived from labels and annotations
- **Parser module:** LL recursive descent, Pratt precedence climbing, or an LALR state-stack driver

The generated code is formatted with `prettyplease` (via `syn`).

#### Kotlin Backend (`src/backend/kotlin/`)

Generates a single `Parser.kt` file containing:
- **Token module:** `TokenKind` enum, span-based `Token` data class, and text accessors
- **Lexer module:** DFA-based lexer with transition tables
- **CST module:** node arena, flat child-index storage, `NodeId`, and `NodeKind`
- **AST module:** sealed `AstNode` wrappers plus `cstToAst(cst, input)` conversion
- **Parser module:** LL recursive descent, Pratt precedence climbing, or an LALR state-stack driver

The Kotlin backend accepts a `--package` argument for the generated file's package declaration.

#### Generation Manifest

Both backends produce a `manifest.json` containing:
- `ir_hash`: SHA-256 of the serialized IR
- `target`: target language
- `backend_version`: compiler version
- `generated_files`: list of output files with per-region hashes for incremental generation

## IR Document Structure

The `IrDocument` is the central data structure shared across canonicalization, analysis, and lowering:

| Section | Populated by | Description |
|---------|-------------|-------------|
| `ir_schema` | Canonicalizer | Schema version identifier |
| `producer` | Canonicalizer | Compiler name and version |
| `versions` | Canonicalizer | Grammar, IR schema, compiler, and std versions |
| `grammar` | Canonicalizer | Grammar metadata (name, start rule, parser type, source info) |
| `imports` | Canonicalizer | Resolved import declarations |
| `symbols` | Canonicalizer | Terminal and rule symbol declarations |
| `lexicon` | Canonicalizer | Terminal definitions with compiled DFAs |
| `syntax` | Canonicalizer | Rule definitions with normalized expressions |
| `ast` | Canonicalizer | AST node/field/event declarations |
| `analysis` | Analyzer | FIRST/FOLLOW, decisions, diagnostics, grammar class |
| `parser` | Lowerer | Parser units with executable operations |
| `dependencies` | Canonicalizer | Inter-rule dependency graph |
| `fingerprints` | All stages | SHA-256 fingerprints for all components |

## Error Handling

Errors are propagated as `anyhow::Result` with contextual messages:

- **Lex errors:** Invalid characters, unterminated literals, ambiguous ASI
- **Parse errors:** Unexpected tokens, unknown directives, invalid imports, empty expressions
- **Canonicalize errors:** Duplicate definitions, undefined symbols, unknown directives, invalid values, regex compilation failures, file I/O errors
- **Analysis errors:** LL conflicts/left recursion, invalid Pratt/LALR combinations, and unresolved LR conflicts (fatal)
- **CLI errors:** Missing input file, unsupported target, mutually exclusive flags

Warnings (e.g., unused terminals, missing `%start`) are emitted to stderr but do not abort the pipeline.

## Dependency Graph

```
cli ───► pipeline ───► lexer ───► parser ───► canonicalizer ───► analyzer ───► lowerer ───► backend
                                                                    │
                                                              dfa_compiler
```

- `lexer` and `parser` are only used by `canonicalizer` (to parse the input grammar)
- `canonical`, `analyze`, and `lower` all share the same `IrDocument` type (defined in `canonical::ir`)
- `dfa_compiler` is used by `canonicalizer` to compile terminal regexes into DFAs
- `util` is used by all stages for fingerprinting, ID generation, and UID generation