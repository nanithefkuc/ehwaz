---
title: Ehwaz Parser IR — Implementation Reference
version: 0.1
revision: r1
date: 2026-06-17
---

# Ehwaz Parser IR — Implementation Reference

## 1. Overview

The Ehwaz Parser IR is a target-neutral intermediate representation for Ehwaz grammars.

It exists to support:

1. **Portable parser generation** across multiple target languages, including Rust, Kotlin, Python, and future backends.
2. **Semantic analysis** of Ehwaz grammars, especially LL parsing analysis.
3. **Diff-based parser patching**, allowing generated parsers to be upgraded without regenerating entire parser outputs.
4. **Stable implementation contracts** between the frontend, analyzer, optimizer, backend code generators, and patching system.

The IR is not generated source code. It is a structured description of grammar semantics, lexer behavior, parser decisions, AST/CST construction behavior, diagnostics, dependencies, and stable fingerprints.

The canonical data flow is:

```text
.ehwaz source
    ↓
Surface IR
    ↓
Canonical Grammar IR
    ↓
Analyzed IR
    ↓
Executable Parser IR
    ↓
Target Backend
    ↓
Generated Code + Generation Manifest
```

The Ehwaz Parser IR described in this document focuses on the canonical, analyzed, and executable layers.

---

## 2. Design Goals

The IR MUST satisfy the following goals.

### 2.1 Target Neutrality

The IR MUST NOT depend on the implementation language of the generated parser.

The IR MUST NOT contain target-specific constructs such as:

- Rust ownership details
- Kotlin JVM-specific APIs
- Python runtime assumptions
- target-language regex dialects as the source of truth
- emitted source code as its primary representation

Instead, the IR MUST describe:

- grammar symbols
- terminal definitions
- normalized rule expressions
- parser decisions
- token matching policies
- AST/CST events
- diagnostics
- dependency edges
- fingerprints
- patchable generated-code ownership metadata

### 2.2 Determinism

Given the same input grammar, compiler version, standard library version, and compiler configuration, the canonical IR SHOULD be byte-for-byte reproducible.

The IR serialization MUST use deterministic ordering rules.

Implementations MUST avoid nondeterministic map ordering when emitting canonical IR.

### 2.3 Patchability

The IR MUST support diff-based parser regeneration.

To support patching, the IR MUST include:

- stable entity IDs
- per-entity fingerprints
- dependency graph edges
- parser-unit ownership IDs
- enough information to map IR entities to generated code regions through a generation manifest

### 2.4 Human Inspectability

The primary development serialization format SHOULD be canonical JSON.

Other formats, such as CBOR, MessagePack, or Protobuf, MAY be added later.

### 2.5 Forward Compatibility

The IR MUST include an explicit schema version.

Consumers MUST reject unsupported major schema versions.

Consumers SHOULD ignore unknown fields when the schema version indicates compatibility.

---

## 3. Terminology

| Term | Meaning |
|---|---|
| **Grammar source** | An `.ehwaz` file or set of imported `.ehwaz` files. |
| **Surface IR** | A representation close to parsed source syntax. Useful for diagnostics and tooling. |
| **Canonical Grammar IR** | A normalized representation of resolved grammar semantics. |
| **Analyzed IR** | Canonical IR plus grammar facts such as FIRST/FOLLOW sets and LL decisions. |
| **Executable Parser IR** | A target-neutral parser execution plan consumed by code generators. |
| **Entity** | A named or addressable object in the IR, such as a rule, terminal, decision, or parser unit. |
| **Entity ID** | A stable textual identifier for an entity. |
| **UID** | Optional opaque persistent identifier for rename-tolerant tracking. |
| **Fingerprint** | A deterministic content hash for an entity. |
| **Generation manifest** | A separate artifact mapping IR entities to generated code regions. |
| **Semantic hash** | A fingerprint that ignores comments, formatting, and source-span movement. |
| **CST** | Concrete syntax tree. |
| **AST** | Abstract syntax tree. |

---

## 4. Normative Language

The keywords **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT**, **MAY**, and **RECOMMENDED** are to be interpreted as described in RFC 2119.

---

## 5. IR Layer Model

The Ehwaz compiler pipeline SHOULD use the following IR layers.

```text
Source
  └── Surface IR
        └── Canonical Grammar IR
              └── Analyzed IR
                    └── Executable Parser IR
                          └── Generated Code
```

### 5.1 Surface IR

Surface IR preserves source-level details.

It MAY contain:

- comments
- original whitespace-sensitive layout
- semicolon insertion information
- source spans
- unresolved imports
- original EBNF grouping
- source-order declarations

Surface IR SHOULD NOT be used as the primary input to patching because it is sensitive to cosmetic source changes.

### 5.2 Canonical Grammar IR

Canonical Grammar IR is the normalized semantic representation of the grammar.

It MUST contain:

- resolved grammar metadata
- resolved imports
- symbol table
- explicit terminal definitions
- explicit anonymous literal terminals
- normalized EBNF expressions
- skip rules
- source-origin metadata
- entity IDs
- semantic fingerprints
- dependency edges

Canonical Grammar IR is the primary layer for semantic diffing.

### 5.3 Analyzed IR

Analyzed IR extends Canonical Grammar IR with computed facts.

It SHOULD contain:

- nullable facts
- FIRST sets
- FOLLOW sets
- LL decision metadata
- effective lookahead depth
- left-recursion diagnostics
- grammar conflicts
- lexer ambiguity information
- unreachable/unused symbol diagnostics

### 5.4 Executable Parser IR

Executable Parser IR describes a target-neutral parser execution plan.

It MUST be suitable for lowering into multiple implementation languages.

It SHOULD contain:

- parser strategy
- parser units
- decision trees
- terminal expectations
- rule calls
- repetition plans
- optional-branch plans
- error behavior
- AST/CST construction events

---

## 6. Serialization Requirements

### 6.1 Canonical Serialization

The canonical JSON serialization MUST obey the following rules:

1. Object keys MUST be sorted lexicographically.
2. Arrays whose order is semantically meaningful MUST preserve semantic order.
3. Arrays whose order is not semantically meaningful SHOULD be sorted by entity ID.
4. Strings MUST use normalized escaping.
5. Default values SHOULD be emitted explicitly in canonical IR.
6. Source spans MUST NOT affect semantic fingerprints.
7. Comments MUST NOT be included in canonical fingerprints.
8. Formatting differences in `.ehwaz` source MUST NOT alter semantic fingerprints.

### 6.2 Top-Level Shape

The top-level IR document MUST have this general shape:

```json
{
  "ir_schema": "ehwaz.ir/0.1",
  "producer": {},
  "versions": {},
  "grammar": {},
  "imports": [],
  "symbols": {},
  "lexicon": {},
  "syntax": {},
  "ast": {},
  "analysis": {},
  "parser": {},
  "dependencies": {},
  "fingerprints": {}
}
```

Fields MAY be empty if not applicable to a compiler stage, but canonical full IR SHOULD include all top-level sections.

---

## 7. Versions

The IR MUST distinguish between multiple version concepts.

```json
{
  "versions": {
    "grammar_version": 1,
    "ir_schema_version": "0.1",
    "compiler_version": "0.1.0",
    "std_version": "0.1"
  }
}
```

| Field | Meaning |
|---|---|
| `grammar_version` | User-facing grammar version, eventually sourced from `%version`. |
| `ir_schema_version` | IR schema compatibility version. |
| `compiler_version` | Ehwaz compiler version that produced the IR. |
| `std_version` | Version of the Ehwaz standard library used for imports. |

### 7.1 Schema Version Compatibility

Consumers MUST reject incompatible `ir_schema_version` values.

Patch generation SHOULD include both source and target IR schema versions.

---

## 8. Entity IDs

Every meaningful entity in the IR MUST have a stable textual ID.

Entity IDs SHOULD use this format:

```text
kind:GrammarName.QualifiedName
```

Examples:

```text
grammar:Json
term:Json.NUMBER
term:Json._lit_true
rule:Json.value
expr:Json.value.root
decision:Json.value.root
parsefn:Json.value
astnode:Json.Array
lexer:Json.default
```

### 8.1 Required Entity Kinds

The following entity kinds are reserved:

| Prefix | Entity kind |
|---|---|
| `grammar:` | Grammar |
| `module:` | Imported or source module |
| `term:` | Terminal |
| `rule:` | Grammar rule |
| `expr:` | Expression node |
| `decision:` | Parser decision point |
| `parsefn:` | Parser unit/function |
| `astnode:` | AST node declaration |
| `lexer:` | Lexer plan |
| `diag:` | Diagnostic |
| `region:` | Generated output region |

### 8.2 Persistent UIDs

Implementations MAY include opaque persistent UIDs for rename-tolerant patching.

Example:

```json
{
  "id": "rule:Json.value",
  "uid": "r_01J0G7M1F7C2Z7S9M8P6X4D2Q1",
  "name": "value"
}
```

If UIDs are used, they SHOULD be stored in a lock file or manifest so that entity identity can survive source-level renames.

### 8.3 ID Stability

Entity IDs MUST be deterministic.

Anonymous literal terminals MUST NOT be assigned IDs solely based on source order.

---

## 9. Grammar Metadata

The `grammar` section describes the resolved grammar.

```json
{
  "grammar": {
    "id": "grammar:Json",
    "uid": "g_01J0G7M1F7C2Z7S9M8P6X4D2Q1",
    "name": "Json",
    "version": 1,
    "start_rule": "rule:Json.value",
    "type": {
      "family": "LL",
      "requested_k": null,
      "auto_k": true,
      "max_k": 4
    },
    "source": {
      "root_file": "json.ehwaz",
      "source_hash": "sha256:..."
    }
  }
}
```

### 9.1 Fields

| Field | Required | Meaning |
|---|---:|---|
| `id` | Yes | Grammar entity ID. |
| `uid` | No | Optional persistent UID. |
| `name` | Yes | Resolved grammar name. |
| `version` | Yes | Grammar version. |
| `start_rule` | No | Resolved start rule ID. Omitted for library grammars with no `%start`. |
| `type` | Yes | Parser family and lookahead configuration. |
| `source` | Recommended | Source root and source hash metadata. |

### 9.2 Parser Type

For Ehwaz `0.1`, the only required parser family is `LL`.

```json
{
  "family": "LL",
  "requested_k": null,
  "auto_k": true,
  "max_k": 4
}
```

If `%type` is omitted in source, the compiler SHOULD emit an explicit default.

---

## 10. Imports

The `imports` section records resolved imports.

Source-level imports MUST be resolved before Canonical Grammar IR is emitted.

Example:

```json
{
  "imports": [
    {
      "source": "std.NUMBER",
      "resolved_as": "term:Json.NUMBER",
      "kind": "symbol",
      "provider": {
        "package": "std",
        "version": "0.1",
        "symbol": "NUMBER",
        "fingerprint": "sha256:..."
      }
    },
    {
      "source": "common/terminals.ehwaz",
      "kind": "file",
      "resolved_file": "common/terminals.ehwaz",
      "fingerprint": "sha256:..."
    }
  ]
}
```

### 10.1 Import Kinds

| Kind | Meaning |
|---|---|
| `symbol` | Imports a named terminal or rule from a module. |
| `file` | Includes another `.ehwaz` file inline. |

### 10.2 Import Fingerprints

Imported symbols and imported files SHOULD include fingerprints.

If an imported symbol changes, downstream grammars SHOULD be considered for invalidation.

---

## 11. Symbol Table

The `symbols` section maps entity IDs to symbol metadata.

```json
{
  "symbols": {
    "term:Json.NUMBER": {
      "kind": "terminal",
      "name": "NUMBER",
      "origin": {
        "kind": "import",
        "from": "std.NUMBER"
      }
    },
    "rule:Json.value": {
      "kind": "rule",
      "name": "value",
      "origin": {
        "kind": "local",
        "file": "json.ehwaz",
        "span": {
          "start_byte": 75,
          "end_byte": 139
        }
      }
    }
  }
}
```

### 11.1 Symbol Kinds

The following symbol kinds are defined:

| Kind | Meaning |
|---|---|
| `terminal` | Lexical terminal symbol. |
| `rule` | Non-terminal grammar rule. |

The `visibility` field is reserved for future use and MUST NOT be emitted in
IR `0.1` / MVP.

### 11.2 Origin

Every symbol SHOULD include origin metadata.

Origin kind MAY be one of:

| Origin kind | Meaning |
|---|---|
| `local` | Defined in the current grammar. |
| `import` | Imported from another grammar/module. |
| `generated` | Generated by the compiler, such as anonymous literal terminals. |
| `builtin` | Provided by the compiler or standard library. |

Source spans SHOULD use byte offsets.

Source spans MUST NOT affect semantic fingerprints.

---

## 12. Lexicon

The `lexicon` section defines tokenization behavior.

```json
{
  "lexicon": {
    "unicode": {
      "encoding": "utf-8",
      "span_unit": "byte",
      "line_column_policy": "computed"
    },
    "match_policy": {
      "primary": "longest_match",
      "tie_breaker": "priority_then_definition_order",
      "literal_default_priority": 200,
      "regex_default_priority": 100
    },
    "terminals": [],
    "skip": []
  }
}
```

### 12.1 Unicode Policy

The MVP policy is:

```json
{
  "encoding": "utf-8",
  "span_unit": "byte",
  "line_column_policy": "computed"
}
```

Backends MAY expose character-based line and column positions, but the canonical IR source span unit SHOULD be bytes.

### 12.2 Match Policy

The lexicon MUST explicitly define token conflict behavior.

The default policy is:

1. Longest match wins.
2. If match lengths are equal, higher priority wins.
3. If priorities are equal, earlier terminal definition order wins.

Canonical representation:

```json
{
  "primary": "longest_match",
  "tie_breaker": "priority_then_definition_order",
  "literal_default_priority": 200,
  "regex_default_priority": 100
}
```

This policy is necessary because literal terminals and regex terminals can overlap.

Example:

```ehwaz
type = "int" | IDENT
```

For input:

```text
int
```

both `"int"` and `IDENT` may match. The IR MUST make the selected behavior portable.

### 12.3 Terminal Definitions

A terminal definition MUST have an `id`, `kind`, and matching payload.

#### 12.3.1 Regex Terminal

```json
{
  "id": "term:Json.NUMBER",
  "name": "NUMBER",
  "kind": "regex",
  "pattern": "-?(?:0|[1-9][0-9]*)(?:\\.[0-9]+)?(?:[eE][+-]?[0-9]+)?",
  "regex_dialect": "rust-regex-1",
  "flags": [],
  "priority": 100,
  "skip": false,
  "anonymous": false,
  "dfa": {
    "start_state": 1,
    "dead_state": 0,
    "class_count": 4,
    "byte_classes": [0, 1, 2, 3, ...],
    "transitions": [0, 2, 0, 0, ...],
    "accept_states": [3, 4]
  },
  "fingerprint": "sha256:..."
}
```

`dfa` is a pre-compiled deterministic finite automaton encoded as a dense
two-dimensional table indexed by state and byte equivalence class. It is
backend-neutral: any target language can interpret the table and match input
bytes without relying on a host regex engine.

#### 12.3.2 Literal Terminal

```json
{
  "id": "term:Json._lit_true",
  "name": null,
  "kind": "literal",
  "value": "true",
  "priority": 200,
  "skip": false,
  "anonymous": true,
  "fingerprint": "sha256:..."
}
```

### 12.4 Regex Dialect

Ehwaz source regexes follow the Rust `regex` crate dialect. For IR `0.1` / MVP,
the compiler builds a target-neutral DFA from each regex terminal and stores it
in the `dfa` field. The source `pattern` and `flags` are retained for
readability, diagnostics, and future backends that may choose to compile the
pattern themselves.

For IR `0.1` / MVP, the IR MUST record the regex dialect:

```json
{
  "regex_dialect": "rust-regex-1"
}
```

Backends SHOULD interpret the pre-compiled `dfa` tables rather than relying on a
target-language regex engine. This guarantees consistent matching semantics
(longest match, flag behaviour, etc.) across all targets.

Backends MUST NOT silently reinterpret regexes using incompatible target-language
regex behaviour.

### 12.5 Regex Flags

Regex flags MUST be represented explicitly. Flags are compiled into the DFA at
build time; the emitted transition table already encodes their effect.

Example source:

```ehwaz
/select/i
```

Example IR:

```json
{
  "kind": "regex",
  "pattern": "select",
  "flags": ["i"]
}
```

Reserved flags include:

| Flag | Meaning |
|---|---|
| `i` | Case-insensitive. |
| `s` | Dot matches newline. |
| `m` | Multi-line mode (`^`/`$` match line boundaries). |
| `x` | Ignore whitespace and comments in the pattern. |
| `u` | Unicode mode (default). |

### 12.5.1 DFA Dense Table Encoding

The `dfa` object stores the transition table as a flat, row-major array:

| Field | Type | Meaning |
|---|---|---|
| `start_state` | `u32` | Logical state where matching begins. |
| `dead_state` | `u32` | Sink state for transitions not explicitly stored. |
| `class_count` | `u32` | Number of byte equivalence classes. |
| `byte_classes` | `[u8]` | 256-element map from input byte to equivalence class. |
| `transitions` | `[u32]` | Flattened table: `transitions[state * class_count + class] -> target_state`. |
| `accept_states` | `[u32]` | States that accept a match ending at the current position. |

The table has `num_states * class_count` entries, where `num_states` is
`transitions.len() / class_count`. Every cell is populated; missing transitions
are set to `dead_state`. Matching proceeds by looking up the byte's class and
indexing directly into `transitions`:

```text
cls   = byte_classes[byte]
state = transitions[state * class_count + cls]
```

After consuming input, the longest match is the last position where `state` was
in `accept_states`.

### 12.5.2 Unsupported Regex Features

The following Rust-regex features are not supported in terminal regexes and MUST
be rejected by the compiler:

- Unicode word boundaries (`\b`, `\B`).
- Lookahead and lookbehind assertions.
- Backreferences.

These restrictions keep the compiled DFA finite and portable.

### 12.6 Skip Terminals

Skip terminals MUST be listed explicitly.

```json
{
  "skip": [
    "term:Json.WHITESPACE"
  ]
}
```

A terminal MAY also carry:

```json
{
  "skip": true
}
```

If both are present, they MUST agree.

### 12.7 Anonymous Literal Terminals

String literals in rule bodies MUST be promoted to explicit anonymous terminals.

Source:

```ehwaz
value = "true" | "false" | "null"
```

IR terminals:

```json
[
  {
    "id": "term:Json._lit_true",
    "kind": "literal",
    "value": "true",
    "anonymous": true
  },
  {
    "id": "term:Json._lit_false",
    "kind": "literal",
    "value": "false",
    "anonymous": true
  },
  {
    "id": "term:Json._lit_null",
    "kind": "literal",
    "value": "null",
    "anonymous": true
  }
]
```

Anonymous literal IDs SHOULD be derived from literal content.

Examples:

| Literal | Suggested ID suffix |
|---|---|
| `"true"` | `_lit_true` |
| `"+"` | `_lit_plus` |
| `"("` | `_lit_lparen` |
| `")"` | `_lit_rparen` |
| `"{"` | `_lit_lbrace` |
| `"}"` | `_lit_rbrace` |

For literals that cannot be represented cleanly, implementations SHOULD use escaped hexadecimal or a short hash.

Example:

```text
term:Json._lit_2b
term:Json._lit_keyword_a91f
```

---

## 13. Syntax IR

The `syntax` section contains normalized grammar rules.

```json
{
  "syntax": {
    "rules": []
  }
}
```

### 13.1 Rule Definition

A rule object has this shape:

```json
{
  "id": "rule:Json.value",
  "uid": "r_01J0G7M1F7C2Z7S9M8P6X4D2Q1",
  "name": "value",
  "expr": {},
  "annotations": [],
  "fingerprint": "sha256:..."
}
```

| Field | Required | Meaning |
|---|---:|---|
| `id` | Yes | Rule entity ID. |
| `uid` | No | Optional persistent UID. |
| `name` | Yes | Rule name. |
| `expr` | Yes | Normalized expression tree. |
| `annotations` | No | Attached annotations. |
| `fingerprint` | Recommended | Rule semantic hash. |

### 13.2 Expression Node Kinds

The Syntax IR MUST represent EBNF expressions using the following node kinds:

| Kind | Meaning |
|---|---|
| `empty` | Empty expression. |
| `terminal` | Terminal reference. |
| `rule` | Rule reference. |
| `sequence` | Ordered sequence. |
| `alternative` | Ordered choice. |
| `repeat` | Repetition, optional, or list-like repetition. |
| `annotation` | Annotation attached to an expression. |

### 13.3 Empty Expression

```json
{
  "id": "expr:Example.empty",
  "kind": "empty"
}
```

### 13.4 Terminal Reference

```json
{
  "id": "expr:Json.value.string",
  "kind": "terminal",
  "ref": "term:Json.STRING"
}
```

### 13.5 Rule Reference

```json
{
  "id": "expr:Json.value.object",
  "kind": "rule",
  "ref": "rule:Json.object"
}
```

### 13.6 Sequence

```json
{
  "id": "expr:Json.pair.root",
  "kind": "sequence",
  "items": [
    {
      "kind": "terminal",
      "ref": "term:Json.STRING"
    },
    {
      "kind": "terminal",
      "ref": "term:Json._lit_colon"
    },
    {
      "kind": "rule",
      "ref": "rule:Json.value"
    }
  ]
}
```

The order of `items` is semantically meaningful and MUST be preserved.

### 13.7 Alternative

```json
{
  "id": "expr:Json.value.root",
  "kind": "alternative",
  "ordered": true,
  "arms": [
    {
      "kind": "rule",
      "ref": "rule:Json.object"
    },
    {
      "kind": "rule",
      "ref": "rule:Json.array"
    }
  ]
}
```

Alternatives in Ehwaz are ordered.

The field `ordered` MUST be emitted and SHOULD be `true` for Ehwaz LL grammars.

### 13.8 Repeat

The `repeat` node represents `*`, `+`, and `?`.

```json
{
  "kind": "repeat",
  "min": 0,
  "max": null,
  "body": {}
}
```

Mapping:

| Source | IR |
|---|---|
| `x*` | `min: 0`, `max: null` |
| `x+` | `min: 1`, `max: null` |
| `x?` | `min: 0`, `max: 1` |

### 13.9 Annotation Expression

Future AST and behavior annotations MAY be represented as expression nodes.

```json
{
  "kind": "annotation",
  "name": "op",
  "args": [],
  "target": {
    "kind": "terminal",
    "ref": "term:Arith._lit_plus"
  }
}
```

For MVP, annotations MAY be parsed but ignored, except where explicitly implemented.

---

## 14. AST and CST IR

The `ast` section describes tree construction behavior.

For MVP, Ehwaz SHOULD use CST-by-default behavior.

```json
{
  "ast": {
    "mode": "cst_by_default",
    "annotations_enabled": false,
    "nodes": [],
    "events": {}
  }
}
```

### 14.1 AST Modes

| Mode | Meaning |
|---|---|
| `none` | No tree construction. |
| `cst_by_default` | Construct a concrete syntax tree from all non-skipped parse elements. |
| `ast_by_annotation` | Construct AST according to annotations. |
| `custom` | Backend/compiler-specific tree mode. |

### 14.2 AST Node Declaration

Future AST annotations MAY produce node declarations.

```json
{
  "id": "astnode:Json.Array",
  "name": "Array",
  "source_rule": "rule:Json.array",
  "fields": [
    {
      "name": "items",
      "kind": "list",
      "element": "astnode:Json.Value"
    }
  ]
}
```

### 14.3 AST/CST Events

Tree construction SHOULD be represented as parser events.

Example:

```json
{
  "events": {
    "rule:Json.array": [
      {
        "op": "start_node",
        "node": "astnode:Json.Array"
      },
      {
        "op": "finish_node"
      }
    ]
  }
}
```

Parser IR MAY inline these events into parser units.

---

## 15. Analysis IR

The `analysis` section contains computed grammar facts.

```json
{
  "analysis": {
    "grammar_class": {},
    "rules": {},
    "decisions": [],
    "diagnostics": []
  }
}
```

### 15.1 Grammar Class

```json
{
  "grammar_class": {
    "family": "LL",
    "effective_k": 1,
    "left_recursion": {
      "status": "none"
    }
  }
}
```

### 15.2 Rule Facts

Each rule MAY include nullability, FIRST sets, and FOLLOW sets.

```json
{
  "rules": {
    "rule:Json.value": {
      "nullable": false,
      "first": [
        ["term:Json._lit_lbrace"],
        ["term:Json._lit_lbracket"],
        ["term:Json.STRING"],
        ["term:Json.NUMBER"]
      ],
      "follow": []
    }
  }
}
```

For LL lookahead, FIRST and FOLLOW entries SHOULD be represented as token sequences.

For LL(1), each sequence contains one token.

For LL(k), each sequence MAY contain up to `k` tokens.

### 15.3 Decisions

A decision represents a choice point in the parser.

```json
{
  "id": "decision:Json.value.root",
  "owner": "rule:Json.value",
  "kind": "alternative",
  "lookahead_k": 1,
  "conflict": false,
  "arms": [
    {
      "expr": "expr:Json.value.alt.object",
      "lookahead": [
        ["term:Json._lit_lbrace"]
      ]
    },
    {
      "expr": "expr:Json.value.alt.array",
      "lookahead": [
        ["term:Json._lit_lbracket"]
      ]
    }
  ]
}
```

### 15.4 Decision Kinds

| Kind | Meaning |
|---|---|
| `alternative` | Choice among alternatives. |
| `optional` | Decision whether to enter an optional expression. |
| `repeat` | Decision whether to continue a repetition. |

### 15.5 Diagnostics

Diagnostics MUST be structured data, not only strings.

Example LL conflict:

```json
{
  "id": "diag:CLite.stmt.ll_conflict.0",
  "kind": "ll_conflict",
  "severity": "error",
  "decision": "decision:CLite.stmt.root",
  "lookahead_k": 1,
  "conflicting_arms": [
    "expr:CLite.stmt.var_decl",
    "expr:CLite.stmt.expr_stmt"
  ],
  "witness": [
    "term:CLite.IDENT"
  ],
  "message": "Both alternatives can start with IDENT.",
  "suggestions": [
    {
      "kind": "increase_lookahead",
      "to_k": 2
    },
    {
      "kind": "left_factor",
      "rule": "rule:CLite.stmt"
    }
  ]
}
```

### 15.6 Diagnostic Severities

| Severity | Meaning |
|---|---|
| `error` | Generation cannot continue. |
| `warning` | Generation can continue but behavior may be undesirable. |
| `info` | Informational message. |
| `hint` | Optional improvement suggestion. |

### 15.7 Required Analysis Diagnostics

Analyzers SHOULD report:

- direct left recursion
- indirect left recursion
- LL conflicts
- unreachable rules
- unused terminals
- undefined symbols
- duplicate definitions
- lexer ambiguity
- empty repetition hazards

---

## 16. Executable Parser IR

The `parser` section contains a target-neutral parser plan.

```json
{
  "parser": {
    "strategy": {
      "family": "recursive_descent",
      "lookahead_k": 1
    },
    "units": []
  }
}
```

### 16.1 Parser Strategy

For Ehwaz `0.1`, the default parser strategy is recursive descent.

```json
{
  "family": "recursive_descent",
  "lookahead_k": 1
}
```

### 16.2 Parser Unit

Each rule SHOULD lower to one parser unit.

```json
{
  "id": "parsefn:Json.value",
  "rule": "rule:Json.value",
  "body": {},
  "fingerprint": "sha256:..."
}
```

### 16.3 Parser Operations

Parser operation objects MUST include an `op` field.

The following operation names are reserved:

| Operation | Meaning |
|---|---|
| `expect` | Consume a required terminal. |
| `call` | Parse another rule. |
| `choice` | Select one branch using lookahead. |
| `optional` | Conditionally parse a branch. |
| `repeat` | Repeatedly parse while lookahead matches. |
| `error` | Emit a parse error. |
| `recover` | Perform error recovery. Future feature. |
| `start_node` | Begin AST/CST node. |
| `finish_node` | Finish AST/CST node. |
| `emit_token` | Attach a token to the tree. |
| `drop_token` | Consume token without attaching it. |
| `mark` | Save parser position. |
| `commit` | Commit parser position. |
| `rollback` | Restore parser position. |

For predictive LL parsing, `mark`, `commit`, and `rollback` SHOULD NOT be required.

### 16.4 `expect`

```json
{
  "op": "expect",
  "terminal": "term:Json.STRING"
}
```

### 16.5 `call`

```json
{
  "op": "call",
  "rule": "rule:Json.object"
}
```

### 16.6 `choice`

```json
{
  "op": "choice",
  "decision": "decision:Json.value.root",
  "arms": [
    {
      "when": [
        ["term:Json._lit_lbrace"]
      ],
      "do": [
        {
          "op": "call",
          "rule": "rule:Json.object"
        }
      ]
    },
    {
      "when": [
        ["term:Json.STRING"]
      ],
      "do": [
        {
          "op": "expect",
          "terminal": "term:Json.STRING"
        }
      ]
    }
  ],
  "otherwise": {
    "op": "error",
    "expected": [
      "term:Json._lit_lbrace",
      "term:Json.STRING"
    ]
  }
}
```

### 16.7 `optional`

```json
{
  "op": "optional",
  "decision": "decision:Json.array.items.optional",
  "when": [
    ["term:Json.STRING"],
    ["term:Json.NUMBER"]
  ],
  "do": []
}
```

### 16.8 `repeat`

```json
{
  "op": "repeat",
  "decision": "decision:Json.array.more_values",
  "min": 0,
  "max": null,
  "while": [
    ["term:Json._lit_comma"]
  ],
  "do": []
}
```

### 16.9 `error`

```json
{
  "op": "error",
  "expected": [
    "term:Json.STRING",
    "term:Json.NUMBER"
  ],
  "message": "Expected JSON value."
}
```

### 16.10 Tree Operations

```json
[
  {
    "op": "start_node",
    "node": "astnode:Json.Array"
  },
  {
    "op": "emit_token",
    "terminal": "term:Json.STRING"
  },
  {
    "op": "finish_node"
  }
]
```

---

## 17. Dependency Graph

The `dependencies` section records entity dependencies.

```json
{
  "dependencies": {
    "rule:Json.value": [
      "rule:Json.object",
      "rule:Json.array",
      "term:Json.STRING",
      "term:Json.NUMBER",
      "term:Json._lit_true",
      "term:Json._lit_false",
      "term:Json._lit_null"
    ],
    "parsefn:Json.value": [
      "rule:Json.value",
      "decision:Json.value.root"
    ],
    "lexer:Json.default": [
      "term:Json.STRING",
      "term:Json.NUMBER",
      "term:Json.WHITESPACE"
    ]
  }
}
```

### 17.1 Dependency Requirements

The IR SHOULD include dependencies for:

- rule references
- terminal references
- parser units to rules
- parser units to decisions
- decisions to analysis facts
- lexer plans to terminals
- AST events to AST node declarations
- generated regions to parser units

### 17.2 Invalidation

Patch generation SHOULD use the dependency graph to determine which entities require regeneration.

Conservative invalidation is allowed.

For MVP, if a rule changes, the compiler MAY regenerate:

- the changed rule's parser unit
- affected decisions
- callers whose lookahead depends on the changed rule

---

## 18. Fingerprints

The `fingerprints` section maps entity IDs to content hashes.

```json
{
  "fingerprints": {
    "term:Json.NUMBER": "sha256:...",
    "rule:Json.value": "sha256:...",
    "decision:Json.value.root": "sha256:...",
    "parsefn:Json.value": "sha256:...",
    "lexer:Json.default": "sha256:...",
    "grammar:Json": "sha256:..."
  }
}
```

### 18.1 Hash Algorithm

The default hash algorithm SHOULD be SHA-256.

Fingerprints SHOULD use this textual format:

```text
sha256:<hex-digest>
```

### 18.2 Semantic Fingerprinting

Semantic fingerprints MUST ignore:

- comments
- whitespace
- formatting
- source span changes
- ASI artifacts that do not alter semantics

Semantic fingerprints MUST include:

- symbol identity
- terminal definitions
- literal values
- regex patterns and flags
- skip status
- normalized expression structure
- referenced symbols
- parser decisions
- AST/CST behavior where applicable

### 18.3 Merkle-Style Hashing

Implementations SHOULD use Merkle-style fingerprints.

Example:

```text
terminal hash = hash(kind + value/pattern + flags + priority + skip)
rule hash = hash(rule name + normalized expression)
decision hash = hash(owner + lookahead + arms)
parsefn hash = hash(parser operation tree)
grammar hash = hash(import hashes + symbol hashes + rule hashes + lexicon hash)
```

---

## 19. Patch IR

Patch IR is a separate artifact from Parser IR.

Patch IR describes changes between two IR documents or between two generated outputs.

```json
{
  "patch_schema": "ehwaz.patch/0.1",
  "from_ir": "sha256:old...",
  "to_ir": "sha256:new...",
  "ops": []
}
```

### 19.1 Entity Patch Operations

```json
{
  "op": "replace_entity",
  "entity": "rule:Json.value",
  "old_hash": "sha256:...",
  "new_hash": "sha256:..."
}
```

Reserved entity patch operations:

| Operation | Meaning |
|---|---|
| `add_entity` | Add a new IR entity. |
| `remove_entity` | Remove an IR entity. |
| `replace_entity` | Replace an existing IR entity. |
| `rename_entity` | Rename an entity while preserving UID. |
| `update_dependency` | Update dependency graph edges. |

### 19.2 Generated Code Patch Operations

Generated code patching SHOULD operate on generated regions owned by IR entities.

```json
{
  "op": "replace_generated_region",
  "file": "src/parser.rs",
  "owner": "parsefn:Json.value",
  "old_region_hash": "sha256:...",
  "new_region_hash": "sha256:...",
  "new_content_ref": "blob:sha256:..."
}
```

Reserved generated patch operations:

| Operation | Meaning |
|---|---|
| `add_generated_region` | Add a generated code region. |
| `remove_generated_region` | Remove a generated code region. |
| `replace_generated_region` | Replace one generated code region. |
| `replace_file` | Replace an entire generated file. |

### 19.3 Patch Safety

A patch applier MUST verify that the current generated region hash matches `old_region_hash` before replacing it.

If the hash does not match, the patch applier MUST fail or request a full regeneration.

---

## 20. Generation Manifest

The generation manifest is separate from the Parser IR.

It maps IR entities to generated files and generated regions.

```json
{
  "manifest_schema": "ehwaz.genmanifest/0.1",
  "ir_hash": "sha256:...",
  "target": {
    "language": "rust",
    "backend_version": "0.1.0"
  },
  "generated_files": [
    {
      "path": "src/parser.rs",
      "regions": [
        {
          "owner": "parsefn:Json.value",
          "start_marker": "// <ehwaz:parsefn:Json.value>",
          "end_marker": "// </ehwaz:parsefn:Json.value>",
          "content_hash": "sha256:..."
        }
      ]
    }
  ]
}
```

### 20.1 Region Markers

Backends SHOULD emit stable markers around patchable generated regions.

Example Rust markers:

```rust
// <ehwaz:parsefn:Arith.expr>
// generated code
// </ehwaz:parsefn:Arith.expr>
```

Example Kotlin markers:

```kotlin
// <ehwaz:parsefn:Arith.expr>
// generated code
// </ehwaz:parsefn:Arith.expr>
```

Example Python markers:

```python
# <ehwaz:parsefn:Arith.expr>
# generated code
# </ehwaz:parsefn:Arith.expr>
```

### 20.2 Ownership

Each patchable generated region MUST have exactly one owner entity.

Parser functions SHOULD be owned by `parsefn:` entities.

Token definitions MAY be owned by `lexer:` or `term:` entities depending on backend design.

---

## 21. Patch Granularity

The recommended MVP patch granularity is rule-level parser unit replacement.

| Changed entity | Recommended invalidation |
|---|---|
| Rule body | Rule parser unit, affected decisions, possibly dependent callers. |
| Terminal regex | Lexer, token definitions, affected decisions. |
| Literal value | Lexer, token definitions, affected decisions. |
| `%skip` directive | Lexer/skipper and possibly parser token-consumption logic. |
| `%start` directive | Entry point only. |
| Import | Imported symbols and all dependents. |
| AST annotation | AST definitions and affected parser units. |
| Error recovery directive | Affected parser units. |

Implementations MAY use coarser invalidation.

Implementations SHOULD NOT use finer-grained patching until expression-node IDs are stable enough.

---

## 22. Backend Requirements

Backends MUST consume Executable Parser IR, not raw `.ehwaz` source.

Backends SHOULD NOT duplicate grammar analysis logic.

### 22.1 Rust Backend

A Rust backend SHOULD generate:

- token enum or token struct hierarchy
- lexer
- parser struct
- parser methods for parser units
- CST/AST structures
- diagnostics

### 22.2 Kotlin Backend

A Kotlin backend SHOULD generate:

- token enum, sealed hierarchy, or data classes
- lexer
- parser class
- CST/AST classes
- diagnostics

### 22.3 Python Backend

A Python backend SHOULD generate:

- token dataclasses or named tuples
- lexer
- parser class
- CST/AST dataclasses
- diagnostics

### 22.4 Backend Equivalence

Given the same IR, all compliant backends SHOULD implement equivalent parse behavior.

---

## 23. Minimal MVP IR Profile

An MVP implementation SHOULD support the following top-level sections:

```json
{
  "ir_schema": "ehwaz.ir/0.1",
  "producer": {},
  "versions": {},
  "grammar": {},
  "imports": [],
  "symbols": {},
  "lexicon": {},
  "syntax": {},
  "ast": {
    "mode": "cst_by_default"
  },
  "analysis": {
    "grammar_class": {},
    "rules": {},
    "decisions": [],
    "diagnostics": []
  },
  "parser": {
    "strategy": {},
    "units": []
  },
  "dependencies": {},
  "fingerprints": {}
}
```

The MVP MUST support:

1. explicit named terminals
2. explicit anonymous literal terminals
3. regex terminals using `rust-regex-1`
4. skip terminals
5. deterministic lexer priority policy
6. normalized EBNF expression trees
7. rule-level parser units
8. LL analysis metadata
9. structured diagnostics
10. entity fingerprints
11. dependency graph
12. generation manifest for patching

---

<details>
<summary>24. Example: Compact Arithmetic IR</summary>

Source grammar:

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

Example compact IR:

```json
{
  "ir_schema": "ehwaz.ir/0.1",
  "producer": {
    "name": "ehwazc",
    "version": "0.1.0"
  },
  "versions": {
    "grammar_version": 1,
    "ir_schema_version": "0.1",
    "compiler_version": "0.1.0",
    "std_version": "0.1"
  },
  "grammar": {
    "id": "grammar:Arith",
    "name": "Arith",
    "version": 1,
    "start_rule": "rule:Arith.expr",
    "type": {
      "family": "LL",
      "requested_k": null,
      "auto_k": true,
      "max_k": 4
    }
  },
  "imports": [
    {
      "source": "std.NUMBER",
      "resolved_as": "term:Arith.NUMBER",
      "kind": "symbol",
      "provider": {
        "package": "std",
        "version": "0.1",
        "symbol": "NUMBER",
        "fingerprint": "sha256:..."
      }
    },
    {
      "source": "std.WHITESPACE",
      "resolved_as": "term:Arith.WHITESPACE",
      "kind": "symbol",
      "provider": {
        "package": "std",
        "version": "0.1",
        "symbol": "WHITESPACE",
        "fingerprint": "sha256:..."
      }
    }
  ],
  "symbols": {
    "term:Arith.NUMBER": {
      "kind": "terminal",
      "name": "NUMBER",
      "origin": {
        "kind": "import",
        "from": "std.NUMBER"
      }
    },
    "term:Arith.WHITESPACE": {
      "kind": "terminal",
      "name": "WHITESPACE",
      "origin": {
        "kind": "import",
        "from": "std.WHITESPACE"
      }
    },
    "rule:Arith.expr": {
      "kind": "rule",
      "name": "expr",
      "origin": {
        "kind": "local"
      }
    },
    "rule:Arith.term": {
      "kind": "rule",
      "name": "term",
      "origin": {
        "kind": "local"
      }
    },
    "rule:Arith.factor": {
      "kind": "rule",
      "name": "factor",
      "origin": {
        "kind": "local"
      }
    }
  },
  "lexicon": {
    "unicode": {
      "encoding": "utf-8",
      "span_unit": "byte",
      "line_column_policy": "computed"
    },
    "match_policy": {
      "primary": "longest_match",
      "tie_breaker": "priority_then_definition_order",
      "literal_default_priority": 200,
      "regex_default_priority": 100
    },
    "terminals": [
      {
        "id": "term:Arith.NUMBER",
        "name": "NUMBER",
        "kind": "regex",
        "pattern": "-?(?:0|[1-9][0-9]*)(?:\\.[0-9]+)?(?:[eE][+-]?[0-9]+)?",
        "regex_dialect": "rust-regex-1",
        "flags": [],
        "priority": 100,
        "skip": false,
        "anonymous": false,
        "dfa": { "start_state": 1, "dead_state": 0, "class_count": 0, "byte_classes": [], "transitions": [], "accept_states": [3] },
        "fingerprint": "sha256:..."
      },
      {
        "id": "term:Arith.WHITESPACE",
        "name": "WHITESPACE",
        "kind": "regex",
        "pattern": "[ \\t\\n\\r]+",
        "regex_dialect": "rust-regex-1",
        "flags": [],
        "priority": 100,
        "skip": true,
        "anonymous": false,
        "dfa": { "start_state": 1, "dead_state": 0, "class_count": 0, "byte_classes": [], "transitions": [], "accept_states": [2] },
        "fingerprint": "sha256:..."
      },
      {
        "id": "term:Arith._lit_plus",
        "name": null,
        "kind": "literal",
        "value": "+",
        "priority": 200,
        "skip": false,
        "anonymous": true,
        "fingerprint": "sha256:..."
      },
      {
        "id": "term:Arith._lit_minus",
        "name": null,
        "kind": "literal",
        "value": "-",
        "priority": 200,
        "skip": false,
        "anonymous": true,
        "fingerprint": "sha256:..."
      },
      {
        "id": "term:Arith._lit_star",
        "name": null,
        "kind": "literal",
        "value": "*",
        "priority": 200,
        "skip": false,
        "anonymous": true,
        "fingerprint": "sha256:..."
      },
      {
        "id": "term:Arith._lit_slash",
        "name": null,
        "kind": "literal",
        "value": "/",
        "priority": 200,
        "skip": false,
        "anonymous": true,
        "fingerprint": "sha256:..."
      },
      {
        "id": "term:Arith._lit_lparen",
        "name": null,
        "kind": "literal",
        "value": "(",
        "priority": 200,
        "skip": false,
        "anonymous": true,
        "fingerprint": "sha256:..."
      },
      {
        "id": "term:Arith._lit_rparen",
        "name": null,
        "kind": "literal",
        "value": ")",
        "priority": 200,
        "skip": false,
        "anonymous": true,
        "fingerprint": "sha256:..."
      }
    ],
    "skip": [
      "term:Arith.WHITESPACE"
    ]
  },
  "syntax": {
    "rules": [
      {
        "id": "rule:Arith.expr",
        "name": "expr",
        "expr": {
          "id": "expr:Arith.expr.root",
          "kind": "sequence",
          "items": [
            {
              "id": "expr:Arith.expr.term",
              "kind": "rule",
              "ref": "rule:Arith.term"
            },
            {
              "id": "expr:Arith.expr.tail",
              "kind": "repeat",
              "min": 0,
              "max": null,
              "body": {
                "id": "expr:Arith.expr.tail.seq",
                "kind": "sequence",
                "items": [
                  {
                    "id": "expr:Arith.expr.op",
                    "kind": "alternative",
                    "ordered": true,
                    "arms": [
                      {
                        "kind": "terminal",
                        "ref": "term:Arith._lit_plus"
                      },
                      {
                        "kind": "terminal",
                        "ref": "term:Arith._lit_minus"
                      }
                    ]
                  },
                  {
                    "kind": "rule",
                    "ref": "rule:Arith.term"
                  }
                ]
              }
            }
          ]
        },
        "fingerprint": "sha256:..."
      },
      {
        "id": "rule:Arith.term",
        "name": "term",
        "expr": {
          "id": "expr:Arith.term.root",
          "kind": "sequence",
          "items": [
            {
              "kind": "rule",
              "ref": "rule:Arith.factor"
            },
            {
              "kind": "repeat",
              "min": 0,
              "max": null,
              "body": {
                "kind": "sequence",
                "items": [
                  {
                    "kind": "alternative",
                    "ordered": true,
                    "arms": [
                      {
                        "kind": "terminal",
                        "ref": "term:Arith._lit_star"
                      },
                      {
                        "kind": "terminal",
                        "ref": "term:Arith._lit_slash"
                      }
                    ]
                  },
                  {
                    "kind": "rule",
                    "ref": "rule:Arith.factor"
                  }
                ]
              }
            }
          ]
        },
        "fingerprint": "sha256:..."
      },
      {
        "id": "rule:Arith.factor",
        "name": "factor",
        "expr": {
          "id": "expr:Arith.factor.root",
          "kind": "alternative",
          "ordered": true,
          "arms": [
            {
              "kind": "terminal",
              "ref": "term:Arith.NUMBER"
            },
            {
              "kind": "sequence",
              "items": [
                {
                  "kind": "terminal",
                  "ref": "term:Arith._lit_lparen"
                },
                {
                  "kind": "rule",
                  "ref": "rule:Arith.expr"
                },
                {
                  "kind": "terminal",
                  "ref": "term:Arith._lit_rparen"
                }
              ]
            }
          ]
        },
        "fingerprint": "sha256:..."
      }
    ]
  },
  "ast": {
    "mode": "cst_by_default",
    "annotations_enabled": false,
    "nodes": [],
    "events": {}
  },
  "analysis": {
    "grammar_class": {
      "family": "LL",
      "effective_k": 1,
      "left_recursion": {
        "status": "none"
      }
    },
    "rules": {},
    "decisions": [],
    "diagnostics": []
  },
  "parser": {
    "strategy": {
      "family": "recursive_descent",
      "lookahead_k": 1
    },
    "units": []
  },
  "dependencies": {
    "rule:Arith.expr": [
      "rule:Arith.term",
      "term:Arith._lit_plus",
      "term:Arith._lit_minus"
    ],
    "rule:Arith.term": [
      "rule:Arith.factor",
      "term:Arith._lit_star",
      "term:Arith._lit_slash"
    ],
    "rule:Arith.factor": [
      "term:Arith.NUMBER",
      "term:Arith._lit_lparen",
      "rule:Arith.expr",
      "term:Arith._lit_rparen"
    ]
  },
  "fingerprints": {
    "grammar:Arith": "sha256:...",
    "rule:Arith.expr": "sha256:...",
    "rule:Arith.term": "sha256:...",
    "rule:Arith.factor": "sha256:...",
    "lexer:Arith.default": "sha256:..."
  }
}
```

</details>

---

<details>
<summary>25. Example: Parser Unit for JSON Value</summary>

Given this source:

```ehwaz
value = object
      | array
      | STRING
      | NUMBER
      | "true"
      | "false"
      | "null"
```

An executable parser unit MAY look like:

```json
{
  "id": "parsefn:Json.value",
  "rule": "rule:Json.value",
  "body": {
    "op": "choice",
    "decision": "decision:Json.value.root",
    "arms": [
      {
        "when": [
          ["term:Json._lit_lbrace"]
        ],
        "do": [
          {
            "op": "call",
            "rule": "rule:Json.object"
          }
        ]
      },
      {
        "when": [
          ["term:Json._lit_lbracket"]
        ],
        "do": [
          {
            "op": "call",
            "rule": "rule:Json.array"
          }
        ]
      },
      {
        "when": [
          ["term:Json.STRING"]
        ],
        "do": [
          {
            "op": "expect",
            "terminal": "term:Json.STRING"
          }
        ]
      },
      {
        "when": [
          ["term:Json.NUMBER"]
        ],
        "do": [
          {
            "op": "expect",
            "terminal": "term:Json.NUMBER"
          }
        ]
      },
      {
        "when": [
          ["term:Json._lit_true"]
        ],
        "do": [
          {
            "op": "expect",
            "terminal": "term:Json._lit_true"
          }
        ]
      },
      {
        "when": [
          ["term:Json._lit_false"]
        ],
        "do": [
          {
            "op": "expect",
            "terminal": "term:Json._lit_false"
          }
        ]
      },
      {
        "when": [
          ["term:Json._lit_null"]
        ],
        "do": [
          {
            "op": "expect",
            "terminal": "term:Json._lit_null"
          }
        ]
      }
    ],
    "otherwise": {
      "op": "error",
      "expected": [
        "term:Json._lit_lbrace",
        "term:Json._lit_lbracket",
        "term:Json.STRING",
        "term:Json.NUMBER",
        "term:Json._lit_true",
        "term:Json._lit_false",
        "term:Json._lit_null"
      ],
      "message": "Expected JSON value."
    }
  },
  "fingerprint": "sha256:..."
}
```

</details>

---

## 26. Conformance

An implementation conforms to Ehwaz Parser IR `0.1` if it:

1. Emits valid top-level IR with `ir_schema: "ehwaz.ir/0.1"`.
2. Resolves imports before emitting Canonical Grammar IR.
3. Represents all string literals as explicit terminal entities.
4. Emits deterministic terminal and rule IDs.
5. Emits a normalized Syntax IR expression tree.
6. Emits explicit lexer match policy.
7. Preserves Rust-regex-compatible regex semantics.
8. Emits structured diagnostics.
9. Emits parser units in target-neutral Executable Parser IR.
10. Emits fingerprints for patch-relevant entities.
11. Emits a dependency graph sufficient for conservative invalidation.
12. Emits or can emit a generation manifest for patching generated code.

---

## 27. Non-Goals for Version 0.1

The following are not required in IR `0.1`:

- LR parser generation
- Pratt parser lowering
- full AST annotation semantics
- advanced error recovery
- expression-node-level patching
- binary canonical serialization
- rename-tolerant UIDs
- cross-package grammar linking beyond simple imports

These features MAY be added in later revisions.

---

## 28. Reserved Future Extensions

The following fields and concepts are reserved for future use:

- `parser.strategy.family: "lr"`
- `parser.strategy.family: "pratt"`
- precedence and associativity metadata
- `%sync` error recovery metadata
- `%type LL(k=N)` explicit lookahead control
- parametric rules
- regex automata serialization
- target-specific backend hints
- incremental analysis caches
- persistent UID lock files

Future extensions SHOULD preserve the separation between:

- Grammar semantics
- Parser analysis
- Executable parser plan
- Generated code manifest
- Patch operations
