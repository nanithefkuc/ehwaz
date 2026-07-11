# IR Specification

The Ehwaz Intermediate Representation (IR) is the central data structure that flows through the compiler pipeline. It is a single `IrDocument` that is progressively enriched by each stage: the canonicalizer populates the base structure, the analyzer adds analysis data, and the lowerer adds executable parser operations.

## Serialization

The IR is serialized as JSON in `ir.json`. The canonical IR types define `#[derive(Serialize, Deserialize)]` and are the single source of truth for the IR structure.

## Top-Level Structure

```json
{
  "ir_schema": "ehwaz-ir-v1",
  "producer": { "name": "ehwazc", "version": "0.1.0" },
  "versions": { ... },
  "grammar": { ... },
  "imports": [ ... ],
  "symbols": [ ... ],
  "lexicon": { ... },
  "syntax": { "rules": [ ... ] },
  "ast": { ... },
  "analysis": { ... },
  "parser": { ... },
  "dependencies": { ... },
  "fingerprints": { ... }
}
```

## Section: `versions`

Version tracking for the grammar and compiler.

| Field | Type | Description |
|-------|------|-------------|
| `grammar_version` | `u32` | Version from `%version` directive (default 0) |
| `ir_schema_version` | `String` | IR schema version |
| `compiler_version` | `String` | Compiler version from `CARGO_PKG_VERSION` |
| `std_version` | `String` | Built-in std library version |

## Section: `grammar`

Grammar-level metadata.

| Field | Type | Description |
|-------|------|-------------|
| `id` | `String` | Grammar ID, e.g. `"grammar:Arith"` |
| `uid` | `String?` | Optimistic unique ID |
| `name` | `String` | Grammar name from `%grammar` |
| `version` | `u32` | Version from `%version` |
| `package_name` | `String` | Package name derived from grammar name |
| `start_rule` | `String?` | Start rule ID from `%start` |
| `parser_type` | `ParserType` | Parser type configuration |
| `source` | `SourceInfo` | Source file info |

### `ParserType`

| Field | Type | Description |
|-------|------|-------------|
| `family` | `String` | `"LL"` |
| `requested_k` | `u32` | k from `%type LL(k)` |
| `auto_k` | `bool` | Whether auto-k bumping is enabled |
| `max_k` | `u32` | Maximum k for auto-bumping |

### `SourceInfo`

| Field | Type | Description |
|-------|------|-------------|
| `root_file` | `String` | Canonical path to input file |
| `source_hash` | `String` | SHA-256 of source text |

## Section: `imports`

Resolved imports. Each import has:

| Field | Type | Description |
|-------|------|-------------|
| `source` | `String` | Original import syntax |
| `resolved_as` | `String` | Resolved symbol or file name |
| `kind` | `String` | `"std"` or `"file"` |
| `provider` | `ImportProvider?` | Provider info for std imports |
| `resolved_file` | `String?` | Resolved path for file imports |
| `fingerprint` | `String` | SHA-256 fingerprint |

## Section: `symbols`

Flat list of all symbols (terminals and rules) declared in the grammar.

```json
{
  "kind": "terminal",
  "name": "NUMBER",
  "origin": {
    "kind": "import",
    "file": "/path/to/grammar.ehwaz",
    "span": { "start_byte": 42, "end_byte": 60 },
    "from": "std"
  }
}
```

## Section: `lexicon`

Terminal definitions and lexer configuration.

### `Lexicon`

| Field | Type | Description |
|-------|------|-------------|
| `unicode` | `UnicodePolicy` | Unicode handling policy |
| `match_policy` | `MatchPolicy` | Token matching policy |
| `terminals` | `[TerminalDef]` | All terminal definitions |
| `skip` | `[String]` | Terminal names marked as skip |

### `MatchPolicy`

| Field | Type | Default | Description |
|-------|------|---------|-------------|
| `primary` | `String` | `"longest_match"` | Match strategy |
| `tie_breaker` | `String` | `"priority"` | Tie-breaking strategy |
| `regex_default_priority` | `u32` | `0` | Default priority for regex terminals |
| `literal_default_priority` | `u32` | `1` | Default priority for literal terminals |

### `TerminalDef`

| Field | Type | Description |
|-------|------|-------------|
| `id` | `String` | e.g. `"terminal:Arith.NUMBER"` |
| `uid` | `String?` | Optimistic unique ID |
| `name` | `String` | Terminal name |
| `kind` | `String` | `"regex"`, `"literal"`, or `"std"` |
| `value` | `String?` | Literal value for literal terminals |
| `pattern` | `String?` | Regex pattern for regex terminals |
| `regex_dialect` | `String?` | `"rust"` |
| `flags` | `[String]` | Regex flags (`i`, `s`) |
| `priority` | `u32` | Priority for tie-breaking |
| `skip` | `bool` | Whether terminal is skipped |
| `anonymous` | `bool` | Whether terminal is anonymous (inline string literal) |
| `trivia` | `bool` | Whether terminal is trivia |
| `dfa` | `Dfa?` | Compiled DFA (for regex terminals) |
| `fingerprint` | `String` | SHA-256 fingerprint |

### `Dfa`

The compiled DFA for a regex terminal.

| Field | Type | Description |
|-------|------|-------------|
| `start_state` | `u32` | Initial state index |
| `dead_state` | `u32` | Dead state index |
| `class_count` | `u32` | Number of byte equivalence classes |
| `byte_classes` | `[u8; 256]` | Byte → class mapping |
| `transitions` | `[u32]` | Flat transition table: `state * class_count + class` |
| `accept_states` | `[u32]` | All accepting state indices |
| `accept_table` | `[u32]` | Terminal index for each state (0 = non-accepting) |

## Section: `syntax`

Rule definitions.

### `RuleDef`

| Field | Type | Description |
|-------|------|-------------|
| `id` | `String` | e.g. `"rule:Arith.expr"` |
| `uid` | `String?` | Optimistic unique ID |
| `name` | `String` | Rule name |
| `expr` | `Expr` | Root expression |
| `annotations` | `[Annotation]` | Per-rule annotation data |
| `fingerprint` | `String` | SHA-256 fingerprint |
| `expect_message` | `String?` | Custom error message from `@expect` |

### `Expr`

Expression nodes form a tree within each rule.

| Field | Type | Description |
|-------|------|-------------|
| `id` | `String` | e.g. `"expr:Arith.expr.alt1"` |
| `uid` | `String?` | Optimistic unique ID |
| `kind` | `String` | `"empty"`, `"terminal"`, `"rule"`, `"sequence"`, `"alternative"`, `"repeat"`, `"annotation"` |
| `ref_id` | `String?` | For `terminal` and `rule`: the referenced symbol ID |
| `items` | `[Expr]` | For `sequence`: ordered children |
| `arms` | `[Expr]` | For `alternative`: unordered arms |
| `ordered` | `bool` | For `alternative`: whether arms are ordered |
| `min` | `u32` | For `repeat`: minimum repetitions |
| `max` | `u32?` | For `repeat`: maximum repetitions (None = unbounded) |
| `body` | `Expr?` | For `repeat` and `annotation`: child expression |
| `annotation` | `ExprAnnotation?` | For `annotation`: annotation metadata |

### `ExprAnnotation`

| Field | Type | Description |
|-------|------|-------------|
| `name` | `String` | Annotation name: `"label"`, `"op"`, `"inline"`, `"list"`, `"node"`, `"field"`, `"expect"`, `"pratt"` |
| `args` | `[String]` | Annotation arguments |

## Section: `ast`

AST node, field, and event declarations.

### `Ast`

| Field | Type | Description |
|-------|------|-------------|
| `mode` | `String` | `"cst"` (CST-first) or `"ast"` (AST-first) |
| `annotations_enabled` | `bool` | Whether annotations are processed |
| `nodes` | `[AstNode]` | AST node type declarations |
| `events` | `[AstEvent]` | AST construction events |
| `op_groups` | `[OpGroup]` | Operator group declarations with binding power and associativity |
| `inlined_rules` | `[String]` | Rules marked with `@inline` |
| `lists` | `[AstList]` | List pattern declarations |
| `pratt_rules` | `[String]` | Rules marked with `@pratt` (lowered as Pratt parsers) |

### `AstNode`

| Field | Type | Description |
|-------|------|-------------|
| `id` | `String` | Node ID |
| `name` | `String` | Node type name (e.g. `"ExprNode"`) |
| `source_rule` | `String` | Rule ID this node derives from |
| `fields` | `[AstField]` | Field declarations |

### `AstField`

| Field | Type | Description |
|-------|------|-------------|
| `name` | `String` | Field name |
| `kind` | `String` | `"token"`, `"node"`, `"repeated"`, `"optional"` |
| `element` | `String` | Element type name |
| `from` | `String?` | Source expression ID |

### `AstList`

| Field | Type | Description |
|-------|------|-------------|
| `target_rule` | `String` | Rule ID |
| `separator` | `String` | Separator token |
| `allow_trailing` | `bool` | Whether trailing separator is allowed |

### `OpGroup`

| Field | Type | Description |
|-------|------|-------------|
| `id` | `String` | Stable group identity used by operator resolution (for example `"op-group:Expr.infix.1"`) |
| `name` | `String` | Display name; repeated fixity names such as `"infix"` are allowed |
| `mappings` | `{String: OpMapping}` | Token spelling → operator mapping |
| `binding_power` | `u32` | Group-level default binding power (0 if unset) |
| `associativity` | `String` | Group-level default: `"left"`, `"right"`, `"none"` |
| `fixity` | `String` | `"infix"`, `"prefix"`, or `"postfix"` |

### `OpMapping`

| Field | Type | Description |
|-------|------|-------------|
| `op_name` | `String` | Operator variant name (e.g. `"Add"`) |
| `binding_power` | `u32?` | Per-operator override (None = inherit group default) |
| `associativity` | `String?` | Per-operator override (None = inherit group default) |

### `AstEvent`

| Field | Type | Description |
|-------|------|-------------|
| `op` | `String` | `"enter"`, `"exit"`, `"token"` |
| `node` | `String?` | Node ID for enter/exit |
| `terminal` | `String?` | Terminal name for token events |

## Section: `analysis`

Analysis results populated by the analyzer.

### `Analysis`

| Field | Type | Description |
|-------|------|-------------|
| `grammar_class` | `GrammarClass` | Overall grammar classification |
| `rules` | `{String: RuleAnalysis}` | Per-rule analysis results |
| `decisions` | `[Decision]` | All parser decisions |
| `diagnostics` | `[Diagnostic]` | All diagnostics |

### `GrammarClass`

| Field | Type | Description |
|-------|------|-------------|
| `family` | `String` | `"LL"` |
| `effective_k` | `u32` | Actual lookahead used (may be auto-bumped) |
| `left_recursion` | `LeftRecursionStatus` | Left recursion info |

### `LeftRecursionStatus`

| Field | Type | Description |
|-------|------|-------------|
| `status` | `String` | `"none"` or `"detected"` |

### `RuleAnalysis`

| Field | Type | Description |
|-------|------|-------------|
| `nullable` | `bool` | Whether the rule can derive ε |
| `first` | `[String]` | FIRST set (terminal IDs) |
| `follow` | `[String]` | FOLLOW set (terminal IDs) |

### `Decision`

| Field | Type | Description |
|-------|------|-------------|
| `id` | `String` | Decision ID |
| `uid` | `String?` | Optimistic unique ID |
| `owner` | `String` | Rule ID containing this decision |
| `expr` | `String?` | Expression ID |
| `kind` | `String` | `"alternative"` or `"repeat"` |
| `lookahead_k` | `u32` | Lookahead depth used for this decision |
| `conflict` | `bool` | Whether a conflict was detected |
| `arms` | `[DecisionArm]` | Decision arms with lookahead sets |

### `DecisionArm`

| Field | Type | Description |
|-------|------|-------------|
| `expr` | `String` | Expression ID for this arm |
| `lookahead` | `[[String]]` | LL(k) lookahead set (sequences of terminal IDs) |

### `Diagnostic`

| Field | Type | Description |
|-------|------|-------------|
| `id` | `String` | Diagnostic ID |
| `uid` | `String?` | Optimistic unique ID |
| `kind` | `String` | `"ll_conflict"`, `"left_recursion"`, `"unused_terminal"` |
| `severity` | `String` | `"error"` or `"warning"` |
| `decision` | `String?` | Related decision ID |
| `lookahead_k` | `u32?` | Lookahead depth for conflict diagnostics |
| `conflicting_arms` | `[String]` | Conflicting arm expression IDs |
| `witness` | `[String]` | Witness tokens for the conflict |
| `message` | `String` | Human-readable diagnostic message |
| `suggestions` | `[Suggestion]` | Suggested fixes |

### `Suggestion`

| Field | Type | Description |
|-------|------|-------------|
| `kind` | `String` | `"left_factor"`, `"increase_lookahead"`, `"rewrite_right_recursive"`, `"use_precedence_nesting"` |
| `to_k` | `u32?` | Suggested k for `increase_lookahead` |
| `rule` | `String?` | Related rule ID |

## Section: `parser`

Executable parser operations populated by the lowerer.

### `ParserSection`

| Field | Type | Description |
|-------|------|-------------|
| `uid` | `String?` | Optimistic unique ID |
| `strategy` | `ParserStrategy` | Parser strategy info |
| `units` | `[ParserUnit]` | Per-rule parse function bodies |

### `ParserStrategy`

| Field | Type | Description |
|-------|------|-------------|
| `family` | `String` | `"recursive_descent"` (LL) or `"lalr"` (LALR) |
| `lookahead_k` | `u32` | Effective lookahead |

### `ParserUnit`

| Field | Type | Description |
|-------|------|-------------|
| `id` | `String` | e.g. `"parsefn:Arith.expr"` |
| `uid` | `String?` | Optimistic unique ID |
| `rule` | `String` | Rule ID |
| `body` | `[ParserOp]` | Parser operations |
| `fingerprint` | `String` | SHA-256 fingerprint of body |

### `ParserOp`

| Field | Type | Description |
|-------|------|-------------|
| `op` | `String` | Operation type (see below) |
| `terminal` | `String?` | Terminal ID for expect/match/emit ops |
| `rule` | `String?` | Rule ID for call ops |
| `decision` | `String?` | Decision ID for choice ops |
| `arms` | `[ParserOpArm]?` | Arms for choice ops |
| `when` | `[String]?` | Token IDs for conditional ops |
| `min` | `u32?` | Min repetitions for repeat ops |
| `max` | `u32?` | Max repetitions for repeat ops |
| `expected` | `[String]?` | Expected token names for error ops |
| `message` | `String?` | Error message |
| `node` | `String?` | CST node kind for start/finish node ops |
| `field` | `String?` | Field name for start/finish field ops |

**Operation types:**

| `op` | Description |
|------|-------------|
| `expect` | Consume a specific terminal token |
| `call` | Invoke another parse function |
| `choice` | Lookahead-based dispatch among alternatives |
| `optional` | Try to parse an optional expression |
| `repeat` | Parse a repeated expression |
| `error` | Emit a parse error with message |
| `start_node` | Begin a CST node |
| `finish_node` | End a CST node |
| `emit_token` | Emit a token node into the CST |
| `match_token` | Match and consume a text literal |
| `start_field` | Begin a named field |
| `finish_field` | End a named field |
| `emit_op` | Emit an operator binding |
| `pratt` | Pratt (precedence-climbing) parse loop; `rule` field references the atom rule |

### `ParserOpArm`

| Field | Type | Description |
|-------|------|-------------|
| `when` | `[String]` | Lookahead token IDs that trigger this arm |
| `do_ops` | `[ParserOp]` | Operations to execute |

## Section: `lr`

LALR(1) parse tables. Populated only for `%type LALR` grammars; absent for
LL grammars. The Rust backend emits a table-driven shift/reduce driver from
these tables; the generated `parse()` method walks `ACTION`/`GOTO` using a
state stack, building one CST node per production on reduce.

### `LrTable`

| Field | Type | Description |
|-------|------|-------------|
| `productions` | `[LrProduction]` | Flat production list; index is the production id |
| `terminals` | `[String]` | Terminal IDs in action-table column order (EOF is implicit last) |
| `nonterminals` | `[String]` | Nonterminal IDs in goto-table column order (augmented start first) |
| `action` | `[[LrAction]]` | Action table indexed `[state][terminal_index]` |
| `goto` | `[[Option<u32>?]]` | Goto table indexed `[state][nonterminal_index]` |

### `LrProduction`

| Field | Type | Description |
|-------|------|-------------|
| `lhs` | `String` | Nonterminal produced (rule ID) |
| `rhs_len` | `u32` | Number of RHS symbols (for state-stack pop on reduce) |
| `node` | `String?` | CST node kind to emit on reduce (`null` = no node) |

### `LrAction`

Tagged union (`"kind"` discriminator):

| Variant | Tag | Description |
|---------|-----|-------------|
| `Error` | `"error"` | No action (parse error) |
| `Shift` | `"shift"` | Shift to `state` |
| `Reduce` | `"reduce"` | Reduce by `production` |
| `Accept` | `"accept"` | Accept the input |

## Section: `dependencies`

Rule dependency graph. Maps rule IDs to sets of rule IDs that the rule depends on (calls directly or indirectly).

## Section: `fingerprints`

SHA-256 fingerprints for all tracked components. Maps component IDs to `"sha256:<hex>"` strings. Components include rules, terminals, expressions, parser units, and decisions.

## ID Conventions

All IDs follow a namespaced pattern:

| Prefix | Example | Description |
|--------|---------|-------------|
| `grammar:` | `grammar:Arith` | Grammar identifier |
| `rule:` | `rule:Arith.expr` | Rule definition |
| `expr:` | `expr:Arith.expr.alt1` | Expression node |
| `terminal:` | `terminal:Arith.NUMBER` | Terminal definition |
| `decision:` | `decision:Arith.expr.alt` | Parser decision |
| `parsefn:` | `parsefn:Arith.expr` | Parser function |
| `diag:` | `diag:Arith.ll_conflict.1` | Diagnostic |

UIDs are prefixed with `uid:` followed by a prefix character and a UUID v4.