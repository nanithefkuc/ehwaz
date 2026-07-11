use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

/// Top-level Ehwaz Parser IR document.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct IrDocument {
    pub ir_schema: String,
    pub producer: Producer,
    pub versions: Versions,
    pub grammar: Grammar,
    pub imports: Vec<Import>,
    pub symbols: BTreeMap<String, Symbol>,
    pub lexicon: Lexicon,
    pub syntax: Syntax,
    pub ast: Ast,
    pub analysis: Analysis,
    pub parser: ParserSection,
    /// LALR(1) parse tables. Populated only when
    /// `grammar.parser_type.family == ParserFamily::Lalr`; absent for LL
    /// grammars so existing IR JSON is unchanged.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub lr: Option<LrTable>,
    pub dependencies: BTreeMap<String, Vec<String>>,
    pub fingerprints: BTreeMap<String, String>,
}

impl IrDocument {
    pub fn new(grammar_name: impl Into<String>) -> Self {
        let name = grammar_name.into();
        Self {
            ir_schema: "ehwaz.ir/0.2".to_string(),
            producer: Producer {
                name: "ehwazc".to_string(),
                version: env!("CARGO_PKG_VERSION").to_string(),
            },
            versions: Versions {
                grammar_version: 1,
                ir_schema_version: "0.2".to_string(),
                compiler_version: env!("CARGO_PKG_VERSION").to_string(),
                std_version: "0.1".to_string(),
            },
            grammar: Grammar {
                id: format!("grammar:{name}"),
                uid: None,
                name,
                version: 1,
                package_name: None,
                start_rule: None,
                parser_type: ParserType {
                    family: ParserFamily::Ll,
                    requested_k: None,
                    auto_k: true,
                    max_k: 4,
                },
                source: SourceInfo::default(),
            },
            imports: Vec::new(),
            symbols: BTreeMap::new(),
            lexicon: Lexicon::default_policy(),
            syntax: Syntax::default(),
            ast: Ast::cst_by_default(),
            analysis: Analysis::default(),
            parser: ParserSection::default(),
            lr: None,
            dependencies: BTreeMap::new(),
            fingerprints: BTreeMap::new(),
        }
    }
}

#[derive(Debug, Clone, Serialize, Deserialize, Default)]
pub struct Producer {
    pub name: String,
    pub version: String,
}

#[derive(Debug, Clone, Serialize, Deserialize, Default)]
pub struct Versions {
    pub grammar_version: u32,
    pub ir_schema_version: String,
    pub compiler_version: String,
    pub std_version: String,
}

#[derive(Debug, Clone, Serialize, Deserialize, Default)]
pub struct Grammar {
    pub id: String,
    /// Persistent unique identifier, stable across renames.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub uid: Option<String>,
    pub name: String,
    pub version: u32,
    /// Package name for generated code (e.g. "com.ehwaz.generated").
    /// Set via `%package` directive. If absent, the backend uses its own default.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub package_name: Option<String>,
    pub start_rule: Option<String>,
    pub parser_type: ParserType,
    pub source: SourceInfo,
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq, Default)]
#[serde(rename_all = "lowercase")]
pub enum ParserFamily {
    #[default]
    Ll,
    Lalr,
}

impl ParserFamily {
    pub fn as_str(&self) -> &'static str {
        match self {
            ParserFamily::Ll => "LL",
            ParserFamily::Lalr => "LALR",
        }
    }
}

#[derive(Debug, Clone, Serialize, Deserialize, Default)]
pub struct ParserType {
    pub family: ParserFamily,
    pub requested_k: Option<u32>,
    pub auto_k: bool,
    pub max_k: u32,
}

#[derive(Debug, Clone, Serialize, Deserialize, Default)]
pub struct SourceInfo {
    pub root_file: String,
    pub source_hash: String,
}

#[derive(Debug, Clone, Serialize, Deserialize, Default)]
pub struct Import {
    pub source: String,
    pub resolved_as: Option<String>,
    pub kind: String,
    pub provider: Option<ImportProvider>,
    pub resolved_file: Option<String>,
    pub fingerprint: Option<String>,
}

#[derive(Debug, Clone, Serialize, Deserialize, Default)]
pub struct ImportProvider {
    pub package: String,
    pub version: String,
    pub symbol: String,
    pub fingerprint: String,
}

#[derive(Debug, Clone, Serialize, Deserialize, Default)]
pub struct Symbol {
    pub kind: String,
    pub name: String,
    pub origin: SymbolOrigin,
}

#[derive(Debug, Clone, Serialize, Deserialize, Default)]
pub struct SymbolOrigin {
    pub kind: String,
    pub file: Option<String>,
    pub span: Option<Span>,
    pub from: Option<String>,
}

#[derive(Debug, Clone, Serialize, Deserialize, Default)]
pub struct Span {
    pub start_byte: usize,
    pub end_byte: usize,
}

#[derive(Debug, Clone, Serialize, Deserialize, Default)]
pub struct Lexicon {
    pub unicode: UnicodePolicy,
    pub match_policy: MatchPolicy,
    pub terminals: Vec<TerminalDef>,
    pub skip: Vec<String>,
    /// Merged DFA for all regex terminals. When present, the lexer walks this
    /// single DFA instead of each terminal's individual DFA. The pattern index
    /// from an accept state maps to `terminals` via `combined_dfa_terminal_map`.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub combined_dfa: Option<CombinedDfa>,
    /// Maps a pattern index in `combined_dfa` to an index into `terminals`.
    /// Only defined when `combined_dfa` is `Some`.
    #[serde(skip_serializing_if = "Vec::is_empty", default)]
    pub combined_dfa_terminal_map: Vec<u32>,
}

impl Lexicon {
    pub fn default_policy() -> Self {
        Self {
            unicode: UnicodePolicy {
                encoding: "utf-8".to_string(),
                span_unit: "byte".to_string(),
                line_column_policy: "computed".to_string(),
            },
            match_policy: MatchPolicy {
                primary: "longest_match".to_string(),
                tie_breaker: "priority_then_definition_order".to_string(),
                literal_default_priority: 200,
                regex_default_priority: 100,
            },
            terminals: Vec::new(),
            skip: Vec::new(),
            combined_dfa: None,
            combined_dfa_terminal_map: Vec::new(),
        }
    }
}

#[derive(Debug, Clone, Serialize, Deserialize, Default)]
pub struct UnicodePolicy {
    pub encoding: String,
    pub span_unit: String,
    pub line_column_policy: String,
}

#[derive(Debug, Clone, Serialize, Deserialize, Default)]
pub struct MatchPolicy {
    pub primary: String,
    pub tie_breaker: String,
    pub regex_default_priority: u32,
    pub literal_default_priority: u32,
}

#[derive(Debug, Clone, Serialize, Deserialize, Default)]
pub struct TerminalDef {
    pub id: String,
    /// Persistent unique identifier, stable across renames.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub uid: Option<String>,
    pub name: Option<String>,
    pub kind: String,
    pub value: Option<String>,
    pub pattern: Option<String>,
    pub regex_dialect: Option<String>,
    pub flags: Vec<String>,
    pub priority: u32,
    pub skip: bool,
    pub anonymous: bool,
    /// Marked via @trivia annotation. Trivia tokens are lexed but treated specially in CST/AST.
    pub trivia: bool,
    /// Pre-compiled DFA for regex terminals. Literal terminals use `None`.
    pub dfa: Option<Dfa>,
    pub fingerprint: String,
}

/// A deterministic finite automaton stored as a dense two-dimensional table.
///
/// The table is indexed by `(state, byte_class)` and is backend-neutral: any
/// target language can interpret it without relying on a host regex engine.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Dfa {
    /// Logical state id where matching begins.
    pub start_state: u32,
    /// Logical state id used for transitions not explicitly listed.
    pub dead_state: u32,
    /// Number of byte equivalence classes. All values in `byte_classes` are
    /// in `0..class_count`.
    pub class_count: u32,
    /// 256-element map from input byte to equivalence class.
    pub byte_classes: Vec<u8>,
    /// Flattened transition table with row-major layout
    /// `transitions[state * class_count + class] -> target_state`.
    /// Transitions that are not explicitly defined are set to `dead_state`.
    pub transitions: Vec<u32>,
    /// Logical state ids that accept a match.
    pub accept_states: Vec<u32>,
    /// Pre-computed boolean table indexed by state id.
    /// `accept_table[state] == 1` iff the state is a match-accepting state.
    /// This enables O(1) accept-state checks in the hot loop instead of
    /// O(n) linear scans over `accept_states`.
    pub accept_table: Vec<u8>,
}

/// A combined DFA that matches multiple regex patterns simultaneously.
///
/// Instead of running one DFA per regex terminal, all regex terminals are
/// compiled into a single DFA. Each accepting state encodes the set of pattern
/// indices that matched (resolving to terminal indices via
/// `combined_dfa_terminal_map`). The lexer hot loop walks this DFA once per
/// position, then checks which specific patterns matched.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CombinedDfa {
    /// Logical state id where matching begins.
    pub start_state: u32,
    /// Logical state id used for transitions not explicitly listed.
    pub dead_state: u32,
    /// Number of byte equivalence classes.
    pub class_count: u32,
    /// 256-element map from input byte to equivalence class.
    pub byte_classes: Vec<u8>,
    /// Flattened transition table with row-major layout
    /// `transitions[state * class_count + class] -> target_state`.
    pub transitions: Vec<u32>,
    /// Flat array of pattern indices for all accept states, concatenated.
    /// Index into this via `state_accept_offsets`.
    pub accept_patterns: Vec<u32>,
    /// Offset table, length = num_states + 1.
    /// Patterns for state S are at
    /// `accept_patterns[offsets[S]..offsets[S + 1]]`.
    pub state_accept_offsets: Vec<u32>,
    /// Total number of regex patterns compiled into this DFA.
    pub pattern_count: u32,
}

impl CombinedDfa {
    /// Return the slice of pattern indices that accept at the given state,
    /// or an empty slice if the state is not accepting.
    pub fn patterns_at(&self, state: u32) -> &[u32] {
        let s = state as usize;
        let lo = self.state_accept_offsets[s] as usize;
        let hi = self.state_accept_offsets[s + 1] as usize;
        &self.accept_patterns[lo..hi]
    }
}

#[derive(Debug, Clone, Serialize, Deserialize, Default)]
pub struct Syntax {
    pub rules: Vec<RuleDef>,
}

#[derive(Debug, Clone, Serialize, Deserialize, Default)]
pub struct RuleDef {
    pub id: String,
    /// Persistent unique identifier, stable across renames.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub uid: Option<String>,
    pub name: String,
    pub expr: Expr,
    pub annotations: Vec<String>,
    pub fingerprint: String,
    /// Custom parse error message supplied by `@expect <this-rule> "..."`.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub expect_message: Option<String>,
}

#[derive(Debug, Clone, Serialize, Deserialize, Default)]
pub struct Expr {
    pub id: String,
    /// Persistent unique identifier, stable under renames.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub uid: Option<String>,
    pub kind: String,
    pub ref_id: Option<String>,
    pub items: Vec<Expr>,
    pub arms: Vec<Expr>,
    pub ordered: bool,
    pub min: u32,
    pub max: Option<u32>,
    pub body: Option<Box<Expr>>,
    pub annotation: Option<ExprAnnotation>,
    #[serde(skip_serializing_if = "Option::is_none", default)]
    pub span: Option<Span>,
}

#[derive(Debug, Clone, Serialize, Deserialize, Default)]
pub struct ExprAnnotation {
    pub name: String,
    pub args: Vec<String>,
}

impl Expr {
    pub fn empty(id: impl Into<String>) -> Self {
        Self {
            id: id.into(),
            kind: "empty".to_string(),
            ..Default::default()
        }
    }

    pub fn terminal(id: impl Into<String>, ref_id: impl Into<String>) -> Self {
        Self {
            id: id.into(),
            kind: "terminal".to_string(),
            ref_id: Some(ref_id.into()),
            ..Default::default()
        }
    }

    pub fn rule(id: impl Into<String>, ref_id: impl Into<String>) -> Self {
        Self {
            id: id.into(),
            kind: "rule".to_string(),
            ref_id: Some(ref_id.into()),
            ..Default::default()
        }
    }

    pub fn sequence(id: impl Into<String>, items: Vec<Expr>) -> Self {
        Self {
            id: id.into(),
            kind: "sequence".to_string(),
            items,
            ..Default::default()
        }
    }

    pub fn alternative(id: impl Into<String>, arms: Vec<Expr>) -> Self {
        Self {
            id: id.into(),
            kind: "alternative".to_string(),
            ordered: true,
            arms,
            ..Default::default()
        }
    }

    pub fn repeat(id: impl Into<String>, min: u32, max: Option<u32>, body: Expr) -> Self {
        Self {
            id: id.into(),
            kind: "repeat".to_string(),
            min,
            max,
            body: Some(Box::new(body)),
            ..Default::default()
        }
    }

    pub fn annotation(
        id: impl Into<String>,
        name: impl Into<String>,
        args: Vec<String>,
        body: Expr,
    ) -> Self {
        Self {
            id: id.into(),
            kind: "annotation".to_string(),
            body: Some(Box::new(body)),
            annotation: Some(ExprAnnotation {
                name: name.into(),
                args,
            }),
            ..Default::default()
        }
    }
}

/// An operator group declared via `%op { ... }`.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct OpGroup {
    /// Stable identity used by operator resolution, distinct from display name/fixity.
    pub id: String,
    /// The group name, e.g. "infix", "prefix", "postfix".
    pub name: String,
    /// Token spelling → operator mapping.
    pub mappings: BTreeMap<String, OpMapping>,
    /// Group-level default binding power (0 if unset).
    #[serde(default)]
    pub binding_power: u32,
    /// Group-level default associativity: "left", "right", or "none".
    #[serde(default = "default_associativity")]
    pub associativity: String,
    /// Fixity: "infix", "prefix", or "postfix". Defaults to the group name.
    #[serde(default)]
    pub fixity: String,
}

/// A single operator mapping within an `%op` group.
#[derive(Debug, Clone, Serialize, Deserialize, Default)]
pub struct OpMapping {
    /// The operator variant name, e.g. "Add".
    pub op_name: String,
    /// Per-operator binding power override (None = inherit group default).
    #[serde(skip_serializing_if = "Option::is_none", default)]
    pub binding_power: Option<u32>,
    /// Per-operator associativity override (None = inherit group default).
    #[serde(skip_serializing_if = "Option::is_none", default)]
    pub associativity: Option<String>,
}

fn default_associativity() -> String {
    "left".to_string()
}

#[derive(Debug, Clone, Serialize, Deserialize, Default)]
pub struct Ast {
    pub mode: String,
    pub annotations_enabled: bool,
    pub nodes: Vec<AstNode>,
    pub events: BTreeMap<String, Vec<AstEvent>>,
    /// Operator groups declared via `%op { ... }`.
    #[serde(default)]
    pub op_groups: Vec<OpGroup>,
    /// Rules marked `@inline`; their `start_node`/`finish_node` CST wrappers are omitted.
    #[serde(default)]
    pub inlined_rules: BTreeSet<String>,
    /// List patterns declared via `@list`.
    #[serde(default)]
    pub lists: Vec<AstList>,
    /// Rules marked `@pratt`; lowered as Pratt (precedence-climbing) loops.
    #[serde(default)]
    pub pratt_rules: BTreeSet<String>,
}

impl Ast {
    pub fn cst_by_default() -> Self {
        Self {
            mode: "cst_by_default".to_string(),
            annotations_enabled: false,
            nodes: Vec::new(),
            events: BTreeMap::new(),
            op_groups: Vec::new(),
            inlined_rules: BTreeSet::new(),
            lists: Vec::new(),
            pratt_rules: BTreeSet::new(),
        }
    }
}

#[derive(Debug, Clone, Serialize, Deserialize, Default)]
pub struct AstNode {
    pub id: String,
    pub name: String,
    pub source_rule: String,
    pub fields: Vec<AstField>,
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum AstFieldType {
    TokenText,
    Node { node_id: String },
    Optional { inner: Box<AstFieldType> },
    List { inner: Box<AstFieldType> },
}

#[derive(Debug, Clone, Serialize, Deserialize, Default)]
pub struct AstField {
    pub name: String,
    pub kind: String,
    pub element: String,
    #[serde(skip_serializing_if = "Option::is_none", default)]
    pub resolved_type: Option<AstFieldType>,
    #[serde(skip_serializing_if = "Option::is_none", default)]
    pub span: Option<Span>,
    /// Expression IDs of the labeled sub-expressions that produce this field.
    /// For labels, this is the ID(s) of the `annotation` expr node(s) with
    /// `name: "label"`. For `@field` annotations, this is a single-element vec
    /// containing the selector text.
    #[serde(default)]
    pub from: Vec<String>,
}

#[derive(Debug, Clone, Serialize, Deserialize, Default)]
pub struct AstList {
    pub target_rule: String,
    pub separator: String,
    pub allow_trailing: bool,
}

#[derive(Debug, Clone, Serialize, Deserialize, Default)]
pub struct AstEvent {
    pub op: String,
    pub node: Option<String>,
    pub terminal: Option<String>,
}

#[derive(Debug, Clone, Serialize, Deserialize, Default)]
pub struct Analysis {
    pub grammar_class: GrammarClass,
    pub rules: BTreeMap<String, RuleAnalysis>,
    pub decisions: Vec<Decision>,
    pub diagnostics: Vec<Diagnostic>,
}

#[derive(Debug, Clone, Serialize, Deserialize, Default)]
pub struct GrammarClass {
    pub family: String,
    pub effective_k: u32,
    pub left_recursion: LeftRecursionStatus,
}

#[derive(Debug, Clone, Serialize, Deserialize, Default)]
pub struct LeftRecursionStatus {
    pub status: String,
}

#[derive(Debug, Clone, Serialize, Deserialize, Default)]
pub struct RuleAnalysis {
    pub nullable: bool,
    pub first: Vec<Vec<String>>,
    pub follow: Vec<Vec<String>>,
}

#[derive(Debug, Clone, Serialize, Deserialize, Default)]
pub struct Decision {
    pub id: String,
    /// Persistent unique identifier.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub uid: Option<String>,
    pub owner: String,
    /// Expression node that this decision corresponds to.
    pub expr: String,
    pub kind: String,
    pub lookahead_k: u32,
    pub conflict: bool,
    pub arms: Vec<DecisionArm>,
}

#[derive(Debug, Clone, Serialize, Deserialize, Default)]
pub struct DecisionArm {
    pub expr: String,
    pub lookahead: Vec<Vec<String>>,
}

#[derive(Debug, Clone, Serialize, Deserialize, Default)]
pub struct Diagnostic {
    pub id: String,
    /// Persistent unique identifier.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub uid: Option<String>,
    pub kind: String,
    pub severity: String,
    pub decision: Option<String>,
    pub lookahead_k: Option<u32>,
    pub conflicting_arms: Vec<String>,
    pub witness: Vec<String>,
    pub message: String,
    pub suggestions: Vec<Suggestion>,
    #[serde(skip_serializing_if = "Option::is_none", default)]
    pub span: Option<Span>,
}

#[derive(Debug, Clone, Serialize, Deserialize, Default)]
pub struct Suggestion {
    pub kind: String,
    pub to_k: Option<u32>,
    pub rule: Option<String>,
}

#[derive(Debug, Clone, Serialize, Deserialize, Default)]
pub struct ParserSection {
    /// Persistent unique identifier for the lexer.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub uid: Option<String>,
    pub strategy: ParserStrategy,
    pub units: Vec<ParserUnit>,
}

#[derive(Debug, Clone, Serialize, Deserialize, Default)]
pub struct ParserStrategy {
    pub family: String,
    pub lookahead_k: u32,
}

#[derive(Debug, Clone, Serialize, Deserialize, Default)]
pub struct ParserUnit {
    pub id: String,
    /// Persistent unique identifier.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub uid: Option<String>,
    pub rule: String,
    pub body: Vec<ParserOp>,
    pub fingerprint: String,
}

#[derive(Debug, Clone, Serialize, Deserialize, Default)]
pub struct ParserOp {
    pub op: String,
    pub terminal: Option<String>,
    pub rule: Option<String>,
    pub decision: Option<String>,
    pub arms: Vec<ParserOpArm>,
    pub when: Vec<Vec<String>>,
    pub min: u32,
    pub max: Option<u32>,
    pub expected: Vec<String>,
    pub message: Option<String>,
    pub node: Option<String>,
    /// Field name for `start_field` / `finish_field` ops.
    /// Also used by `emit_op` to carry the operator group name.
    #[serde(default)]
    pub field: Option<String>,
}

impl ParserOp {
    pub fn expect(terminal: impl Into<String>) -> Self {
        Self {
            op: "expect".to_string(),
            terminal: Some(terminal.into()),
            ..Default::default()
        }
    }

    pub fn call(rule: impl Into<String>) -> Self {
        Self {
            op: "call".to_string(),
            rule: Some(rule.into()),
            ..Default::default()
        }
    }

    pub fn choice(
        decision: impl Into<String>,
        arms: Vec<ParserOpArm>,
        expected: Vec<String>,
        message: impl Into<String>,
    ) -> Self {
        Self {
            op: "choice".to_string(),
            decision: Some(decision.into()),
            arms,
            expected,
            message: Some(message.into()),
            ..Default::default()
        }
    }

    pub fn optional(
        decision: impl Into<String>,
        when: Vec<Vec<String>>,
        do_ops: Vec<ParserOp>,
    ) -> Self {
        Self {
            op: "optional".to_string(),
            decision: Some(decision.into()),
            when: when.clone(),
            arms: vec![ParserOpArm { when, do_ops }],
            ..Default::default()
        }
    }

    pub fn repeat(
        decision: impl Into<String>,
        min: u32,
        max: Option<u32>,
        while_: Vec<Vec<String>>,
        do_ops: Vec<ParserOp>,
    ) -> Self {
        Self {
            op: "repeat".to_string(),
            decision: Some(decision.into()),
            min,
            max,
            when: while_.clone(),
            arms: vec![ParserOpArm {
                when: while_,
                do_ops,
            }],
            ..Default::default()
        }
    }

    pub fn error(expected: Vec<String>, message: impl Into<String>) -> Self {
        Self {
            op: "error".to_string(),
            expected,
            message: Some(message.into()),
            ..Default::default()
        }
    }

    pub fn start_node(node: impl Into<String>) -> Self {
        Self {
            op: "start_node".to_string(),
            node: Some(node.into()),
            ..Default::default()
        }
    }

    pub fn finish_node() -> Self {
        Self {
            op: "finish_node".to_string(),
            ..Default::default()
        }
    }

    pub fn emit_token(terminal: impl Into<String>) -> Self {
        Self {
            op: "emit_token".to_string(),
            terminal: Some(terminal.into()),
            ..Default::default()
        }
    }

    pub fn match_token(terminal: impl Into<String>) -> Self {
        Self {
            op: "match_token".to_string(),
            terminal: Some(terminal.into()),
            ..Default::default()
        }
    }

    pub fn start_field(field: impl Into<String>) -> Self {
        Self {
            op: "start_field".to_string(),
            field: Some(field.into()),
            ..Default::default()
        }
    }

    pub fn finish_field() -> Self {
        Self {
            op: "finish_field".to_string(),
            ..Default::default()
        }
    }

    /// Emit an operator token. The optional group name is used to resolve
    /// the operator through `%op` groups during AST construction.
    pub fn emit_op(group: Option<String>) -> Self {
        Self {
            op: "emit_op".to_string(),
            field: group,
            ..Default::default()
        }
    }
}

#[derive(Debug, Clone, Serialize, Deserialize, Default)]
pub struct ParserOpArm {
    pub when: Vec<Vec<String>>,
    pub do_ops: Vec<ParserOp>,
}

/// LALR(1) parse tables. Populated only for `%type LALR` grammars.
///
/// The action/goto tables are indexed by position in `terminals` and
/// `nonterminals` respectively. `terminals` is ordered with `Eof` as the
/// implicit last entry (index `terminals.len()`), so the action table's
/// terminal dimension is `terminals.len() + 1`.
#[derive(Debug, Clone, Serialize, Deserialize, Default)]
pub struct LrTable {
    /// Flat production list. Index into this vector is the production id used
    /// by `LrAction::Reduce`.
    pub productions: Vec<LrProduction>,
    /// Terminal ids (e.g. `term:Test.PLUS`) in action-table column order.
    /// The EOF pseudo-terminal occupies the implicit last column
    /// (index `terminals.len()`).
    pub terminals: Vec<String>,
    /// Nonterminal ids (e.g. `rule:Test.expr`) in goto-table column order.
    /// The augmented start (`rule:<grammar>.__start`) is first.
    pub nonterminals: Vec<String>,
    /// Action table indexed `[state][terminal_index]`.
    pub action: Vec<Vec<LrAction>>,
    /// Goto table indexed `[state][nonterminal_index]`.
    pub goto: Vec<Vec<Option<u32>>>,
    /// User-authored grammar rules relevant to each parser state. This is kept
    /// out of the action table so runtimes can attach useful context to syntax
    /// errors without retaining the full LR item sets.
    #[serde(default)]
    pub state_contexts: Vec<Vec<String>>,
}

#[derive(Debug, Clone, Serialize, Deserialize, Default)]
pub struct LrProduction {
    /// Nonterminal produced (rule id, e.g. `rule:Test.expr`).
    pub lhs: String,
    /// Length of the RHS (number of symbols). Used by the driver to pop the
    /// state stack on reduce.
    pub rhs_len: u32,
    /// Node kind to emit on reduce (mirrors recursive-descent `start_node`).
    /// `None` for productions that should not construct a CST node (e.g.
    /// inlined or helper productions introduced by EBNF flattening).
    pub node: Option<String>,
}

#[derive(Debug, Clone, Serialize, Deserialize, Default, PartialEq)]
#[serde(tag = "kind", rename_all = "lowercase")]
pub enum LrAction {
    /// Default entry — no action. The driver treats this as a parse error.
    #[default]
    Error,
    /// Shift to the given state on the input terminal.
    Shift { state: u32 },
    /// Reduce by the production at the given index.
    Reduce { production: u32 },
    /// Accept the input.
    Accept,
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn ir_document_new_has_default_values() {
        let doc = IrDocument::new("Test");
        assert_eq!(doc.grammar.name, "Test");
        assert_eq!(doc.grammar.id, "grammar:Test");
        assert_eq!(doc.ir_schema, "ehwaz.ir/0.2");
        assert_eq!(doc.versions.grammar_version, 1);
        assert_eq!(doc.versions.ir_schema_version, "0.2");
        assert_eq!(doc.versions.std_version, "0.1");
        assert_eq!(doc.grammar.parser_type.family, ParserFamily::Ll);
        assert_eq!(doc.grammar.parser_type.max_k, 4);
        assert!(doc.grammar.parser_type.auto_k);
        assert!(doc.grammar.parser_type.requested_k.is_none());
        assert!(doc.grammar.start_rule.is_none());
        assert!(doc.grammar.package_name.is_none());
        assert!(doc.imports.is_empty());
        assert!(doc.symbols.is_empty());
        assert!(doc.lexicon.terminals.is_empty());
        assert!(doc.syntax.rules.is_empty());
        assert!(doc.ast.nodes.is_empty());
        assert!(doc.ast.op_groups.is_empty());
        assert!(doc.ast.inlined_rules.is_empty());
        assert!(doc.ast.pratt_rules.is_empty());
        assert!(doc.analysis.diagnostics.is_empty());
        assert!(doc.parser.units.is_empty());
        assert!(doc.dependencies.is_empty());
        assert!(doc.fingerprints.is_empty());
    }

    #[test]
    fn lexicon_default_policy_has_expected_values() {
        let policy = Lexicon::default_policy();
        assert_eq!(policy.unicode.encoding, "utf-8");
        assert_eq!(policy.unicode.span_unit, "byte");
        assert_eq!(policy.unicode.line_column_policy, "computed");
        assert_eq!(policy.match_policy.primary, "longest_match");
        assert_eq!(
            policy.match_policy.tie_breaker,
            "priority_then_definition_order"
        );
        assert_eq!(policy.match_policy.literal_default_priority, 200);
        assert_eq!(policy.match_policy.regex_default_priority, 100);
        assert!(policy.terminals.is_empty());
        assert!(policy.skip.is_empty());
    }

    #[test]
    fn ast_cst_by_default_has_expected_values() {
        let ast = Ast::cst_by_default();
        assert_eq!(ast.mode, "cst_by_default");
        assert!(!ast.annotations_enabled);
        assert!(ast.nodes.is_empty());
        assert!(ast.events.is_empty());
        assert!(ast.op_groups.is_empty());
        assert!(ast.inlined_rules.is_empty());
        assert!(ast.lists.is_empty());
        assert!(ast.pratt_rules.is_empty());
    }

    #[test]
    fn expr_empty_has_correct_kind() {
        let expr = Expr::empty("id");
        assert_eq!(expr.id, "id");
        assert_eq!(expr.kind, "empty");
        assert!(expr.ref_id.is_none());
        assert!(expr.items.is_empty());
        assert!(expr.arms.is_empty());
    }

    #[test]
    fn expr_terminal_has_correct_kind() {
        let expr = Expr::terminal("id", "term:X");
        assert_eq!(expr.kind, "terminal");
        assert_eq!(expr.ref_id, Some("term:X".to_string()));
    }

    #[test]
    fn expr_rule_has_correct_kind() {
        let expr = Expr::rule("id", "rule:R");
        assert_eq!(expr.kind, "rule");
        assert_eq!(expr.ref_id, Some("rule:R".to_string()));
    }

    #[test]
    fn expr_sequence_has_correct_kind() {
        let expr = Expr::sequence("id", vec![Expr::terminal("t", "term:X")]);
        assert_eq!(expr.kind, "sequence");
        assert_eq!(expr.items.len(), 1);
    }

    #[test]
    fn expr_alternative_has_correct_kind_and_ordered() {
        let expr = Expr::alternative("id", vec![Expr::terminal("t", "term:X")]);
        assert_eq!(expr.kind, "alternative");
        assert!(expr.ordered);
        assert_eq!(expr.arms.len(), 1);
    }

    #[test]
    fn expr_repeat_has_correct_kind_and_bounds() {
        let expr = Expr::repeat("id", 1, Some(3), Expr::terminal("t", "term:X"));
        assert_eq!(expr.kind, "repeat");
        assert_eq!(expr.min, 1);
        assert_eq!(expr.max, Some(3));
        assert!(expr.body.is_some());
    }

    #[test]
    fn expr_annotation_has_correct_kind_and_args() {
        let expr = Expr::annotation(
            "id",
            "label",
            vec!["value".to_string()],
            Expr::terminal("t", "term:X"),
        );
        assert_eq!(expr.kind, "annotation");
        assert!(expr.body.is_some());
        let ann = expr.annotation.expect("annotation");
        assert_eq!(ann.name, "label");
        assert_eq!(ann.args, vec!["value".to_string()]);
    }

    #[test]
    fn parser_op_expect_creates_expect_op() {
        let op = ParserOp::expect("term:X");
        assert_eq!(op.op, "expect");
        assert_eq!(op.terminal, Some("term:X".to_string()));
    }

    #[test]
    fn parser_op_call_creates_call_op() {
        let op = ParserOp::call("rule:R");
        assert_eq!(op.op, "call");
        assert_eq!(op.rule, Some("rule:R".to_string()));
    }

    #[test]
    fn parser_op_choice_creates_choice_op() {
        let op = ParserOp::choice(
            "decision:D",
            vec![ParserOpArm {
                when: vec![vec!["term:X".to_string()]],
                do_ops: vec![],
            }],
            vec!["term:X".to_string()],
            "expected X",
        );
        assert_eq!(op.op, "choice");
        assert_eq!(op.decision, Some("decision:D".to_string()));
        assert_eq!(op.expected, vec!["term:X".to_string()]);
        assert_eq!(op.message, Some("expected X".to_string()));
        assert_eq!(op.arms.len(), 1);
    }

    #[test]
    fn parser_op_optional_creates_optional_op() {
        let op = ParserOp::optional(
            "decision:D",
            vec![vec!["term:X".to_string()]],
            vec![ParserOp::match_token("term:X")],
        );
        assert_eq!(op.op, "optional");
        assert_eq!(op.decision, Some("decision:D".to_string()));
        assert_eq!(op.when, vec![vec!["term:X".to_string()]]);
        assert_eq!(op.arms.len(), 1);
    }

    #[test]
    fn parser_op_repeat_creates_repeat_op() {
        let op = ParserOp::repeat(
            "decision:D",
            0,
            None,
            vec![vec!["term:X".to_string()]],
            vec![ParserOp::match_token("term:X")],
        );
        assert_eq!(op.op, "repeat");
        assert_eq!(op.decision, Some("decision:D".to_string()));
        assert_eq!(op.min, 0);
        assert!(op.max.is_none());
        assert_eq!(op.when, vec![vec!["term:X".to_string()]]);
        assert_eq!(op.arms.len(), 1);
    }

    #[test]
    fn parser_op_error_creates_error_op() {
        let op = ParserOp::error(vec!["term:X".to_string()], "expected X");
        assert_eq!(op.op, "error");
        assert_eq!(op.expected, vec!["term:X".to_string()]);
        assert_eq!(op.message, Some("expected X".to_string()));
    }

    #[test]
    fn parser_op_start_node_creates_start_node_op() {
        let op = ParserOp::start_node("expr");
        assert_eq!(op.op, "start_node");
        assert_eq!(op.node, Some("expr".to_string()));
    }

    #[test]
    fn parser_op_finish_node_creates_finish_node_op() {
        let op = ParserOp::finish_node();
        assert_eq!(op.op, "finish_node");
        assert!(op.node.is_none());
    }

    #[test]
    fn parser_op_emit_token_creates_emit_token_op() {
        let op = ParserOp::emit_token("term:X");
        assert_eq!(op.op, "emit_token");
        assert_eq!(op.terminal, Some("term:X".to_string()));
    }

    #[test]
    fn parser_op_match_token_creates_match_token_op() {
        let op = ParserOp::match_token("term:X");
        assert_eq!(op.op, "match_token");
        assert_eq!(op.terminal, Some("term:X".to_string()));
    }

    #[test]
    fn parser_op_start_field_creates_start_field_op() {
        let op = ParserOp::start_field("value");
        assert_eq!(op.op, "start_field");
        assert_eq!(op.field, Some("value".to_string()));
    }

    #[test]
    fn parser_op_finish_field_creates_finish_field_op() {
        let op = ParserOp::finish_field();
        assert_eq!(op.op, "finish_field");
        assert!(op.field.is_none());
    }

    #[test]
    fn parser_op_emit_op_with_group() {
        let op = ParserOp::emit_op(Some("infix".to_string()));
        assert_eq!(op.op, "emit_op");
        assert_eq!(op.field, Some("infix".to_string()));
    }

    #[test]
    fn parser_op_emit_op_without_group() {
        let op = ParserOp::emit_op(None);
        assert_eq!(op.op, "emit_op");
        assert!(op.field.is_none());
    }

    #[test]
    fn ir_document_serializes_to_json() {
        let doc = IrDocument::new("Test");
        let json = serde_json::to_string(&doc).expect("serialize");
        assert!(json.contains("\"name\":\"Test\""));
        assert!(json.contains("\"ir_schema\":\"ehwaz.ir/0.2\""));
    }

    #[test]
    fn terminal_def_serializes_without_uid_when_none() {
        let terminal = TerminalDef {
            id: "term:Test.X".to_string(),
            uid: None,
            ..Default::default()
        };
        let json = serde_json::to_string(&terminal).expect("serialize");
        assert!(!json.contains("uid"));
    }

    #[test]
    fn terminal_def_serializes_with_uid_when_present() {
        let terminal = TerminalDef {
            id: "term:Test.X".to_string(),
            uid: Some("t_abc".to_string()),
            ..Default::default()
        };
        let json = serde_json::to_string(&terminal).expect("serialize");
        assert!(json.contains("\"uid\":\"t_abc\""));
    }
}
