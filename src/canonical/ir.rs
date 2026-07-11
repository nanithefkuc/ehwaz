use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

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
    pub dependencies: BTreeMap<String, Vec<String>>,
    pub fingerprints: BTreeMap<String, String>,
}

impl IrDocument {
    pub fn new(grammar_name: impl Into<String>) -> Self {
        let name = grammar_name.into();
        Self {
            ir_schema: "ehwaz.ir/0.1".to_string(),
            producer: Producer {
                name: "ehwazc".to_string(),
                version: env!("CARGO_PKG_VERSION").to_string(),
            },
            versions: Versions {
                grammar_version: 1,
                ir_schema_version: "0.1".to_string(),
                compiler_version: env!("CARGO_PKG_VERSION").to_string(),
                std_version: "0.1".to_string(),
            },
            grammar: Grammar {
                id: format!("grammar:{name}"),
                name,
                version: 1,
                start_rule: None,
                parser_type: ParserType {
                    family: "LL".to_string(),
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
    pub name: String,
    pub version: u32,
    pub start_rule: Option<String>,
    pub parser_type: ParserType,
    pub source: SourceInfo,
}

#[derive(Debug, Clone, Serialize, Deserialize, Default)]
pub struct ParserType {
    pub family: String,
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
    pub name: Option<String>,
    pub kind: String,
    pub value: Option<String>,
    pub pattern: Option<String>,
    pub regex_dialect: Option<String>,
    pub flags: Vec<String>,
    pub priority: u32,
    pub skip: bool,
    pub anonymous: bool,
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

#[derive(Debug, Clone, Serialize, Deserialize, Default)]
pub struct Syntax {
    pub rules: Vec<RuleDef>,
}

#[derive(Debug, Clone, Serialize, Deserialize, Default)]
pub struct RuleDef {
    pub id: String,
    pub name: String,
    pub expr: Expr,
    pub annotations: Vec<String>,
    pub fingerprint: String,
}

#[derive(Debug, Clone, Serialize, Deserialize, Default)]
pub struct Expr {
    pub id: String,
    pub kind: String,
    pub ref_id: Option<String>,
    pub items: Vec<Expr>,
    pub arms: Vec<Expr>,
    pub ordered: bool,
    pub min: u32,
    pub max: Option<u32>,
    pub body: Option<Box<Expr>>,
    pub annotation: Option<ExprAnnotation>,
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

#[derive(Debug, Clone, Serialize, Deserialize, Default)]
pub struct Ast {
    pub mode: String,
    pub annotations_enabled: bool,
    pub nodes: Vec<AstNode>,
    pub events: BTreeMap<String, Vec<AstEvent>>,
}

impl Ast {
    pub fn cst_by_default() -> Self {
        Self {
            mode: "cst_by_default".to_string(),
            annotations_enabled: false,
            nodes: Vec::new(),
            events: BTreeMap::new(),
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

#[derive(Debug, Clone, Serialize, Deserialize, Default)]
pub struct AstField {
    pub name: String,
    pub kind: String,
    pub element: String,
    /// Expression IDs of the labeled sub-expressions that produce this field.
    /// For labels, this is the ID(s) of the `annotation` expr node(s) with
    /// `name: "label"`. For `@field` annotations, this is a single-element vec
    /// containing the selector text.
    #[serde(default)]
    pub from: Vec<String>,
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
    pub kind: String,
    pub severity: String,
    pub decision: Option<String>,
    pub lookahead_k: Option<u32>,
    pub conflicting_arms: Vec<String>,
    pub witness: Vec<String>,
    pub message: String,
    pub suggestions: Vec<Suggestion>,
}

#[derive(Debug, Clone, Serialize, Deserialize, Default)]
pub struct Suggestion {
    pub kind: String,
    pub to_k: Option<u32>,
    pub rule: Option<String>,
}

#[derive(Debug, Clone, Serialize, Deserialize, Default)]
pub struct ParserSection {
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
}

#[derive(Debug, Clone, Serialize, Deserialize, Default)]
pub struct ParserOpArm {
    pub when: Vec<Vec<String>>,
    pub do_ops: Vec<ParserOp>,
}
