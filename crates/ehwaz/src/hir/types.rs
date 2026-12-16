use crate::arena::{Arena, ExprId, FieldId, FragmentId, OpRuleId, RuleId, TermId};
use crate::span::{SourceMap, Span};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct RegexFlags {
    pub case_insensitive: bool,
    pub dot_all: bool,
    pub multi_line: bool,
    pub ignore_whitespace: bool,
    pub unicode: bool,
}

impl Default for RegexFlags {
    fn default() -> Self {
        Self {
            case_insensitive: false,
            dot_all: false,
            multi_line: false,
            ignore_whitespace: false,
            unicode: true,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum TokenChannel {
    Normal,
    Skip,
    Trivia,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TerminalKind {
    Literal(String),
    Regex { pattern: String, flags: RegexFlags },
}

#[derive(Debug, Clone)]
pub struct Terminal {
    pub id: TermId,
    pub name: String,
    pub display: String,
    pub kind: TerminalKind,
    pub priority: u32,
    pub channel: TokenChannel,
    pub anonymous: bool,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct Fragment {
    pub id: FragmentId,
    pub name: String,
    pub pattern: String,
    pub flags: RegexFlags,
    pub span: Span,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RuleVisibility {
    Normal,
    Inline,
}

#[derive(Debug, Clone)]
pub struct Rule {
    pub id: RuleId,
    pub name: String,
    pub visibility: RuleVisibility,
    pub body: RuleBody,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub enum RuleBody {
    Ebnf(ExprId),
    Operators(OpRuleId),
}

#[derive(Debug, Clone)]
pub struct Expr {
    pub kind: ExprKind,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub enum ExprKind {
    Empty,
    Term(TermId),
    Rule(RuleId),
    Seq(Vec<ExprId>),
    Alt(Vec<AltArm>),
    Repeat {
        body: ExprId,
        min: u32,
        max: Option<u32>,
    },
    Label {
        field: FieldId,
        body: ExprId,
    },
}

#[derive(Debug, Clone)]
pub struct AltArm {
    pub expr: ExprId,
    pub variant: Option<String>,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct OpRule {
    pub rule: RuleId,
    pub atoms: Vec<AltArm>,
    pub tiers: Vec<OpTier>,
}

#[derive(Debug, Clone)]
pub struct OpTier {
    pub kind: TierKind,
    pub arms: Vec<OpArm>,
    pub span: Span,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TierKind {
    Prefix,
    Postfix,
    Infix(Associativity),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Associativity {
    Left,
    Right,
    Nonassoc,
}

#[derive(Debug, Clone)]
pub struct OpArm {
    pub variant: Option<String>,
    pub form: OpForm,
    pub raw_expr: ExprId,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub enum OpForm {
    Prefix {
        head: ExprId,
        operand_field: FieldId,
    },
    Postfix {
        operand_field: FieldId,
        suffix: ExprId,
    },
    Binary {
        lhs_field: FieldId,
        op: ExprId,
        rhs_field: FieldId,
    },
    Ternary {
        test_field: FieldId,
        first: ExprId,
        mid_field: FieldId,
        second: ExprId,
        rhs_field: FieldId,
    },
}

/// High-level Intermediate Representation of a resolved grammar.
#[derive(Debug, Clone)]
pub struct Hir {
    pub name: String,
    pub files: SourceMap,
    pub start_rule: RuleId,
    pub terminals: Arena<TermId, Terminal>,
    pub fragments: Arena<FragmentId, Fragment>,
    pub rules: Arena<RuleId, Rule>,
    pub exprs: Arena<ExprId, Expr>,
    pub fields: Arena<FieldId, String>,
    pub op_rules: Arena<OpRuleId, OpRule>,
    pub skip_terms: Vec<TermId>,
    pub trivia_terms: Vec<TermId>,
}

impl Hir {
    pub fn new(name: impl Into<String>, files: SourceMap) -> Self {
        Self {
            name: name.into(),
            files,
            start_rule: RuleId::INVALID,
            terminals: Arena::new(),
            fragments: Arena::new(),
            rules: Arena::new(),
            exprs: Arena::new(),
            fields: Arena::new(),
            op_rules: Arena::new(),
            skip_terms: Vec::new(),
            trivia_terms: Vec::new(),
        }
    }

    pub fn intern_field(&mut self, name: &str) -> FieldId {
        if let Some((id, _)) = self
            .fields
            .iter()
            .find(|(_, existing)| existing.as_str() == name)
        {
            return id;
        }
        self.fields.alloc(name.to_string())
    }
}
