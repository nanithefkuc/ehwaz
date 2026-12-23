use crate::arena::{Arena, ExprId, FieldId, FragmentId, ModeId, OpRuleId, RuleId, TermId};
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
    CiLiteral(String),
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

#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum CountExpr {
    #[default]
    Zero,
    Const(u32),
    /// Count leading occurrences of `byte` in the matched slice (clamped to `>= 1`).
    LeadingByte {
        byte: u8,
        min: u32,
    },
    /// `matched_len.saturating_sub(sub)`.
    LenSub(u32),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum ModeTransition {
    #[default]
    None,
    Push {
        mode: ModeId,
        count: CountExpr,
        save_tag: bool,
    },
    Goto {
        mode: ModeId,
        count: Option<CountExpr>,
        save_tag: bool,
    },
    Pop,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum MatchTrim {
    #[default]
    None,
    Keep(u32),
    KeepCount,
    Drop(u32),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct CountGuard {
    pub byte: u8,
    pub split_excess: bool,
    pub fallback_term: Option<TermId>,
    pub fallback_channel: TokenChannel,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct TagGuard {
    pub fallback_term: Option<TermId>,
    pub fallback_channel: TokenChannel,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum ModeEofAction {
    #[default]
    None,
    Error,
    Dedent(TermId),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct IndentAction {
    pub indent_term: TermId,
    pub dedent_term: TermId,
    pub tab_width: u8,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct LexAction {
    pub transition: ModeTransition,
    pub trim: MatchTrim,
    pub bof_only: bool,
    pub count_guard: Option<CountGuard>,
    pub tag_guard: Option<TagGuard>,
    pub indent: Option<IndentAction>,
}

impl LexAction {
    pub fn is_noop(&self) -> bool {
        self.transition == ModeTransition::None
            && self.trim == MatchTrim::None
            && !self.bof_only
            && self.count_guard.is_none()
            && self.tag_guard.is_none()
            && self.indent.is_none()
    }
}

#[derive(Debug, Clone)]
pub struct LexRule {
    pub name: Option<String>,
    pub display: String,
    pub kind: TerminalKind,
    pub priority: u32,
    pub channel: TokenChannel,
    pub emit_term: Option<TermId>,
    pub action: LexAction,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct LexMode {
    pub id: ModeId,
    pub name: String,
    pub eof_action: ModeEofAction,
    pub rules: Vec<LexRule>,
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

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum ExtentDir {
    Longest,
    Shortest,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ArmDisambig {
    /// `-1` for `@avoid`, `0` for unmarked, `+1` for `@prefer`.
    pub rank: i8,
    /// Optional shared-field extent tie-break (`@longest(field)` / `@shortest(field)`).
    pub extent: Option<(ExtentDir, FieldId)>,
    pub span: Span,
}

impl Default for ArmDisambig {
    fn default() -> Self {
        Self {
            rank: 0,
            extent: None,
            span: Span::dummy(),
        }
    }
}

impl ArmDisambig {
    pub fn is_empty(&self) -> bool {
        self.rank == 0 && self.extent.is_none()
    }
}

#[derive(Debug, Clone)]
pub struct Rule {
    pub id: RuleId,
    pub name: String,
    pub visibility: RuleVisibility,
    pub body: RuleBody,
    /// Preserved arm disambiguation for single-arm untagged rules whose `Alt` wrapper
    /// is unwrapped during HIR lowering.
    pub single_arm_disambig: ArmDisambig,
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
    And(ExprId),
    Not(ExprId),
    Adjacent,
}

#[derive(Debug, Clone)]
pub struct AltArm {
    pub expr: ExprId,
    pub variant: Option<String>,
    pub disambig: ArmDisambig,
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
    pub disambig: ArmDisambig,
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
    pub modes: Arena<ModeId, LexMode>,
    pub start_mode: ModeId,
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
            modes: Arena::new(),
            start_mode: ModeId(0),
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

    pub fn collect_reachable_disambig_spans<F: Fn(RuleId) -> bool>(
        &self,
        is_reachable: F,
    ) -> Vec<Span> {
        let mut spans = Vec::new();
        for (rid, rule) in self.rules.iter() {
            if !is_reachable(rid) {
                continue;
            }
            if !rule.single_arm_disambig.is_empty() {
                spans.push(rule.single_arm_disambig.span);
            }
            match rule.body {
                RuleBody::Ebnf(expr_id) => {
                    if let Some(expr) = self.exprs.get(expr_id)
                        && let ExprKind::Alt(arms) = &expr.kind
                    {
                        for arm in arms {
                            if !arm.disambig.is_empty() {
                                spans.push(arm.disambig.span);
                            }
                        }
                    }
                }
                RuleBody::Operators(op_id) => {
                    if let Some(op_rule) = self.op_rules.get(op_id) {
                        for atom in &op_rule.atoms {
                            if !atom.disambig.is_empty() {
                                spans.push(atom.disambig.span);
                            }
                        }
                        for tier in &op_rule.tiers {
                            for arm in &tier.arms {
                                if !arm.disambig.is_empty() {
                                    spans.push(arm.disambig.span);
                                }
                            }
                        }
                    }
                }
            }
        }
        spans
    }
}
