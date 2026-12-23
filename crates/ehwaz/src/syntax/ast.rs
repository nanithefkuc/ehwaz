use crate::arena::FileId;
use crate::span::Span;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Ident {
    pub name: String,
    pub span: Span,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CommentKind {
    Line,
    Block,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Comment {
    pub kind: CommentKind,
    pub text: String,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct GrammarFile {
    pub file: FileId,
    pub items: Vec<Item>,
    pub comments: Vec<Comment>,
}

#[derive(Debug, Clone)]
pub enum Item {
    Use(UseDecl),
    Channel(ChannelDecl),
    Eof(EofDecl),
    Terminal(TerminalDecl),
    Mode(ModeDecl),
    Rule(RuleDecl),
}

#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub enum EofActionAst {
    #[default]
    None,
    Error(Span),
    Dedent {
        term: Ident,
        span: Span,
    },
}

#[derive(Debug, Clone)]
pub struct EofDecl {
    pub action: EofActionAst,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct ModeDecl {
    pub is_start: bool,
    pub name: Ident,
    pub parent: Option<Ident>,
    pub eof_action: EofActionAst,
    pub items: Vec<ModeItem>,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub enum ModeItem {
    Channel(ChannelDecl),
    Terminal(TerminalDecl),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CountExprAst {
    Const(u32),
    LeadingByte { byte: u8, span: Span },
    LenSub { sub: u32, span: Span },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ModeTransitionAst {
    Push {
        mode: Ident,
        count: Option<CountExprAst>,
        save_tag: bool,
        span: Span,
    },
    Goto {
        mode: Ident,
        count: Option<CountExprAst>,
        save_tag: bool,
        span: Span,
    },
    Pop(Span),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MatchTrimAst {
    Keep(u32, Span),
    KeepCount(Span),
    Drop(u32, Span),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FallbackTargetAst {
    Term(Ident),
    Skip(Span),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CountGuardAst {
    pub byte: u8,
    pub split_excess: bool,
    pub fallback: FallbackTargetAst,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TagGuardAst {
    pub fallback: FallbackTargetAst,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct IndentActionAst {
    pub indent_term: Ident,
    pub dedent_term: Ident,
    pub tab_width: u8,
    pub span: Span,
}

#[derive(Debug, Clone, Default)]
pub struct LexActionAst {
    pub alias: Option<Ident>,
    pub transition: Option<ModeTransitionAst>,
    pub trim: Option<MatchTrimAst>,
    pub bof_only: bool,
    pub count_guard: Option<CountGuardAst>,
    pub tag_guard: Option<TagGuardAst>,
    pub indent: Option<IndentActionAst>,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct UseDecl {
    pub target: UseTarget,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub enum UseTarget {
    Module {
        prefix: Vec<Ident>,
        names: Vec<Ident>,
    },
    File {
        path: String,
        path_span: Span,
    },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ChannelKind {
    Skip,
    Trivia,
}

#[derive(Debug, Clone)]
pub struct ChannelDecl {
    pub kind: ChannelKind,
    pub targets: Vec<ChannelTarget>,
    pub action: Option<LexActionAst>,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub enum ChannelTarget {
    Ident(Ident),
    Literal {
        value: String,
        case_insensitive: bool,
        span: Span,
    },
    Regex {
        pattern: String,
        flags: String,
        span: Span,
    },
}

#[derive(Debug, Clone)]
pub struct TerminalDecl {
    pub is_fragment: bool,
    pub name: Ident,
    pub value: TerminalValue,
    pub action: Option<LexActionAst>,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub enum TerminalValue {
    Regex {
        pattern: String,
        flags: String,
        span: Span,
    },
    Literal {
        value: String,
        case_insensitive: bool,
        span: Span,
    },
}

#[derive(Debug, Clone)]
pub struct RuleDecl {
    pub is_start: bool,
    pub is_inline: bool,
    pub name: Ident,
    pub params: Vec<Ident>,
    pub body: RuleBody,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub enum RuleBody {
    Arms(Vec<Arm>),
    Precedence {
        atoms: Vec<Arm>,
        tiers: Vec<PrecTier>,
    },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum ExtentDir {
    Longest,
    Shortest,
}

#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct ArmDisambigAst {
    /// `Some((1, span))` for `@prefer`, `Some((-1, span))` for `@avoid`.
    pub rank: Option<(i8, Span)>,
    /// `Some((dir, field_ident, span))` for `@longest(field)` / `@shortest(field)`.
    pub extent: Option<(ExtentDir, Ident, Span)>,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct Arm {
    pub expr: SurfaceExpr,
    pub variant: Option<Ident>,
    pub disambig: Option<ArmDisambigAst>,
    pub span: Span,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TierFixity {
    Prefix,
    Postfix,
    Left,
    Right,
    Nonassoc,
}

#[derive(Debug, Clone)]
pub struct PrecTier {
    pub fixity: TierFixity,
    pub fixity_span: Span,
    pub arms: Vec<Arm>,
    pub span: Span,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RepeatKind {
    Optional,
    ZeroOrMore,
    OneOrMore,
}

#[derive(Debug, Clone)]
pub enum SurfaceExpr {
    Empty(Span),
    Literal {
        value: String,
        case_insensitive: bool,
        span: Span,
    },
    Regex {
        pattern: String,
        flags: String,
        span: Span,
    },
    Ident {
        name: Ident,
        args: Vec<SurfaceExpr>,
        span: Span,
    },
    Seq {
        items: Vec<SurfaceExpr>,
        span: Span,
    },
    Alt {
        arms: Vec<SurfaceExpr>,
        span: Span,
    },
    Group {
        inner: Box<SurfaceExpr>,
        span: Span,
    },
    Repeat {
        inner: Box<SurfaceExpr>,
        kind: RepeatKind,
        span: Span,
    },
    Label {
        name: Ident,
        expr: Box<SurfaceExpr>,
        span: Span,
    },
    And {
        inner: Box<SurfaceExpr>,
        span: Span,
    },
    Not {
        inner: Box<SurfaceExpr>,
        span: Span,
    },
    Adjacent(Span),
}

impl SurfaceExpr {
    pub fn span(&self) -> Span {
        match self {
            SurfaceExpr::Empty(s)
            | SurfaceExpr::Adjacent(s)
            | SurfaceExpr::Literal { span: s, .. }
            | SurfaceExpr::Regex { span: s, .. }
            | SurfaceExpr::Ident { span: s, .. }
            | SurfaceExpr::Seq { span: s, .. }
            | SurfaceExpr::Alt { span: s, .. }
            | SurfaceExpr::Group { span: s, .. }
            | SurfaceExpr::Repeat { span: s, .. }
            | SurfaceExpr::Label { span: s, .. }
            | SurfaceExpr::And { span: s, .. }
            | SurfaceExpr::Not { span: s, .. } => *s,
        }
    }
}
