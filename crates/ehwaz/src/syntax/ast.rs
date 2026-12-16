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
    Terminal(TerminalDecl),
    Rule(RuleDecl),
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
    pub span: Span,
}

#[derive(Debug, Clone)]
pub enum ChannelTarget {
    Ident(Ident),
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

#[derive(Debug, Clone)]
pub struct Arm {
    pub expr: SurfaceExpr,
    pub variant: Option<Ident>,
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
}

impl SurfaceExpr {
    pub fn span(&self) -> Span {
        match self {
            SurfaceExpr::Empty(s)
            | SurfaceExpr::Literal { span: s, .. }
            | SurfaceExpr::Regex { span: s, .. }
            | SurfaceExpr::Ident { span: s, .. }
            | SurfaceExpr::Seq { span: s, .. }
            | SurfaceExpr::Alt { span: s, .. }
            | SurfaceExpr::Group { span: s, .. }
            | SurfaceExpr::Repeat { span: s, .. }
            | SurfaceExpr::Label { span: s, .. } => *s,
        }
    }
}
