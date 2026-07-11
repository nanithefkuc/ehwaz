use crate::lexer::token::Span;

/// Surface IR for a parsed Ehwaz grammar file.
///
/// This representation is close to the source syntax and preserves
/// source-order declarations. It is produced by the parser and consumed by the
/// canonicalizer.
#[derive(Debug, Clone, Default)]
pub struct GrammarFile {
    pub directives: Vec<Directive>,
    pub annotations: Vec<Annotation>,
    pub rules: Vec<Rule>,
    pub terminals: Vec<Terminal>,
}

#[derive(Debug, Clone)]
pub struct Directive {
    pub name: String,
    pub value: DirectiveValue,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub enum DirectiveValue {
    Ident(String),
    Regex(String),
}

#[derive(Debug, Clone)]
pub struct Annotation {
    pub name: String,
    pub arg: ImportArg,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub enum ImportArg {
    Symbol(Vec<String>),
    File(String),
}

#[derive(Debug, Clone)]
pub struct Rule {
    pub name: String,
    pub expr: Expr,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct Terminal {
    pub name: String,
    pub expr: Expr,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct Expr {
    pub kind: ExprKind,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub enum ExprKind {
    Empty,
    /// Reference to a named terminal symbol (UPPERCASE identifier).
    Terminal(String),
    /// String literal used in expressions and terminal definitions.
    StringLiteral(String),
    /// Regex literal used in terminal definitions.
    RegexLiteral(String),
    Rule(String),
    Sequence(Vec<Expr>),
    Alternative(Vec<Expr>),
    Repeat(Box<Expr>, u32, Option<u32>),
    Annotation(String, Vec<String>, Box<Expr>),
    /// A named label on a sub-expression, e.g. `left:term`.
    /// The label name is the first field, the labeled expression is the second.
    Label(String, Box<Expr>),
}

impl Expr {
    pub fn new(kind: ExprKind, span: Span) -> Self {
        Self { kind, span }
    }

    pub fn empty(span: Span) -> Self {
        Self::new(ExprKind::Empty, span)
    }

    pub fn terminal(name: impl Into<String>, span: Span) -> Self {
        Self::new(ExprKind::Terminal(name.into()), span)
    }

    pub fn string_literal(value: impl Into<String>, span: Span) -> Self {
        Self::new(ExprKind::StringLiteral(value.into()), span)
    }

    pub fn regex_literal(value: impl Into<String>, span: Span) -> Self {
        Self::new(ExprKind::RegexLiteral(value.into()), span)
    }

    pub fn rule(name: impl Into<String>, span: Span) -> Self {
        Self::new(ExprKind::Rule(name.into()), span)
    }

    pub fn sequence(items: Vec<Expr>, span: Span) -> Self {
        Self::new(ExprKind::Sequence(items), span)
    }

    pub fn alternative(arms: Vec<Expr>, span: Span) -> Self {
        Self::new(ExprKind::Alternative(arms), span)
    }

    pub fn repeat(body: Expr, min: u32, max: Option<u32>, span: Span) -> Self {
        Self::new(ExprKind::Repeat(Box::new(body), min, max), span)
    }

    pub fn label(name: impl Into<String>, body: Expr, span: Span) -> Self {
        Self::new(ExprKind::Label(name.into(), Box::new(body)), span)
    }
}
