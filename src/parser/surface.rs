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
    OpBlock(Vec<OpGroup>),
    /// %type directive with optional lookahead, e.g. `%type LL(2)`.
    TypeSpec {
        family: String,
        k: Option<u32>,
    },
    /// %version directive, e.g. `%version 1`.
    Integer(u32),
}

#[derive(Debug, Clone)]
pub struct Annotation {
    pub name: String,
    pub arg: AnnotationArg,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub enum AnnotationArg {
    Symbol(Vec<String>),
    File(String),
    /// Integer argument, used by `@since(N)` and `@deprecated(N)`.
    Integer(u32),
    /// Rule target for `@inline <rule-name>`. Suppresses CST node wrapper for the target rule.
    Inline(String),
    /// `@expect <rule-name> "message"` supplies a custom diagnostic for parse failures related to the target rule.
    Expect {
        target: String,
        message: String,
    },
    /// `@node <rule> PascalName` — declares an AST node type for the rule (overrides default RuleNameNode).
    Node {
        target: String,
        name: String,
    },
    /// `@field <rule> { name: ..., from: ..., ... }` — field override/declaration.
    /// spec holds key-value pairs (values as their source text).
    Field {
        target: String,
        spec: Vec<(String, String)>,
    },
    /// `@trivia TERMINAL` — marks a terminal as trivia (kept in CST, optional in AST via --keep-trivia).
    Trivia(String),
    /// `@list <rule> { separator: "...", allowTrailing: bool }` — declares list pattern.
    List {
        target: String,
        spec: Vec<(String, String)>,
    },
    /// `@pratt <rule>` — marks a rule for Pratt (precedence-climbing) lowering.
    Pratt(String),
}

/// An operator group declared by `%op { ... }`.
#[derive(Debug, Clone)]
pub struct OpGroup {
    /// The group name, e.g. "infix", "prefix", "postfix", or a custom name.
    pub name: String,
    /// Token spelling → operator mapping.
    pub mappings: Vec<OpMapping>,
    /// Group-level default binding power (0 if unset).
    pub binding_power: u32,
    /// Group-level default associativity: "left", "right", or "none".
    pub associativity: String,
    /// Fixity: "infix", "prefix", or "postfix". Defaults to the group name.
    pub fixity: String,
}

/// A single operator mapping within an `%op` group.
#[derive(Debug, Clone)]
pub struct OpMapping {
    /// The token spelling, e.g. "+".
    pub spelling: String,
    /// The operator variant name, e.g. "Add".
    pub op_name: String,
    /// Per-operator binding power override (None = inherit group default).
    pub binding_power: Option<u32>,
    /// Per-operator associativity override (None = inherit group default).
    pub associativity: Option<String>,
}

/// Directive value for `%op { ... }`.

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
    /// Postfix `@op` annotation on an expression, e.g. `"+"@op` or `("+"|"-")@op`.
    /// The optional String is the group name for `@op(name)`; None for bare `@op`.
    OpAnnotation(Option<String>, Box<Expr>),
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

    pub fn op_annotation(group: Option<String>, body: Expr, span: Span) -> Self {
        Self::new(ExprKind::OpAnnotation(group, Box::new(body)), span)
    }
}
