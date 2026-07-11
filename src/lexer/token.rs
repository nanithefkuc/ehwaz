/// A token in the Ehwaz grammar schema source language.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Token {
    pub kind: TokenKind,
    pub text: String,
    pub span: Span,
}

impl Token {
    pub fn new(kind: TokenKind, text: impl Into<String>, span: Span) -> Self {
        Self {
            kind,
            text: text.into(),
            span,
        }
    }
}

/// Byte range within a source file.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Span {
    pub start: usize,
    pub end: usize,
}

impl Span {
    pub fn new(start: usize, end: usize) -> Self {
        Self { start, end }
    }

    pub fn empty(at: usize) -> Self {
        Self { start: at, end: at }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TokenKind {
    // Statement terminator, either explicit `;` or inserted by ASI.
    Semi,

    // Directives and annotations.
    Directive,
    Annotation,

    // Identifiers.
    Ident,      // lowercase rule name
    UpperIdent, // UPPERCASE terminal name

    // Literals.
    String,
    Regex,

    // EBNF operators.
    Pipe,
    Star,
    Plus,
    Question,
    LParen,
    RParen,

    // Rule definition separator.
    Equals,

    // Namespace separator in imports.
    Dot,

    // Label separator in rule bodies.
    Colon,

    // End of file.
    Eof,
}

impl TokenKind {
    /// Returns `true` if this token kind can start a new statement.
    ///
    /// Used by ASI to force statement termination before directives,
    /// annotations, and rule definitions.
    pub fn is_statement_starter(self) -> bool {
        matches!(
            self,
            TokenKind::Directive | TokenKind::Annotation | TokenKind::Ident
        )
    }
}
