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

    // Block delimiters and separators for directive/annotation blocks.
    LBrace,
    RBrace,
    Comma,

    // Brackets for selectors in @field, e.g. expr[0].
    LBracket,
    RBracket,

    // Integer literal, e.g. `2` in `%type LL(2)`.
    Integer,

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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn token_new_stores_fields() {
        let span = Span::new(0, 5);
        let token = Token::new(TokenKind::Ident, "hello", span);
        assert_eq!(token.kind, TokenKind::Ident);
        assert_eq!(token.text, "hello");
        assert_eq!(token.span, span);
    }

    #[test]
    fn token_new_accepts_string_into() {
        let span = Span::new(0, 5);
        let token = Token::new(TokenKind::String, String::from("world"), span);
        assert_eq!(token.text, "world");
    }

    #[test]
    fn span_new_stores_positions() {
        let span = Span::new(3, 7);
        assert_eq!(span.start, 3);
        assert_eq!(span.end, 7);
    }

    #[test]
    fn span_empty_has_zero_width() {
        let span = Span::empty(5);
        assert_eq!(span.start, 5);
        assert_eq!(span.end, 5);
    }

    #[test]
    fn is_statement_starter_returns_true_for_directive() {
        assert!(TokenKind::Directive.is_statement_starter());
    }

    #[test]
    fn is_statement_starter_returns_true_for_annotation() {
        assert!(TokenKind::Annotation.is_statement_starter());
    }

    #[test]
    fn is_statement_starter_returns_true_for_ident() {
        assert!(TokenKind::Ident.is_statement_starter());
    }

    #[test]
    fn is_statement_starter_returns_false_for_upper_ident() {
        assert!(!TokenKind::UpperIdent.is_statement_starter());
    }

    #[test]
    fn is_statement_starter_returns_false_for_semi() {
        assert!(!TokenKind::Semi.is_statement_starter());
    }

    #[test]
    fn is_statement_starter_returns_false_for_string() {
        assert!(!TokenKind::String.is_statement_starter());
    }

    #[test]
    fn is_statement_starter_returns_false_for_regex() {
        assert!(!TokenKind::Regex.is_statement_starter());
    }

    #[test]
    fn is_statement_starter_returns_false_for_operators() {
        assert!(!TokenKind::Pipe.is_statement_starter());
        assert!(!TokenKind::Star.is_statement_starter());
        assert!(!TokenKind::Plus.is_statement_starter());
        assert!(!TokenKind::Question.is_statement_starter());
        assert!(!TokenKind::LParen.is_statement_starter());
        assert!(!TokenKind::RParen.is_statement_starter());
        assert!(!TokenKind::Equals.is_statement_starter());
        assert!(!TokenKind::LBrace.is_statement_starter());
        assert!(!TokenKind::RBrace.is_statement_starter());
        assert!(!TokenKind::Comma.is_statement_starter());
        assert!(!TokenKind::LBracket.is_statement_starter());
        assert!(!TokenKind::RBracket.is_statement_starter());
        assert!(!TokenKind::Integer.is_statement_starter());
        assert!(!TokenKind::Eof.is_statement_starter());
    }
}
