use super::surface::{
    Annotation, Directive, DirectiveValue, Expr, GrammarFile, ImportArg, Rule, Terminal,
};
use crate::lexer::lexer::{LexError, Lexer};
use crate::lexer::token::{Span, Token, TokenKind};
use thiserror::Error;

/// Errors that can occur during parsing.
#[derive(Debug, Error, Clone, PartialEq, Eq)]
pub enum ParseError {
    #[error(
        "unexpected token '{got:?}' at byte {pos} (line {line}, column {column}), expected {expected}"
    )]
    UnexpectedToken {
        got: TokenKind,
        expected: String,
        pos: usize,
        line: usize,
        column: usize,
    },
    #[error(
        "unexpected end of file at byte {pos} (line {line}, column {column}), expected {expected}"
    )]
    UnexpectedEof {
        expected: String,
        pos: usize,
        line: usize,
        column: usize,
    },
    #[error("lex error: {0}")]
    LexError(#[from] LexError),
    #[error("unknown directive '%{name}' at byte {pos} (line {line}, column {column})")]
    UnknownDirective {
        name: String,
        pos: usize,
        line: usize,
        column: usize,
    },
    #[error("invalid import argument at byte {pos} (line {line}, column {column})")]
    InvalidImportArg {
        pos: usize,
        line: usize,
        column: usize,
    },
    #[error("empty expression at byte {pos} (line {line}, column {column})")]
    EmptyExpression {
        pos: usize,
        line: usize,
        column: usize,
    },
}

/// Parser for the Ehwaz grammar schema language.
pub struct Parser {
    source: String,
    tokens: Vec<Token>,
    pos: usize,
}

impl Parser {
    pub fn new() -> Self {
        Self {
            source: String::new(),
            tokens: Vec::new(),
            pos: 0,
        }
    }

    /// Parse a grammar file from source text.
    pub fn parse(&mut self, source: &str) -> Result<GrammarFile, ParseError> {
        self.source = source.to_string();
        self.tokens = Lexer::new(source).lex()?;
        self.pos = 0;
        self.parse_grammar_file()
    }

    fn parse_grammar_file(&mut self) -> Result<GrammarFile, ParseError> {
        let mut file = GrammarFile::default();

        while !self.at(TokenKind::Eof) {
            match self.peek_kind() {
                TokenKind::Directive => file.directives.push(self.parse_directive()?),
                TokenKind::Annotation => file.annotations.push(self.parse_annotation()?),
                TokenKind::UpperIdent => file.terminals.push(self.parse_terminal_definition()?),
                TokenKind::Ident => file.rules.push(self.parse_rule_definition()?),
                TokenKind::Semi => {
                    // Skip stray semicolons.
                    self.advance();
                }
                _ => {
                    let tok = self.peek();
                    return Err(self.unexpected_token(
                        tok,
                        "directive, annotation, terminal definition, or rule definition"
                            .to_string(),
                    ));
                }
            }
        }

        Ok(file)
    }

    fn parse_directive(&mut self) -> Result<Directive, ParseError> {
        let tok = self.consume(TokenKind::Directive)?;
        let name = tok.text.trim_start_matches('%').to_string();
        let span = tok.span;

        let value = match name.as_str() {
            "grammar" => DirectiveValue::Ident(self.consume_ident_text()?.text),
            "start" => DirectiveValue::Ident(self.consume_ident_text()?.text),
            "type" => DirectiveValue::Ident(self.consume_ident_text()?.text),
            "skip" => {
                if self.peek_kind() == TokenKind::UpperIdent {
                    DirectiveValue::Ident(self.consume_ident_text()?.text)
                } else if self.peek_kind() == TokenKind::Regex {
                    DirectiveValue::Regex(self.consume(TokenKind::Regex)?.text)
                } else {
                    let tok = self.peek();
                    return Err(
                        self.unexpected_token(tok, "terminal name or regex literal".to_string())
                    );
                }
            }
            _ => return Err(self.unknown_directive(name, span.start)),
        };

        self.consume(TokenKind::Semi)?;
        Ok(Directive { name, value, span })
    }

    fn parse_annotation(&mut self) -> Result<Annotation, ParseError> {
        let tok = self.consume(TokenKind::Annotation)?;
        let name = tok.text.trim_start_matches('@').to_string();
        let span = tok.span;

        let arg = if name == "import" {
            self.parse_import_arg()?
        } else {
            // For MVP, unknown annotations are rejected later. The parser
            // consumes the remainder of the statement as a fallback.
            let mut parts = Vec::new();
            while !self.at(TokenKind::Semi) && !self.at(TokenKind::Eof) {
                parts.push(self.advance().text);
            }
            ImportArg::Symbol(parts)
        };

        self.consume(TokenKind::Semi)?;
        Ok(Annotation { name, arg, span })
    }

    fn parse_import_arg(&mut self) -> Result<ImportArg, ParseError> {
        if self.peek_kind() == TokenKind::String {
            let tok = self.consume(TokenKind::String)?;
            return Ok(ImportArg::File(tok.text));
        }

        if self.peek_kind() == TokenKind::Ident || self.peek_kind() == TokenKind::UpperIdent {
            let mut parts = vec![self.advance().text];
            while self.at(TokenKind::Dot) {
                self.advance();
                let next = self.peek();
                if next.kind != TokenKind::Ident && next.kind != TokenKind::UpperIdent {
                    return Err(self.invalid_import_arg(next.span.start));
                }
                parts.push(self.advance().text);
            }
            return Ok(ImportArg::Symbol(parts));
        }

        let tok = self.peek();
        Err(self.invalid_import_arg(tok.span.start))
    }

    fn parse_terminal_definition(&mut self) -> Result<Terminal, ParseError> {
        let name_tok = self.consume(TokenKind::UpperIdent)?;
        let name = name_tok.text;
        let start = name_tok.span.start;
        self.consume(TokenKind::Equals)?;
        let expr = self.parse_expression()?;
        let end = self.consume(TokenKind::Semi)?.span.end;
        Ok(Terminal {
            name,
            expr,
            span: Span::new(start, end),
        })
    }

    fn parse_rule_definition(&mut self) -> Result<Rule, ParseError> {
        let name_tok = self.consume(TokenKind::Ident)?;
        let name = name_tok.text;
        let start = name_tok.span.start;
        self.consume(TokenKind::Equals)?;
        let expr = self.parse_expression()?;
        let end = self.consume(TokenKind::Semi)?.span.end;
        Ok(Rule {
            name,
            expr,
            span: Span::new(start, end),
        })
    }

    fn parse_expression(&mut self) -> Result<Expr, ParseError> {
        self.parse_alternative()
    }

    fn parse_alternative(&mut self) -> Result<Expr, ParseError> {
        let first = self.parse_sequence()?;
        let mut arms = vec![first];
        let start = arms[0].span.start;

        while self.at(TokenKind::Pipe) {
            self.advance();
            arms.push(self.parse_sequence()?);
        }

        let end = arms.last().unwrap().span.end;
        if arms.len() == 1 {
            Ok(arms.into_iter().next().unwrap())
        } else {
            Ok(Expr::alternative(arms, Span::new(start, end)))
        }
    }

    fn parse_sequence(&mut self) -> Result<Expr, ParseError> {
        let start = self.peek().span.start;
        let mut items = Vec::new();

        while !self.at_sequence_end() {
            items.push(self.parse_postfix()?);
        }

        if items.is_empty() {
            return Err(self.empty_expression(start));
        }

        let end = items.last().unwrap().span.end;
        if items.len() == 1 {
            Ok(items.into_iter().next().unwrap())
        } else {
            Ok(Expr::sequence(items, Span::new(start, end)))
        }
    }

    fn at_sequence_end(&self) -> bool {
        matches!(
            self.peek_kind(),
            TokenKind::Semi
                | TokenKind::Eof
                | TokenKind::Pipe
                | TokenKind::RParen
                | TokenKind::Annotation
                | TokenKind::Directive
        )
    }

    fn parse_postfix(&mut self) -> Result<Expr, ParseError> {
        // Check for label: `Ident ':' postfix`
        if self.peek_kind() == TokenKind::Ident {
            let saved_pos = self.pos;
            let label_tok = self.advance();
            if self.at(TokenKind::Colon) {
                self.advance(); // consume ':'
                let body = self.parse_postfix()?;
                let span = Span::new(label_tok.span.start, body.span.end);
                return Ok(Expr::label(label_tok.text, body, span));
            }
            // Not a label — rewind and parse as a plain rule reference.
            self.pos = saved_pos;
        }

        let mut expr = self.parse_primary()?;

        while let Some((min, max)) = self.match_repetition_op() {
            let start = expr.span.start;
            let end = self.previous().span.end;
            expr = Expr::repeat(expr, min, max, Span::new(start, end));
        }

        Ok(expr)
    }

    fn match_repetition_op(&mut self) -> Option<(u32, Option<u32>)> {
        if self.at(TokenKind::Star) {
            self.advance();
            Some((0, None))
        } else if self.at(TokenKind::Plus) {
            self.advance();
            Some((1, None))
        } else if self.at(TokenKind::Question) {
            self.advance();
            Some((0, Some(1)))
        } else {
            None
        }
    }

    fn parse_primary(&mut self) -> Result<Expr, ParseError> {
        let tok = self.peek();
        let span = tok.span;

        match tok.kind {
            TokenKind::String => {
                self.advance();
                Ok(Expr::string_literal(tok.text, span))
            }
            TokenKind::UpperIdent => {
                self.advance();
                Ok(Expr::terminal(tok.text, span))
            }
            TokenKind::Ident => {
                self.advance();
                Ok(Expr::rule(tok.text, span))
            }
            TokenKind::Regex => {
                self.advance();
                Ok(Expr::regex_literal(tok.text, span))
            }
            TokenKind::LParen => {
                self.advance();
                let expr = self.parse_alternative()?;
                let end = self.consume(TokenKind::RParen)?.span.end;
                Ok(Expr::new(expr.kind, Span::new(span.start, end)))
            }
            _ => Err(self.unexpected_token(
                tok,
                "terminal reference, rule reference, string literal, regex literal, or group"
                    .to_string(),
            )),
        }
    }

    // --- Token cursor helpers ---

    fn peek(&self) -> Token {
        self.tokens.get(self.pos).cloned().unwrap_or_else(|| {
            self.tokens
                .last()
                .cloned()
                .unwrap_or_else(|| Token::new(TokenKind::Eof, "", Span::empty(0)))
        })
    }

    fn peek_kind(&self) -> TokenKind {
        self.peek().kind
    }

    fn previous(&self) -> Token {
        self.tokens
            .get(self.pos.saturating_sub(1))
            .cloned()
            .unwrap_or_else(|| Token::new(TokenKind::Eof, "", Span::empty(0)))
    }

    fn at(&self, kind: TokenKind) -> bool {
        self.peek_kind() == kind
    }

    fn advance(&mut self) -> Token {
        let tok = self.peek();
        if tok.kind != TokenKind::Eof {
            self.pos += 1;
        }
        tok
    }

    fn consume(&mut self, kind: TokenKind) -> Result<Token, ParseError> {
        if self.at(kind) {
            Ok(self.advance())
        } else {
            let tok = self.peek();
            if tok.kind == TokenKind::Eof {
                Err(self.unexpected_eof(format!("{kind:?}")))
            } else {
                Err(self.unexpected_token(tok, format!("{kind:?}")))
            }
        }
    }

    fn consume_ident_text(&mut self) -> Result<Token, ParseError> {
        let tok = self.peek();
        if tok.kind == TokenKind::Ident || tok.kind == TokenKind::UpperIdent {
            Ok(self.advance())
        } else {
            Err(self.unexpected_token(tok, "identifier".to_string()))
        }
    }

    fn unexpected_token(&self, tok: Token, expected: String) -> ParseError {
        let (line, column) = self.line_column(tok.span.start);
        ParseError::UnexpectedToken {
            got: tok.kind,
            expected,
            pos: tok.span.start,
            line,
            column,
        }
    }

    fn unexpected_eof(&self, expected: String) -> ParseError {
        let pos = self.peek().span.start;
        let (line, column) = self.line_column(pos);
        ParseError::UnexpectedEof {
            expected,
            pos,
            line,
            column,
        }
    }

    fn unknown_directive(&self, name: String, pos: usize) -> ParseError {
        let (line, column) = self.line_column(pos);
        ParseError::UnknownDirective {
            name,
            pos,
            line,
            column,
        }
    }

    fn invalid_import_arg(&self, pos: usize) -> ParseError {
        let (line, column) = self.line_column(pos);
        ParseError::InvalidImportArg { pos, line, column }
    }

    fn empty_expression(&self, pos: usize) -> ParseError {
        let (line, column) = self.line_column(pos);
        ParseError::EmptyExpression { pos, line, column }
    }

    fn line_column(&self, pos: usize) -> (usize, usize) {
        let capped = pos.min(self.source.len());
        let mut line = 1usize;
        let mut column = 1usize;

        for ch in self.source[..capped].chars() {
            if ch == '\n' {
                line += 1;
                column = 1;
            } else {
                column += 1;
            }
        }

        (line, column)
    }
}

impl Default for Parser {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn parse(source: &str) -> Result<GrammarFile, ParseError> {
        Parser::new().parse(source)
    }

    #[test]
    fn parse_arith_grammar() {
        let source = r#"
%grammar Arith
%start expr
%skip WHITESPACE

@import std.NUMBER
@import std.WHITESPACE

expr   = term (("+" | "-") term)*
term   = factor (("*" | "/") factor)*
factor = NUMBER | "(" expr ")"
"#;
        let file = parse(source).unwrap();
        assert_eq!(file.directives.len(), 3);
        assert_eq!(file.annotations.len(), 2);
        assert_eq!(file.rules.len(), 3);
        assert!(file.terminals.is_empty());
    }

    #[test]
    fn parse_json_grammar() {
        let source = r#"
%grammar Json
%start value
%skip WHITESPACE

@import std.NUMBER
@import std.WHITESPACE

value = object
      | array
      | STRING
      | NUMBER
      | "true"
      | "false"
      | "null"

object = "{" (pair ("," pair)*)? "}"
pair   = STRING ":" value
array  = "[" (value ("," value)*)? "]"

STRING = /"(?:[^"\\]|\\.)*"/
"#;
        let file = parse(source).unwrap();
        assert_eq!(file.directives.len(), 3);
        assert_eq!(file.annotations.len(), 2);
        assert_eq!(file.rules.len(), 4);
        assert_eq!(file.terminals.len(), 1);
    }

    #[test]
    fn parse_terminal_with_regex() {
        let source = "NUMBER = /[0-9]+/;";
        let file = parse(source).unwrap();
        assert_eq!(file.terminals.len(), 1);
        assert_eq!(file.terminals[0].name, "NUMBER");
    }

    #[test]
    fn parse_import_file() {
        let source = r#"@import "common/terminals.ehwaz";"#;
        let file = parse(source).unwrap();
        assert_eq!(file.annotations.len(), 1);
        match &file.annotations[0].arg {
            ImportArg::File(path) => assert_eq!(path, "common/terminals.ehwaz"),
            _ => panic!("expected file import"),
        }
    }

    #[test]
    fn parse_repetition_operators() {
        let source = "list = item (\",\" item)*;";
        let file = parse(source).unwrap();
        assert_eq!(file.rules.len(), 1);
    }

    #[test]
    fn parse_error_reports_line_and_column() {
        let source = "%grammar Test\nexpr = NUMBER\n%oops x\n";
        let err = parse(source).unwrap_err();

        match err {
            ParseError::UnexpectedToken { line, column, .. }
            | ParseError::UnknownDirective { line, column, .. }
            | ParseError::InvalidImportArg { line, column, .. }
            | ParseError::EmptyExpression { line, column, .. } => {
                assert_eq!(line, 3);
                assert_eq!(column, 1);
            }
            ParseError::UnexpectedEof { line, column, .. } => {
                assert_eq!(line, 3);
                assert_eq!(column, 1);
            }
            ParseError::LexError(other) => panic!("unexpected lex error: {other:?}"),
        }
    }
}
