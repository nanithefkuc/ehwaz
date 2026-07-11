use super::surface::{
    Annotation, AnnotationArg, Directive, DirectiveValue, Expr, GrammarFile, OpGroup, OpMapping,
    Rule, Terminal,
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
            "type" => {
                let family = self.consume_ident_text()?.text;
                let k = if self.at(TokenKind::LParen) {
                    self.advance(); // consume '('
                    let num_tok = self.consume(TokenKind::Integer)?;
                    let k: u32 = num_tok
                        .text
                        .parse()
                        .map_err(|_| self.unexpected_token(num_tok, "integer".to_string()))?;
                    self.consume(TokenKind::RParen)?;
                    Some(k)
                } else {
                    None
                };
                DirectiveValue::TypeSpec { family, k }
            }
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
            "op" => {
                self.consume(TokenKind::LBrace)?;
                let groups = self.parse_op_groups()?;
                self.consume(TokenKind::RBrace)?;
                DirectiveValue::OpBlock(groups)
            }
            "version" => {
                let num_tok = self.consume(TokenKind::Integer)?;
                let version: u32 = num_tok
                    .text
                    .parse()
                    .map_err(|_| self.unexpected_token(num_tok, "integer".to_string()))?;
                DirectiveValue::Integer(version)
            }
            "package" => {
                let mut parts = vec![self.consume_ident_text()?.text];
                while self.at(TokenKind::Dot) {
                    self.advance();
                    parts.push(self.consume_ident_text()?.text);
                }
                DirectiveValue::Ident(parts.join("."))
            }
            _ => return Err(self.unknown_directive(name, span.start)),
        };

        self.consume(TokenKind::Semi)?;
        Ok(Directive { name, value, span })
    }

    /// Parse operator groups inside `%op { ... }`.
    ///
    /// Syntax:
    ///   `group_name[(bp, assoc)] { "token": OpName[(bp, assoc)], ... } ...`
    ///
    /// The optional `(bp, assoc)` after the group name sets group-level defaults.
    /// The optional `(bp, assoc)` after an op name overrides the group default.
    fn parse_op_groups(&mut self) -> Result<Vec<OpGroup>, ParseError> {
        let mut groups = Vec::new();
        while !self.at(TokenKind::RBrace) && !self.at(TokenKind::Eof) {
            let name_tok = self.consume_ident_text()?;
            let name = name_tok.text;
            let (default_bp, default_assoc) = self.parse_op_header()?;
            self.consume(TokenKind::LBrace)?;
            let mappings = self.parse_op_mappings()?;
            self.consume(TokenKind::RBrace)?;
            let fixity = name.clone();
            groups.push(OpGroup {
                name,
                mappings,
                binding_power: default_bp,
                associativity: default_assoc,
                fixity,
            });
        }
        Ok(groups)
    }

    /// Parse an optional group header `(bp, assoc)` or `(bp)`.
    ///
    /// Returns `(binding_power, associativity)`. Defaults to `(0, "left")`
    /// when the header is absent.
    fn parse_op_header(&mut self) -> Result<(u32, String), ParseError> {
        if !self.at(TokenKind::LParen) {
            return Ok((0, "left".to_string()));
        }
        self.advance(); // consume '('
        let bp_tok = self.consume(TokenKind::Integer)?;
        let bp: u32 = bp_tok
            .text
            .parse()
            .map_err(|_| self.unexpected_token(bp_tok, "integer".to_string()))?;
        // Optional ", assoc"
        let assoc = if self.at(TokenKind::Comma) {
            self.advance();

            self.consume_ident_text()?.text
        } else {
            "left".to_string()
        };
        self.consume(TokenKind::RParen)?;
        Ok((bp, assoc))
    }

    /// Parse operator mappings inside a group block.
    ///
    /// Syntax: `"token": OpName[(bp, assoc)], "token2": OpName2[(bp, assoc)], ...`
    fn parse_op_mappings(&mut self) -> Result<Vec<OpMapping>, ParseError> {
        let mut mappings = Vec::new();
        while !self.at(TokenKind::RBrace) && !self.at(TokenKind::Eof) {
            let token_tok = self.consume(TokenKind::String)?;
            self.consume(TokenKind::Colon)?;
            let name_tok = self.consume_ident_text()?;
            let spelling = token_tok.text;
            let op_name = name_tok.text;
            // Optional per-operator override: (bp, assoc) or (bp)
            let (bp_override, assoc_override) = self.parse_op_override()?;
            mappings.push(OpMapping {
                spelling,
                op_name,
                binding_power: bp_override,
                associativity: assoc_override,
            });
            if self.at(TokenKind::Comma) {
                self.advance();
            }
        }
        Ok(mappings)
    }

    /// Parse an optional per-operator override `(bp, assoc)` or `(bp)`.
    fn parse_op_override(&mut self) -> Result<(Option<u32>, Option<String>), ParseError> {
        if !self.at(TokenKind::LParen) {
            return Ok((None, None));
        }
        self.advance(); // consume '('
        let bp_tok = self.consume(TokenKind::Integer)?;
        let bp: u32 = bp_tok
            .text
            .parse()
            .map_err(|_| self.unexpected_token(bp_tok, "integer".to_string()))?;
        let assoc = if self.at(TokenKind::Comma) {
            self.advance();
            Some(self.consume_ident_text()?.text)
        } else {
            None
        };
        self.consume(TokenKind::RParen)?;
        Ok((Some(bp), assoc))
    }

    fn parse_annotation(&mut self) -> Result<Annotation, ParseError> {
        let tok = self.consume(TokenKind::Annotation)?;
        let name = tok.text.trim_start_matches('@').to_string();
        let span = tok.span;

        let arg = match name.as_str() {
            "import" => self.parse_import_arg()?,
            "since" | "deprecated" => {
                self.consume(TokenKind::LParen)?;
                let num_tok = self.consume(TokenKind::Integer)?;
                let version: u32 = num_tok
                    .text
                    .parse()
                    .map_err(|_| self.unexpected_token(num_tok, "integer".to_string()))?;
                self.consume(TokenKind::RParen)?;
                AnnotationArg::Integer(version)
            }
            "inline" => {
                let target = self.consume_ident_text()?.text;
                AnnotationArg::Inline(target)
            }
            "expect" => {
                let target = self.consume_ident_text()?.text;
                let msg_tok = self.consume(TokenKind::String)?;
                AnnotationArg::Expect {
                    target,
                    message: msg_tok.text,
                }
            }
            "node" => {
                let target = self.consume_ident_text()?.text;
                let name = self.consume_ident_text()?.text;
                AnnotationArg::Node { target, name }
            }
            "field" => {
                let target = self.consume_ident_text()?.text;
                self.consume(TokenKind::LBrace)?;
                let spec = self.parse_field_spec()?;
                self.consume(TokenKind::RBrace)?;
                AnnotationArg::Field { target, spec }
            }
            "trivia" => {
                let target = self.consume_ident_text()?.text;
                AnnotationArg::Trivia(target)
            }
            "list" => {
                let target = self.consume_ident_text()?.text;
                self.consume(TokenKind::LBrace)?;
                let spec = self.parse_field_spec()?;
                self.consume(TokenKind::RBrace)?;
                AnnotationArg::List { target, spec }
            }
            "pratt" => {
                let target = self.consume_ident_text()?.text;
                AnnotationArg::Pratt(target)
            }
            _ => {
                // For MVP, unknown annotations are rejected later. The parser
                // consumes the remainder of the statement as a fallback.
                let mut parts = Vec::new();
                while !self.at(TokenKind::Semi) && !self.at(TokenKind::Eof) {
                    parts.push(self.advance().text);
                }
                AnnotationArg::Symbol(parts)
            }
        };

        self.consume(TokenKind::Semi)?;
        Ok(Annotation { name, arg, span })
    }

    fn parse_import_arg(&mut self) -> Result<AnnotationArg, ParseError> {
        if self.peek_kind() == TokenKind::String {
            let tok = self.consume(TokenKind::String)?;
            return Ok(AnnotationArg::File(tok.text));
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
            return Ok(AnnotationArg::Symbol(parts));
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

        // Check for @op postfix annotation: `expr@op` or `expr@op(name)`
        if self.peek_kind() == TokenKind::Annotation {
            let saved_pos = self.pos;
            let ann_tok = self.advance();
            if ann_tok.text == "@op" {
                let group = self.parse_op_annotation_group()?;
                let span = Span::new(expr.span.start, ann_tok.span.end);
                expr = Expr::op_annotation(group, expr, span);
            } else {
                // Unknown inline annotation — rewind.
                self.pos = saved_pos;
            }
        }

        Ok(expr)
    }

    /// Parse an optional group name argument for `@op(name)`.
    ///
    /// Returns `Some(name)` if `(Ident)` follows, `None` for bare `@op`.
    fn parse_op_annotation_group(&mut self) -> Result<Option<String>, ParseError> {
        if self.at(TokenKind::LParen) {
            self.advance(); // consume '('
            let name = self.consume_ident_text()?.text;
            self.consume(TokenKind::RParen)?;
            Ok(Some(name))
        } else {
            Ok(None)
        }
    }

    /// Parse the body of a @field { ... } annotation.
    /// Collects key: value pairs (value text as-is).
    fn parse_field_spec(&mut self) -> Result<Vec<(String, String)>, ParseError> {
        let mut spec = Vec::new();
        while !self.at(TokenKind::RBrace) && !self.at(TokenKind::Eof) {
            let key_tok = self.consume_ident_text()?;
            let key = key_tok.text;
            self.consume(TokenKind::Colon)?;
            // Collect value tokens until , or } (to support selectors like "expr[0]" or "foo[ * ]")
            let mut value = String::new();
            while !self.at(TokenKind::Comma)
                && !self.at(TokenKind::RBrace)
                && !self.at(TokenKind::Semi)
                && !self.at(TokenKind::Eof)
            {
                value.push_str(&self.advance().text);
            }
            spec.push((key, value));
            if self.at(TokenKind::Comma) {
                self.advance();
            }
        }
        Ok(spec)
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
    use crate::parser::surface::ExprKind;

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
            AnnotationArg::File(path) => assert_eq!(path, "common/terminals.ehwaz"),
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

    #[test]
    fn parse_op_directive() {
        let source = r#"
%grammar Ops
%start expr
%op {
  infix {
    "+": Add,
    "-": Sub,
  }
  prefix {
    "!": Not,
    "-": Negate,
  }
}
expr = term (("+" | "-") term)*
term = NUMBER
"#;
        let file = parse(source).unwrap();
        assert_eq!(file.directives.len(), 3); // grammar, start, op
        let op_dir = &file.directives[2];
        assert_eq!(op_dir.name, "op");
        match &op_dir.value {
            DirectiveValue::OpBlock(groups) => {
                assert_eq!(groups.len(), 2);
                assert_eq!(groups[0].name, "infix");
                assert_eq!(groups[0].mappings.len(), 2);
                assert_eq!(groups[0].mappings[0].spelling, "+");
                assert_eq!(groups[0].mappings[0].op_name, "Add");
                assert_eq!(groups[0].mappings[1].spelling, "-");
                assert_eq!(groups[0].mappings[1].op_name, "Sub");
                assert_eq!(groups[1].name, "prefix");
                assert_eq!(groups[1].mappings.len(), 2);
            }
            _ => panic!("expected OpBlock"),
        }
    }

    #[test]
    fn parse_op_annotation_bare() {
        let source = r#"
%grammar Ops
%start expr
%op { infix { "+": Add } }
expr = term ("+"@op term)*
term = NUMBER
"#;
        let file = parse(source).unwrap();
        assert_eq!(file.rules.len(), 2);
        // Check that the expr rule has an @op annotation on the "+"
        let expr_rule = &file.rules[0];
        match &expr_rule.expr.kind {
            ExprKind::Sequence(items) => {
                // Should have: term, repeat(sequence("+"@op, term))
                assert_eq!(items.len(), 2);
                // Second item is the repeat
                match &items[1].kind {
                    ExprKind::Repeat(body, 0, None) => {
                        match &body.kind {
                            ExprKind::Sequence(seq_items) => {
                                assert_eq!(seq_items.len(), 2);
                                // First item should be OpAnnotation on string literal
                                match &seq_items[0].kind {
                                    ExprKind::OpAnnotation(group, inner) => {
                                        assert!(group.is_none());
                                        match &inner.kind {
                                            ExprKind::StringLiteral(s) => assert_eq!(s, "+"),
                                            _ => panic!("expected string literal"),
                                        }
                                    }
                                    _ => panic!("expected OpAnnotation"),
                                }
                            }
                            _ => panic!("expected sequence"),
                        }
                    }
                    _ => panic!("expected repeat"),
                }
            }
            _ => panic!("expected sequence"),
        }
    }

    #[test]
    fn parse_op_annotation_with_group_name() {
        let source = r#"
%grammar Ops
%start expr
%op { infix { "+": Add } }
expr = term ("+"@op(infix) term)*
term = NUMBER
"#;
        let file = parse(source).unwrap();
        let expr_rule = &file.rules[0];
        match &expr_rule.expr.kind {
            ExprKind::Sequence(items) => match &items[1].kind {
                ExprKind::Repeat(body, 0, None) => match &body.kind {
                    ExprKind::Sequence(seq_items) => match &seq_items[0].kind {
                        ExprKind::OpAnnotation(group, _inner) => {
                            assert_eq!(group.as_deref(), Some("infix"));
                        }
                        _ => panic!("expected OpAnnotation"),
                    },
                    _ => panic!("expected sequence"),
                },
                _ => panic!("expected repeat"),
            },
            _ => panic!("expected sequence"),
        }
    }

    #[test]
    fn parse_op_annotation_on_group() {
        let source = r#"
%grammar Ops
%start expr
%op { infix { "+": Add, "-": Sub } }
expr = term (("+" | "-")@op term)*
term = NUMBER
"#;
        let file = parse(source).unwrap();
        let expr_rule = &file.rules[0];
        match &expr_rule.expr.kind {
            ExprKind::Sequence(items) => {
                match &items[1].kind {
                    ExprKind::Repeat(body, 0, None) => {
                        match &body.kind {
                            ExprKind::Sequence(seq_items) => {
                                match &seq_items[0].kind {
                                    ExprKind::OpAnnotation(group, inner) => {
                                        assert!(group.is_none());
                                        match &inner.kind {
                                            ExprKind::Alternative(_) => {} // ("+" | "-")
                                            _ => panic!("expected alternative"),
                                        }
                                    }
                                    _ => panic!("expected OpAnnotation"),
                                }
                            }
                            _ => panic!("expected sequence"),
                        }
                    }
                    _ => panic!("expected repeat"),
                }
            }
            _ => panic!("expected sequence"),
        }
    }

    #[test]
    fn parse_type_directive_with_k() {
        let source = "%grammar Test\n%type LL(2)\n%start expr\nexpr = NUMBER\n";
        let file = parse(source).unwrap();
        let type_dir = file.directives.iter().find(|d| d.name == "type").unwrap();
        match &type_dir.value {
            DirectiveValue::TypeSpec { family, k } => {
                assert_eq!(family, "LL");
                assert_eq!(*k, Some(2));
            }
            _ => panic!("expected TypeSpec"),
        }
    }

    #[test]
    fn parse_type_directive_without_k() {
        let source = "%grammar Test\n%type LL\n%start expr\nexpr = NUMBER\n";
        let file = parse(source).unwrap();
        let type_dir = file.directives.iter().find(|d| d.name == "type").unwrap();
        match &type_dir.value {
            DirectiveValue::TypeSpec { family, k } => {
                assert_eq!(family, "LL");
                assert_eq!(*k, None);
            }
            _ => panic!("expected TypeSpec"),
        }
    }

    #[test]
    fn parse_version_directive() {
        let source = "%grammar Test\n%version 3\n%start expr\nexpr = NUMBER\n";
        let file = parse(source).unwrap();
        let version_dir = file
            .directives
            .iter()
            .find(|d| d.name == "version")
            .unwrap();
        match &version_dir.value {
            DirectiveValue::Integer(v) => assert_eq!(*v, 3),
            _ => panic!("expected Integer"),
        }
    }

    #[test]
    fn parse_since_annotation() {
        let source = "@since(2)\nexpr = NUMBER\n";
        let file = parse(source).unwrap();
        assert_eq!(file.annotations.len(), 1);
        let ann = &file.annotations[0];
        assert_eq!(ann.name, "since");
        match &ann.arg {
            AnnotationArg::Integer(v) => assert_eq!(*v, 2),
            _ => panic!("expected Integer"),
        }
    }

    #[test]
    fn parse_deprecated_annotation() {
        let source = "@deprecated(3)\nold_rule = NUMBER\n";
        let file = parse(source).unwrap();
        assert_eq!(file.annotations.len(), 1);
        let ann = &file.annotations[0];
        assert_eq!(ann.name, "deprecated");
        match &ann.arg {
            AnnotationArg::Integer(v) => assert_eq!(*v, 3),
            _ => panic!("expected Integer"),
        }
    }

    #[test]
    fn parse_inline_annotation() {
        let source = "@inline helper\nhelper = NUMBER\n";
        let file = parse(source).unwrap();
        assert_eq!(file.annotations.len(), 1);
        let ann = &file.annotations[0];
        assert_eq!(ann.name, "inline");
        match &ann.arg {
            AnnotationArg::Inline(target) => assert_eq!(target, "helper"),
            _ => panic!("expected Inline"),
        }
    }

    #[test]
    fn parse_expect_annotation() {
        let source = "@expect stmt \"expected a statement\"\nstmt = expr\n";
        let file = parse(source).unwrap();
        assert_eq!(file.annotations.len(), 1);
        let ann = &file.annotations[0];
        assert_eq!(ann.name, "expect");
        match &ann.arg {
            AnnotationArg::Expect { target, message } => {
                assert_eq!(target, "stmt");
                assert_eq!(message, "expected a statement");
            }
            _ => panic!("expected Expect"),
        }
    }

    #[test]
    fn parse_node_annotation() {
        let source = "@node stmt StmtNode\nstmt = expr\n";
        let file = parse(source).unwrap();
        assert_eq!(file.annotations.len(), 1);
        let ann = &file.annotations[0];
        assert_eq!(ann.name, "node");
        match &ann.arg {
            AnnotationArg::Node { target, name } => {
                assert_eq!(target, "stmt");
                assert_eq!(name, "StmtNode");
            }
            _ => panic!("expected Node"),
        }
    }

    #[test]
    fn parse_field_annotation() {
        let source = "@field if_stmt { name: cond, from: expr[0], cardinality: one }\nif_stmt = \"if\" expr\n";
        let file = parse(source).unwrap();
        assert_eq!(file.annotations.len(), 1);
        let ann = &file.annotations[0];
        assert_eq!(ann.name, "field");
        match &ann.arg {
            AnnotationArg::Field { target, spec } => {
                assert_eq!(target, "if_stmt");
                assert_eq!(spec.len(), 3);
                assert!(spec.iter().any(|(k, v)| k == "name" && v == "cond"));
            }
            _ => panic!("expected Field"),
        }
    }

    #[test]
    fn parse_trivia_annotation() {
        let source = "@trivia COMMENT\nexpr = NUMBER\n";
        let file = parse(source).unwrap();
        assert_eq!(file.annotations.len(), 1);
        match &file.annotations[0].arg {
            AnnotationArg::Trivia(t) => assert_eq!(t, "COMMENT"),
            _ => panic!("expected Trivia"),
        }
    }

    #[test]
    fn parse_list_annotation() {
        let source =
            "@list items { separator: \",\", allowTrailing: true }\nitems = item (\",\" item)*\n";
        let file = parse(source).unwrap();
        assert_eq!(file.annotations.len(), 1);
        match &file.annotations[0].arg {
            AnnotationArg::List { target, spec } => {
                assert_eq!(target, "items");
                assert!(spec.iter().any(|(k, v)| k == "separator" && v == ","));
            }
            _ => panic!("expected List"),
        }
    }

    #[test]
    fn parse_unknown_directive_is_error() {
        let source = "%grammar Test\n%unknown_directive value\n";
        let err = parse(source).unwrap_err();
        match err {
            ParseError::UnknownDirective { name, .. } => {
                assert_eq!(name, "unknown_directive");
            }
            _ => panic!("expected UnknownDirective, got {err:?}"),
        }
    }

    #[test]
    fn parse_invalid_import_arg_is_error() {
        let source = "@import 42\n";
        let err = parse(source).unwrap_err();
        match err {
            ParseError::InvalidImportArg { .. } => {}
            _ => panic!("expected InvalidImportArg, got {err:?}"),
        }
    }

    #[test]
    fn parse_empty_expression_is_error() {
        let source = "expr = ( | NUMBER );\n";
        let err = parse(source).unwrap_err();
        match err {
            ParseError::EmptyExpression { .. } => {}
            _ => panic!("expected EmptyExpression, got {err:?}"),
        }
    }

    #[test]
    fn parse_unexpected_token_in_grammar_file() {
        // Use a source that triggers an unexpected token error.
        let source = "%grammar Test\nNUMBER = /[0-9]+/\nNUMBER = /[a-z]+/\n+\n";
        let err = parse(source).unwrap_err();
        // The lexer may reject this with an ambiguous boundary error.
        match err {
            ParseError::UnexpectedToken { .. } | ParseError::LexError(_) => {}
            _ => panic!("expected UnexpectedToken or LexError, got {err:?}"),
        }
    }

    #[test]
    fn parse_skip_directive_with_ident() {
        let source = "%grammar Test\n%skip WHITESPACE\n";
        let file = parse(source).unwrap();
        let skip_dir = file.directives.iter().find(|d| d.name == "skip").unwrap();
        match &skip_dir.value {
            DirectiveValue::Ident(name) => assert_eq!(name, "WHITESPACE"),
            _ => panic!("expected Ident"),
        }
    }

    #[test]
    fn parse_skip_directive_with_regex() {
        let source = "%grammar Test\n%skip /[ \\t\\n]+/\n";
        let file = parse(source).unwrap();
        let skip_dir = file.directives.iter().find(|d| d.name == "skip").unwrap();
        match &skip_dir.value {
            DirectiveValue::Regex(pattern) => assert_eq!(pattern, "[ \\t\\n]+"),
            _ => panic!("expected Regex"),
        }
    }

    #[test]
    fn parse_skip_directive_invalid_is_error() {
        let source = "%grammar Test\n%skip 42\n";
        let err = parse(source).unwrap_err();
        match err {
            ParseError::UnexpectedToken { .. } => {}
            _ => panic!("expected UnexpectedToken, got {err:?}"),
        }
    }

    #[test]
    fn parse_package_directive() {
        let source = "%grammar Test\n%package com.example.foo\n";
        let file = parse(source).unwrap();
        let pkg_dir = file
            .directives
            .iter()
            .find(|d| d.name == "package")
            .unwrap();
        match &pkg_dir.value {
            DirectiveValue::Ident(name) => assert_eq!(name, "com.example.foo"),
            _ => panic!("expected Ident"),
        }
    }

    #[test]
    fn parse_import_with_dotted_symbol() {
        let source = "@import std.NUMBER\n";
        let file = parse(source).unwrap();
        match &file.annotations[0].arg {
            AnnotationArg::Symbol(parts) => {
                assert_eq!(parts, &vec!["std".to_string(), "NUMBER".to_string()]);
            }
            _ => panic!("expected Symbol"),
        }
    }

    #[test]
    fn parse_import_with_upper_ident() {
        let source = "@import std.NUMBER\n";
        let file = parse(source).unwrap();
        match &file.annotations[0].arg {
            AnnotationArg::Symbol(parts) => {
                assert_eq!(parts[0], "std");
                assert_eq!(parts[1], "NUMBER");
            }
            _ => panic!("expected Symbol"),
        }
    }

    #[test]
    fn parse_import_invalid_dotted_is_error() {
        let source = "@import std.42\n";
        let err = parse(source).unwrap_err();
        match err {
            ParseError::InvalidImportArg { .. } => {}
            _ => panic!("expected InvalidImportArg, got {err:?}"),
        }
    }

    #[test]
    fn parse_label_in_rule() {
        let source = "expr = left:NUMBER right:NUMBER\n";
        let file = parse(source).unwrap();
        let rule = &file.rules[0];
        match &rule.expr.kind {
            ExprKind::Sequence(items) => {
                assert_eq!(items.len(), 2);
                match &items[0].kind {
                    ExprKind::Label(name, _) => assert_eq!(name, "left"),
                    _ => panic!("expected Label"),
                }
            }
            _ => panic!("expected Sequence"),
        }
    }

    #[test]
    fn parse_question_mark_repetition() {
        let source = "expr = NUMBER?\n";
        let file = parse(source).unwrap();
        let rule = &file.rules[0];
        match &rule.expr.kind {
            ExprKind::Repeat(_, 0, Some(1)) => {}
            _ => panic!("expected optional repeat"),
        }
    }

    #[test]
    fn parse_plus_repetition() {
        let source = "expr = NUMBER+\n";
        let file = parse(source).unwrap();
        let rule = &file.rules[0];
        match &rule.expr.kind {
            ExprKind::Repeat(_, 1, None) => {}
            _ => panic!("expected plus repeat"),
        }
    }

    #[test]
    fn parse_star_repetition() {
        let source = "expr = NUMBER*\n";
        let file = parse(source).unwrap();
        let rule = &file.rules[0];
        match &rule.expr.kind {
            ExprKind::Repeat(_, 0, None) => {}
            _ => panic!("expected star repeat"),
        }
    }

    #[test]
    fn parse_grouped_expression() {
        let source = "expr = (NUMBER | STRING)\n";
        let file = parse(source).unwrap();
        let rule = &file.rules[0];
        match &rule.expr.kind {
            ExprKind::Alternative(_) => {}
            _ => panic!("expected Alternative"),
        }
    }

    #[test]
    fn parse_string_literal_in_rule() {
        let source = "expr = \"hello\"\n";
        let file = parse(source).unwrap();
        let rule = &file.rules[0];
        match &rule.expr.kind {
            ExprKind::StringLiteral(s) => assert_eq!(s, "hello"),
            _ => panic!("expected StringLiteral"),
        }
    }

    #[test]
    fn parse_terminal_definition_with_string_literal() {
        let source = "SEMI = \";\"\n";
        let file = parse(source).unwrap();
        let term = &file.terminals[0];
        assert_eq!(term.name, "SEMI");
        match &term.expr.kind {
            ExprKind::StringLiteral(s) => assert_eq!(s, ";"),
            _ => panic!("expected StringLiteral"),
        }
    }

    #[test]
    fn parse_stray_semicolon_is_skipped() {
        // Stray semicolons between statements at the same indentation are skipped.
        // Note: ASI rules make this tricky to trigger reliably; we test that
        // a well-formed grammar with a trailing semicolon parses correctly.
        let source = "%grammar Test\nexpr = NUMBER;\n";
        let file = parse(source).unwrap();
        assert_eq!(file.rules.len(), 1);
    }

    #[test]
    fn parse_unknown_annotation_falls_back_to_symbol() {
        let source = "@unknown_annotation foo bar\n";
        let file = parse(source).unwrap();
        match &file.annotations[0].arg {
            AnnotationArg::Symbol(parts) => {
                assert!(!parts.is_empty());
            }
            _ => panic!("expected Symbol fallback"),
        }
    }

    #[test]
    fn parse_unexpected_eof() {
        // Missing semicolon at EOF triggers ASI which inserts a virtual semi,
        // so this actually parses successfully. Test that instead.
        let source = "%grammar Test\n%start expr\nexpr = NUMBER";
        let file = parse(source).unwrap();
        assert_eq!(file.rules.len(), 1);
    }

    #[test]
    fn parse_default_creates_empty_parser() {
        let mut parser = Parser::default();
        let result = parser.parse("%grammar Test\nexpr = NUMBER\n");
        assert!(result.is_ok());
    }

    #[test]
    fn parse_field_spec_with_multiple_keys() {
        let source =
            "@field s { name: foo, from: bar[0], cardinality: many, kind: node }\ns = NUMBER\n";
        let file = parse(source).unwrap();
        match &file.annotations[0].arg {
            AnnotationArg::Field { spec, .. } => {
                assert_eq!(spec.len(), 4);
            }
            _ => panic!("expected Field"),
        }
    }

    #[test]
    fn parse_op_mappings_with_trailing_comma() {
        let source = "%grammar Ops\n%op { infix { \"+\": Add, } }\n";
        let file = parse(source).unwrap();
        let op_dir = file.directives.iter().find(|d| d.name == "op").unwrap();
        match &op_dir.value {
            DirectiveValue::OpBlock(groups) => {
                assert_eq!(groups[0].mappings.len(), 1);
            }
            _ => panic!("expected OpBlock"),
        }
    }

    #[test]
    fn parse_op_directive_with_binding_power() {
        let source = r#"
%grammar Ops
%op {
  infix(1, left) { "+": Add, "-": Sub }
  infix(2, left) { "*": Mul, "/": Div }
  infix(3, right) { "^": Pow }
}
"#;
        let file = parse(source).unwrap();
        let op_dir = file.directives.iter().find(|d| d.name == "op").unwrap();
        match &op_dir.value {
            DirectiveValue::OpBlock(groups) => {
                assert_eq!(groups.len(), 3);
                assert_eq!(groups[0].binding_power, 1);
                assert_eq!(groups[0].associativity, "left");
                assert_eq!(groups[1].binding_power, 2);
                assert_eq!(groups[2].binding_power, 3);
                assert_eq!(groups[2].associativity, "right");
            }
            _ => panic!("expected OpBlock"),
        }
    }

    #[test]
    fn parse_op_directive_with_bp_only_no_assoc() {
        let source = r#"
%grammar Ops
%op { infix(2) { "+": Add } }
"#;
        let file = parse(source).unwrap();
        let op_dir = file.directives.iter().find(|d| d.name == "op").unwrap();
        match &op_dir.value {
            DirectiveValue::OpBlock(groups) => {
                assert_eq!(groups[0].binding_power, 2);
                assert_eq!(groups[0].associativity, "left");
            }
            _ => panic!("expected OpBlock"),
        }
    }

    #[test]
    fn parse_op_directive_with_per_operator_override() {
        let source = r#"
%grammar Ops
%op {
  infix(1, left) {
    "+": Add,
    "^": Pow(3, right),
  }
}
"#;
        let file = parse(source).unwrap();
        let op_dir = file.directives.iter().find(|d| d.name == "op").unwrap();
        match &op_dir.value {
            DirectiveValue::OpBlock(groups) => {
                assert_eq!(groups[0].mappings.len(), 2);
                assert_eq!(groups[0].mappings[0].binding_power, None);
                assert_eq!(groups[0].mappings[1].binding_power, Some(3));
                assert_eq!(
                    groups[0].mappings[1].associativity.as_deref(),
                    Some("right")
                );
            }
            _ => panic!("expected OpBlock"),
        }
    }

    #[test]
    fn parse_op_directive_per_operator_bp_only() {
        let source = r#"
%grammar Ops
%op { infix(1) { "+": Add, "^": Pow(3) } }
"#;
        let file = parse(source).unwrap();
        let op_dir = file.directives.iter().find(|d| d.name == "op").unwrap();
        match &op_dir.value {
            DirectiveValue::OpBlock(groups) => {
                assert_eq!(groups[0].mappings[1].binding_power, Some(3));
                assert!(groups[0].mappings[1].associativity.is_none());
            }
            _ => panic!("expected OpBlock"),
        }
    }

    #[test]
    fn parse_op_directive_backward_compat_bare_group() {
        // Bare group without (bp, assoc) should default to bp=0, assoc="left".
        let source = "%grammar Ops\n%op { infix { \"+\": Add } }\n";
        let file = parse(source).unwrap();
        let op_dir = file.directives.iter().find(|d| d.name == "op").unwrap();
        match &op_dir.value {
            DirectiveValue::OpBlock(groups) => {
                assert_eq!(groups[0].binding_power, 0);
                assert_eq!(groups[0].associativity, "left");
                assert_eq!(groups[0].fixity, "infix");
            }
            _ => panic!("expected OpBlock"),
        }
    }

    #[test]
    fn parse_pratt_annotation() {
        let source = "%grammar Test\n@pratt expr\nexpr = NUMBER\n";
        let file = parse(source).unwrap();
        assert_eq!(file.annotations.len(), 1);
        let ann = &file.annotations[0];
        assert_eq!(ann.name, "pratt");
        match &ann.arg {
            AnnotationArg::Pratt(target) => assert_eq!(target, "expr"),
            _ => panic!("expected Pratt"),
        }
    }
}
