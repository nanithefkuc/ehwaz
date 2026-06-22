use super::token::{Span, Token, TokenKind};
use std::str::Chars;
use thiserror::Error;

/// Errors that can occur during lexical analysis.
#[derive(Debug, Error, Clone, PartialEq, Eq)]
pub enum LexError {
    #[error("unterminated string literal at byte {span_start}")]
    UnterminatedString { span_start: usize },
    #[error("unterminated regex literal at byte {span_start}")]
    UnterminatedRegex { span_start: usize },
    #[error("invalid escape sequence '\\{0}' at byte {1}")]
    InvalidEscape(char, usize),
    #[error("ambiguous statement boundary at byte {0}: use an explicit ';' or adjust indentation")]
    AmbiguousStatementBoundary(usize),
    #[error("unexpected character '{0}' at byte {1}")]
    UnexpectedChar(char, usize),
}

/// Lexer for the Ehwaz grammar schema language.
///
/// The lexer performs explicit semicolon insertion (ASI) during scanning.
/// It produces a stream of tokens where every statement is terminated by a
/// `Semi` token, either from an explicit `;` or inserted by the ASI rules.
#[derive(Debug)]
pub struct Lexer<'a> {
    source: &'a str,
    chars: Chars<'a>,
    /// Byte position of the next character to be consumed.
    pos: usize,
    /// Column of the next character to be consumed (0-based).
    col: usize,
    /// Column where the current statement started (0-based).
    statement_start_col: Option<usize>,
    /// Tokens emitted so far.
    tokens: Vec<Token>,
    /// Brace nesting depth. ASI is suppressed when depth > 0.
    brace_depth: usize,
}

impl<'a> Lexer<'a> {
    pub fn new(source: &'a str) -> Self {
        Self {
            source,
            chars: source.chars(),
            pos: 0,
            col: 0,
            statement_start_col: None,
            tokens: Vec::new(),
            brace_depth: 0,
        }
    }

    /// Lex the entire source into a token stream.
    pub fn lex(mut self) -> Result<Vec<Token>, LexError> {
        self.scan_all()?;
        // If the last statement was not explicitly terminated, insert a
        // trailing virtual semicolon before EOF.
        if self.statement_start_col.is_some() {
            self.emit_virtual_semi();
        }
        self.tokens
            .push(Token::new(TokenKind::Eof, "", Span::empty(self.pos)));
        Ok(self.tokens)
    }

    fn scan_all(&mut self) -> Result<(), LexError> {
        while let Some(ch) = self.peek() {
            match ch {
                ' ' | '\t' => {
                    self.advance();
                }
                '\n' | '\r' => {
                    self.handle_newline()?;
                }
                '/' if self.peek_next() == Some('/') => {
                    self.skip_comment();
                }
                ';' => {
                    let start = self.pos;
                    self.advance();
                    self.emit(TokenKind::Semi, ";", start);
                    self.statement_start_col = None;
                }
                '%' => {
                    let start = self.pos;
                    self.advance();
                    let name = self.scan_identifier()?;
                    self.emit(TokenKind::Directive, &format!("%{name}"), start);
                }
                '@' => {
                    let start = self.pos;
                    self.advance();
                    let name = self.scan_identifier()?;
                    self.emit(TokenKind::Annotation, &format!("@{name}"), start);
                }
                '"' => self.scan_string()?,
                '/' if self.peek_next() != Some('/') && self.peek_next() != Some('*') => {
                    self.scan_regex()?
                }
                '|' => self.emit_single(TokenKind::Pipe),
                '*' => self.emit_single(TokenKind::Star),
                '+' => self.emit_single(TokenKind::Plus),
                '?' => self.emit_single(TokenKind::Question),
                '(' => self.emit_single(TokenKind::LParen),
                ')' => self.emit_single(TokenKind::RParen),
                '=' => self.emit_single(TokenKind::Equals),
                '.' => self.emit_single(TokenKind::Dot),
                ':' => self.emit_single(TokenKind::Colon),
                '{' => self.emit_single(TokenKind::LBrace),
                '}' => self.emit_single(TokenKind::RBrace),
                ',' => self.emit_single(TokenKind::Comma),
                '[' => self.emit_single(TokenKind::LBracket),
                ']' => self.emit_single(TokenKind::RBracket),
                '0'..='9' => self.scan_integer()?,
                _ if is_ident_start(ch) => self.scan_identifier_or_keyword()?,
                _ => return Err(LexError::UnexpectedChar(ch, self.pos)),
            }
        }
        Ok(())
    }

    /// Handle a newline character and perform ASI.
    ///
    /// When a newline is encountered, the lexer skips following whitespace and
    /// comments and inspects the next non-trivial token. Based on the ASI rules:
    ///
    /// - If the next token is indented relative to the current statement start,
    ///   the statement continues (no semicolon inserted).
    /// - If the next token starts a new statement (directive, annotation, or
    ///   rule definition), a virtual semicolon is inserted.
    /// - If the next token is at the same column as the statement start and is
    ///   not a statement starter, the boundary is ambiguous and an error is
    ///   emitted.
    /// - Otherwise, a virtual semicolon is inserted.
    fn handle_newline(&mut self) -> Result<(), LexError> {
        self.advance_newline();

        // Suppress ASI inside brace-delimited blocks (e.g. %op { ... }).
        if self.brace_depth > 0 {
            return Ok(());
        }

        // Save the lexer state so we can peek ahead without consuming.
        let saved = self.save();

        // Skip whitespace and comments to find the next meaningful token.
        self.skip_trivia();

        let Some(next_ch) = self.peek() else {
            // End of file: insert a trailing semicolon and restore.
            self.restore(saved);
            self.emit_virtual_semi();
            return Ok(());
        };

        let next_col = self.col;
        let statement_col = self.statement_start_col;

        // Determine whether the next token continues the current statement.
        let continues = match statement_col {
            Some(start_col) if next_col > start_col => true,
            _ => {
                // Not indented: check if it's a forced statement starter.
                // An identifier followed by `=` is a new rule definition.
                if is_ident_start(next_ch) {
                    let ident_start = self.pos;
                    let ident_col = self.col;
                    let _ident = self.scan_identifier()?;
                    self.skip_trivia();
                    let is_rule_def = self.peek() == Some('=');
                    self.restore_to(ident_start, ident_col);
                    if is_rule_def {
                        false // new rule → terminate
                    } else {
                        match statement_col {
                            Some(start_col) if next_col == start_col => {
                                // Same column, not a new rule definition.
                                // This is ambiguous: could be continuation or termination.
                                return Err(LexError::AmbiguousStatementBoundary(self.pos));
                            }
                            _ => false,
                        }
                    }
                } else if next_ch == '%' || next_ch == '@' {
                    false // directive or annotation → terminate
                } else {
                    match statement_col {
                        Some(start_col) if next_col == start_col => {
                            // Same column, not a statement starter.
                            return Err(LexError::AmbiguousStatementBoundary(self.pos));
                        }
                        _ => false,
                    }
                }
            }
        };

        self.restore(saved);
        if !continues {
            self.emit_virtual_semi();
        }
        Ok(())
    }

    fn emit_virtual_semi(&mut self) {
        let pos = self.pos;
        self.tokens
            .push(Token::new(TokenKind::Semi, "", Span::empty(pos)));
        self.statement_start_col = None;
    }

    fn skip_trivia(&mut self) {
        while let Some(ch) = self.peek() {
            match ch {
                ' ' | '\t' => {
                    self.advance();
                }
                '\n' | '\r' => {
                    self.advance_newline();
                }
                '/' if self.peek_next() == Some('/') => {
                    self.skip_comment();
                }
                _ => break,
            }
        }
    }

    fn skip_comment(&mut self) {
        // Assumes the current character is the first '/' of `//`.
        self.advance(); // '/'
        self.advance(); // '/'
        while let Some(ch) = self.peek() {
            if ch == '\n' {
                break;
            }
            self.advance();
        }
    }

    fn scan_string(&mut self) -> Result<(), LexError> {
        let start = self.pos;
        self.advance(); // opening '"'
        let mut value = String::new();

        while let Some(ch) = self.peek() {
            match ch {
                '"' => {
                    self.advance();
                    self.emit(TokenKind::String, &value, start);
                    return Ok(());
                }
                '\\' => {
                    self.advance();
                    let escape_start = self.pos;
                    let escaped = self
                        .peek()
                        .ok_or(LexError::UnterminatedString { span_start: start })?;
                    self.advance();
                    value.push(self.decode_escape(escaped, escape_start)?);
                }
                '\n' | '\r' => {
                    return Err(LexError::UnterminatedString { span_start: start });
                }
                _ => {
                    value.push(ch);
                    self.advance();
                }
            }
        }

        Err(LexError::UnterminatedString { span_start: start })
    }

    fn scan_regex(&mut self) -> Result<(), LexError> {
        let start = self.pos;
        self.advance(); // opening '/'
        let mut value = String::new();

        while let Some(ch) = self.peek() {
            match ch {
                '/' => {
                    self.advance();
                    // Scan trailing flags (i, s, etc.)
                    let mut flags = String::new();
                    while let Some(fc) = self.peek() {
                        if is_regex_flag(fc) {
                            flags.push(fc);
                            self.advance();
                        } else {
                            break;
                        }
                    }
                    let text = if flags.is_empty() {
                        value.clone()
                    } else {
                        format!("{value}/{flags}")
                    };
                    self.emit(TokenKind::Regex, &text, start);
                    return Ok(());
                }
                '\\' => {
                    self.advance();
                    let escaped = self
                        .peek()
                        .ok_or(LexError::UnterminatedRegex { span_start: start })?;
                    self.advance();
                    if escaped == '/' {
                        value.push('/');
                    } else {
                        value.push('\\');
                        value.push(escaped);
                    }
                }
                '\n' | '\r' => {
                    return Err(LexError::UnterminatedRegex { span_start: start });
                }
                _ => {
                    value.push(ch);
                    self.advance();
                }
            }
        }

        Err(LexError::UnterminatedRegex { span_start: start })
    }

    fn scan_identifier_or_keyword(&mut self) -> Result<(), LexError> {
        let start = self.pos;
        let name = self.scan_identifier()?;

        // Check if this is a rule definition by looking ahead for `=`.
        let saved = self.save();
        self.skip_trivia();
        let is_rule_def = self.peek() == Some('=');
        self.restore(saved);

        let kind = if name
            .chars()
            .next()
            .map(|c| c.is_ascii_uppercase())
            .unwrap_or(false)
        {
            TokenKind::UpperIdent
        } else {
            TokenKind::Ident
        };

        self.emit(kind, &name, start);

        if is_rule_def {
            self.statement_start_col = Some(self.column_of(start));
        }

        Ok(())
    }

    fn scan_identifier(&mut self) -> Result<String, LexError> {
        let mut name = String::new();

        let first = self
            .peek()
            .ok_or(LexError::UnexpectedChar('\0', self.pos))?;
        if !is_ident_start(first) {
            return Err(LexError::UnexpectedChar(first, self.pos));
        }
        name.push(first);
        self.advance();

        while let Some(ch) = self.peek() {
            if is_ident_continue(ch) {
                name.push(ch);
                self.advance();
            } else {
                break;
            }
        }

        Ok(name)
    }

    /// Scan a decimal integer literal.
    fn scan_integer(&mut self) -> Result<(), LexError> {
        let start = self.pos;
        while let Some(ch) = self.peek() {
            if ch.is_ascii_digit() {
                self.advance();
            } else {
                break;
            }
        }
        let text = &self.source[start..self.pos];
        self.emit(TokenKind::Integer, text, start);
        Ok(())
    }

    fn decode_escape(&mut self, ch: char, pos: usize) -> Result<char, LexError> {
        match ch {
            'n' => Ok('\n'),
            'r' => Ok('\r'),
            't' => Ok('\t'),
            '\\' => Ok('\\'),
            '"' => Ok('"'),
            '0' => Ok('\0'),
            'x' => self.scan_hex_escape(2),
            'u' => self.scan_unicode_escape(),
            _ => Err(LexError::InvalidEscape(ch, pos)),
        }
    }

    fn scan_hex_escape(&mut self, count: usize) -> Result<char, LexError> {
        let start = self.pos;
        let mut value = 0u32;
        for _ in 0..count {
            let ch = self.peek().ok_or(LexError::InvalidEscape('x', start))?;
            self.advance();
            value = value * 16
                + ch.to_digit(16)
                    .ok_or(LexError::InvalidEscape(ch, self.pos - 1))?;
        }
        char::from_u32(value).ok_or(LexError::InvalidEscape('x', start))
    }

    fn scan_unicode_escape(&mut self) -> Result<char, LexError> {
        let start = self.pos;
        if self.peek() != Some('{') {
            return Err(LexError::InvalidEscape('u', start));
        }
        self.advance(); // '{'

        let mut value = 0u32;
        let mut digits = 0;
        while let Some(ch) = self.peek() {
            if ch == '}' {
                self.advance();
                break;
            }
            value = value * 16
                + ch.to_digit(16)
                    .ok_or(LexError::InvalidEscape(ch, self.pos))?;
            digits += 1;
            self.advance();
        }

        if digits == 0 || digits > 6 {
            return Err(LexError::InvalidEscape('u', start));
        }

        char::from_u32(value).ok_or(LexError::InvalidEscape('u', start))
    }

    fn emit_single(&mut self, kind: TokenKind) {
        let start = self.pos;
        let ch = self.peek().unwrap();
        self.advance();
        match kind {
            TokenKind::LBrace => self.brace_depth += 1,
            TokenKind::RBrace => {
                if self.brace_depth > 0 {
                    self.brace_depth -= 1;
                }
            }
            _ => {}
        }
        self.emit(kind, &ch.to_string(), start);
    }

    fn emit(&mut self, kind: TokenKind, text: &str, start: usize) {
        if self.statement_start_col.is_none() {
            self.statement_start_col = Some(self.column_of(start));
        }
        self.tokens
            .push(Token::new(kind, text, Span::new(start, self.pos)));
    }

    fn column_of(&self, byte_pos: usize) -> usize {
        // Count characters since the most recent newline.
        self.source[..byte_pos]
            .chars()
            .rev()
            .take_while(|&c| c != '\n')
            .count()
    }

    fn peek(&self) -> Option<char> {
        self.chars.clone().next()
    }

    fn peek_next(&self) -> Option<char> {
        let mut it = self.chars.clone();
        it.next()?;
        it.next()
    }

    fn advance(&mut self) {
        if let Some(ch) = self.chars.next() {
            self.pos += ch.len_utf8();
            if ch == '\n' {
                self.col = 0;
            } else {
                self.col += 1;
            }
        }
    }

    fn advance_newline(&mut self) {
        if let Some(ch) = self.chars.next() {
            self.pos += ch.len_utf8();
            if ch == '\n' {
                self.col = 0;
            }
            // '\r' without '\n' is treated as a newline too.
            if ch == '\r' && self.peek() != Some('\n') {
                self.col = 0;
            }
        }
    }

    fn save(&self) -> LexerState {
        LexerState {
            pos: self.pos,
            col: self.col,
        }
    }

    fn restore(&mut self, state: LexerState) {
        self.pos = state.pos;
        self.col = state.col;
        self.chars = self.source[self.pos..].chars();
    }

    fn restore_to(&mut self, pos: usize, col: usize) {
        self.pos = pos;
        self.col = col;
        self.chars = self.source[pos..].chars();
    }
}

#[derive(Debug, Clone, Copy)]
struct LexerState {
    pos: usize,
    col: usize,
}

fn is_ident_start(ch: char) -> bool {
    ch.is_ascii_alphabetic() || ch == '_'
}

fn is_ident_continue(ch: char) -> bool {
    ch.is_ascii_alphanumeric() || ch == '_'
}

fn is_regex_flag(ch: char) -> bool {
    matches!(ch, 'i' | 's')
}

#[cfg(test)]
mod tests {
    use super::*;

    fn lex(source: &str) -> Result<Vec<Token>, LexError> {
        Lexer::new(source).lex()
    }

    fn kinds(tokens: &[Token]) -> Vec<TokenKind> {
        tokens.iter().map(|t| t.kind).collect()
    }

    #[test]
    fn lex_simple_rule() {
        let tokens = lex("expr = term").unwrap();
        assert_eq!(
            kinds(&tokens),
            vec![
                TokenKind::Ident,
                TokenKind::Equals,
                TokenKind::Ident,
                TokenKind::Semi,
                TokenKind::Eof
            ]
        );
    }

    #[test]
    fn lex_explicit_semi() {
        let tokens = lex("expr = term; factor = NUMBER").unwrap();
        assert_eq!(
            kinds(&tokens),
            vec![
                TokenKind::Ident,
                TokenKind::Equals,
                TokenKind::Ident,
                TokenKind::Semi,
                TokenKind::Ident,
                TokenKind::Equals,
                TokenKind::UpperIdent,
                TokenKind::Semi,
                TokenKind::Eof,
            ]
        );
    }

    #[test]
    fn lex_multiline_continuation() {
        let source = "expr = term\n     | factor";
        let tokens = lex(source).unwrap();
        assert_eq!(
            kinds(&tokens),
            vec![
                TokenKind::Ident,
                TokenKind::Equals,
                TokenKind::Ident,
                TokenKind::Pipe,
                TokenKind::Ident,
                TokenKind::Semi,
                TokenKind::Eof,
            ]
        );
    }

    #[test]
    fn lex_directives_and_annotations() {
        let source = "%grammar Arith\n%start expr\n@import std.NUMBER";
        let tokens = lex(source).unwrap();
        assert_eq!(
            kinds(&tokens),
            vec![
                TokenKind::Directive,
                TokenKind::UpperIdent,
                TokenKind::Semi,
                TokenKind::Directive,
                TokenKind::Ident,
                TokenKind::Semi,
                TokenKind::Annotation,
                TokenKind::Ident,
                TokenKind::Dot,
                TokenKind::UpperIdent,
                TokenKind::Semi,
                TokenKind::Eof,
            ]
        );
    }

    #[test]
    fn lex_string_literal() {
        let tokens = lex("\"hello\\nworld\"").unwrap();
        assert_eq!(tokens[0].kind, TokenKind::String);
        assert_eq!(tokens[0].text, "hello\nworld");
    }

    #[test]
    fn lex_regex_literal() {
        let tokens = lex("/[0-9]+/").unwrap();
        assert_eq!(tokens[0].kind, TokenKind::Regex);
        assert_eq!(tokens[0].text, "[0-9]+");
    }

    #[test]
    fn lex_regex_with_escaped_slash() {
        let tokens = lex("/\\//").unwrap();
        assert_eq!(tokens[0].kind, TokenKind::Regex);
        assert_eq!(tokens[0].text, "/");
    }

    #[test]
    fn lex_comments_ignored() {
        let source = "expr = term // this is a comment\nfactor = NUMBER";
        let tokens = lex(source).unwrap();
        assert_eq!(
            kinds(&tokens),
            vec![
                TokenKind::Ident,
                TokenKind::Equals,
                TokenKind::Ident,
                TokenKind::Semi,
                TokenKind::Ident,
                TokenKind::Equals,
                TokenKind::UpperIdent,
                TokenKind::Semi,
                TokenKind::Eof,
            ]
        );
    }

    #[test]
    fn ambiguous_boundary_is_error() {
        let source = "expr = term\n| factor";
        let err = lex(source).unwrap_err();
        assert!(matches!(err, LexError::AmbiguousStatementBoundary(_)));
    }

    #[test]
    fn lex_unterminated_string_is_error() {
        let source = "\"hello";
        let err = lex(source).unwrap_err();
        assert!(matches!(err, LexError::UnterminatedString { .. }));
    }

    #[test]
    fn lex_unterminated_regex_is_error() {
        let source = "/[0-9]+";
        let err = lex(source).unwrap_err();
        assert!(matches!(err, LexError::UnterminatedRegex { .. }));
    }

    #[test]
    fn lex_invalid_escape_in_string_is_error() {
        let source = "\"\\x\"";
        let err = lex(source).unwrap_err();
        assert!(matches!(err, LexError::InvalidEscape(_, _)));
    }

    #[test]
    fn lex_unexpected_char_is_error() {
        let source = "expr = @";
        let err = lex(source).unwrap_err();
        assert!(matches!(err, LexError::UnexpectedChar(_, _)));
    }

    #[test]
    fn lex_string_with_newline_is_error() {
        let source = "\"hello\nworld\"";
        let err = lex(source).unwrap_err();
        assert!(matches!(err, LexError::UnterminatedString { .. }));
    }

    #[test]
    fn lex_hex_escape_in_string() {
        let tokens = lex("\"\\x41\"").unwrap();
        assert_eq!(tokens[0].kind, TokenKind::String);
        assert_eq!(tokens[0].text, "A");
    }

    #[test]
    fn lex_unicode_escape_in_string() {
        let tokens = lex("\"\\u{0041}\"").unwrap();
        assert_eq!(tokens[0].kind, TokenKind::String);
        assert_eq!(tokens[0].text, "A");
    }

    #[test]
    fn lex_regex_with_flags() {
        let tokens = lex("/[a-z]+/i").unwrap();
        assert_eq!(tokens[0].kind, TokenKind::Regex);
        assert_eq!(tokens[0].text, "[a-z]+/i");
    }

    #[test]
    fn lex_regex_with_multiple_flags() {
        let tokens = lex("/[a-z]+/is").unwrap();
        assert_eq!(tokens[0].kind, TokenKind::Regex);
        assert_eq!(tokens[0].text, "[a-z]+/is");
    }

    #[test]
    fn lex_integer_literal() {
        let tokens = lex("42").unwrap();
        assert_eq!(tokens[0].kind, TokenKind::Integer);
        assert_eq!(tokens[0].text, "42");
    }

    #[test]
    fn lex_operators() {
        let tokens = lex("| * + ? ( ) = . : { } , [ ]").unwrap();
        assert_eq!(
            kinds(&tokens),
            vec![
                TokenKind::Pipe,
                TokenKind::Star,
                TokenKind::Plus,
                TokenKind::Question,
                TokenKind::LParen,
                TokenKind::RParen,
                TokenKind::Equals,
                TokenKind::Dot,
                TokenKind::Colon,
                TokenKind::LBrace,
                TokenKind::RBrace,
                TokenKind::Comma,
                TokenKind::LBracket,
                TokenKind::RBracket,
                TokenKind::Semi,
                TokenKind::Eof,
            ]
        );
    }

    #[test]
    fn lex_indented_continuation() {
        let source = "expr = term\n    | factor";
        let tokens = lex(source).unwrap();
        // The indented continuation should not produce a virtual semi.
        assert!(tokens.iter().any(|t| t.kind == TokenKind::Pipe));
    }

    #[test]
    fn lex_directive_at_brace_depth() {
        let source = "%op { infix { \"+\": Add } }";
        let tokens = lex(source).unwrap();
        assert!(tokens.iter().any(|t| t.kind == TokenKind::Directive));
        assert!(tokens.iter().any(|t| t.kind == TokenKind::LBrace));
        assert!(tokens.iter().any(|t| t.kind == TokenKind::RBrace));
    }

    #[test]
    fn lex_trailing_semicolon_inserts_virtual_semi() {
        let source = "expr = NUMBER";
        let tokens = lex(source).unwrap();
        // Should have a virtual semi before EOF.
        let semi_count = tokens.iter().filter(|t| t.kind == TokenKind::Semi).count();
        assert!(semi_count >= 1);
    }

    #[test]
    fn lex_empty_source() {
        let tokens = lex("").unwrap();
        assert_eq!(tokens.len(), 1);
        assert_eq!(tokens[0].kind, TokenKind::Eof);
    }

    #[test]
    fn lex_whitespace_only() {
        let tokens = lex("   \t  ").unwrap();
        assert_eq!(tokens.len(), 1);
        assert_eq!(tokens[0].kind, TokenKind::Eof);
    }

    #[test]
    fn lex_carriage_return_handling() {
        let tokens = lex("expr = NUMBER\r\nfactor = STRING").unwrap();
        assert_eq!(kinds(&tokens)[0], TokenKind::Ident);
    }

    #[test]
    fn lex_escape_sequences_in_string() {
        let tokens = lex("\"\\n\\t\\r\"").unwrap();
        assert_eq!(tokens[0].kind, TokenKind::String);
        assert_eq!(tokens[0].text, "\n\t\r");
    }

    #[test]
    fn lex_escaped_quote_in_string() {
        let tokens = lex("\"hello \\\"world\\\"\"").unwrap();
        assert_eq!(tokens[0].kind, TokenKind::String);
        assert_eq!(tokens[0].text, "hello \"world\"");
    }
}
