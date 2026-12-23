use crate::arena::FileId;
use crate::diagnostic::{Diagnostic, Diagnostics};
use crate::span::Span;
use crate::syntax::ast::{Comment, CommentKind};

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TokenKind {
    Ident(String),
    Int(u32),
    String(String),
    CiString(String),
    Regex { pattern: String, flags: String },
    Arrow,
    Eq,
    Pipe,
    Gt,
    Lt,
    Colon,
    Question,
    Star,
    Plus,
    Amp,
    Bang,
    Tilde,
    At,
    LParen,
    RParen,
    Comma,
    Dot,
    LBrace,
    RBrace,
    Semi,
}

impl TokenKind {
    pub fn description(&self) -> &'static str {
        match self {
            TokenKind::Ident(_) => "identifier",
            TokenKind::Int(_) => "integer literal",
            TokenKind::String(_) => "string literal",
            TokenKind::CiString(_) => "case-insensitive string literal",
            TokenKind::Regex { .. } => "regex literal",
            TokenKind::Arrow => "`->`",
            TokenKind::Eq => "`=`",
            TokenKind::Pipe => "`|`",
            TokenKind::Gt => "`>`",
            TokenKind::Lt => "`<`",
            TokenKind::Colon => "`:`",
            TokenKind::Question => "`?`",
            TokenKind::Star => "`*`",
            TokenKind::Plus => "`+`",
            TokenKind::Amp => "`&`",
            TokenKind::Bang => "`!`",
            TokenKind::Tilde => "`~`",
            TokenKind::At => "`@`",
            TokenKind::LParen => "`(`",
            TokenKind::RParen => "`)`",
            TokenKind::Comma => "`,`",
            TokenKind::Dot => "`.`",
            TokenKind::LBrace => "`{`",
            TokenKind::RBrace => "`}`",
            TokenKind::Semi => "`;`",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Token {
    pub kind: TokenKind,
    pub span: Span,
    pub preceded_by_newline: bool,
}

#[derive(Debug, Clone)]
pub struct LexOutput {
    pub tokens: Vec<Token>,
    pub comments: Vec<Comment>,
}

pub fn lex(file: FileId, source: &str) -> Result<LexOutput, Diagnostics> {
    let mut lexer = Lexer::new(file, source);
    lexer.run();
    if lexer.diags.has_errors() {
        Err(lexer.diags)
    } else {
        Ok(LexOutput {
            tokens: lexer.tokens,
            comments: lexer.comments,
        })
    }
}

struct Lexer<'a> {
    file: FileId,
    source: &'a str,
    bytes: &'a [u8],
    pos: usize,
    saw_newline: bool,
    tokens: Vec<Token>,
    comments: Vec<Comment>,
    diags: Diagnostics,
}

impl<'a> Lexer<'a> {
    fn new(file: FileId, source: &'a str) -> Self {
        Self {
            file,
            source,
            bytes: source.as_bytes(),
            pos: 0,
            saw_newline: true,
            tokens: Vec::new(),
            comments: Vec::new(),
            diags: Diagnostics::new(),
        }
    }

    fn span(&self, start: usize, end: usize) -> Span {
        Span::new(
            self.file,
            u32::try_from(start).unwrap_or(u32::MAX),
            u32::try_from(end).unwrap_or(u32::MAX),
        )
    }

    fn push_token(&mut self, kind: TokenKind, start: usize, end: usize) {
        let preceded_by_newline = self.saw_newline;
        self.saw_newline = false;
        self.tokens.push(Token {
            kind,
            span: self.span(start, end),
            preceded_by_newline,
        });
    }

    fn run(&mut self) {
        if u32::try_from(self.bytes.len()).is_err() {
            self.diags.push(Diagnostic::error(
                "LEX000",
                "source file exceeds maximum supported size (4 GiB)",
            ));
            return;
        }

        // Skip optional UTF-8 BOM at file start.
        if self.pos == 0 && self.source.starts_with('\u{FEFF}') {
            self.pos += '\u{FEFF}'.len_utf8();
        }

        while self.pos < self.bytes.len() {
            let b = self.bytes[self.pos];
            match b {
                b' ' | b'\t' | b'\r' => {
                    self.pos += 1;
                }
                b'\n' => {
                    self.saw_newline = true;
                    self.pos += 1;
                }
                b'/' => self.lex_slash(),
                b'"' => self.lex_string(),
                b'-' => {
                    if self.bytes.get(self.pos + 1) == Some(&b'>') {
                        let start = self.pos;
                        self.pos += 2;
                        self.push_token(TokenKind::Arrow, start, self.pos);
                    } else {
                        let start = self.pos;
                        self.pos += 1;
                        self.saw_newline = false;
                        self.diags.push(
                            Diagnostic::error("LEX005", "unexpected character `-`").with_label(
                                self.span(start, self.pos),
                                "expected `->` or quote `\"-\"` as a string literal",
                            ),
                        );
                    }
                }
                b'=' => self.lex_punct(TokenKind::Eq),
                b'|' => self.lex_punct(TokenKind::Pipe),
                b'>' => self.lex_punct(TokenKind::Gt),
                b'<' => self.lex_punct(TokenKind::Lt),
                b':' => self.lex_punct(TokenKind::Colon),
                b'?' => self.lex_punct(TokenKind::Question),
                b'*' => self.lex_punct(TokenKind::Star),
                b'+' => self.lex_punct(TokenKind::Plus),
                b'&' => self.lex_punct(TokenKind::Amp),
                b'!' => self.lex_punct(TokenKind::Bang),
                b'~' => self.lex_punct(TokenKind::Tilde),
                b'@' => self.lex_punct(TokenKind::At),
                b'(' => self.lex_punct(TokenKind::LParen),
                b')' => self.lex_punct(TokenKind::RParen),
                b',' => self.lex_punct(TokenKind::Comma),
                b'.' => self.lex_punct(TokenKind::Dot),
                b'{' => self.lex_punct(TokenKind::LBrace),
                b'}' => self.lex_punct(TokenKind::RBrace),
                b';' => self.lex_punct(TokenKind::Semi),
                b'0'..=b'9' => self.lex_int(),
                b'a'..=b'z' | b'A'..=b'Z' | b'_' => self.lex_ident(),
                _ => {
                    let start = self.pos;
                    let ch = self.source[start..].chars().next().unwrap();
                    let end = start + ch.len_utf8();
                    self.pos = end;
                    self.saw_newline = false;
                    self.diags.push(
                        Diagnostic::error("LEX005", format!("unexpected character `{ch}`"))
                            .with_label(self.span(start, end), "unexpected character"),
                    );
                }
            }
        }
    }

    fn lex_punct(&mut self, kind: TokenKind) {
        let start = self.pos;
        self.pos += 1;
        self.push_token(kind, start, self.pos);
    }

    fn lex_ident(&mut self) {
        let start = self.pos;
        self.pos += 1;
        while self.pos < self.bytes.len() {
            let b = self.bytes[self.pos];
            if b.is_ascii_alphanumeric() || b == b'_' {
                self.pos += 1;
            } else {
                break;
            }
        }
        let text = self.source[start..self.pos].to_string();
        self.push_token(TokenKind::Ident(text), start, self.pos);
    }

    fn lex_int(&mut self) {
        let start = self.pos;
        while self.pos < self.bytes.len() && self.bytes[self.pos].is_ascii_digit() {
            self.pos += 1;
        }
        let text = &self.source[start..self.pos];
        match text.parse::<u32>() {
            Ok(val) => self.push_token(TokenKind::Int(val), start, self.pos),
            Err(_) => {
                self.saw_newline = false;
                self.diags.push(
                    Diagnostic::error("LEX005", format!("integer literal `{text}` overflows u32"))
                        .with_label(self.span(start, self.pos), "integer out of range"),
                );
            }
        }
    }

    fn lex_slash(&mut self) {
        match self.bytes.get(self.pos + 1) {
            Some(&b'/') => self.lex_line_comment(),
            Some(&b'*') => self.lex_block_comment(),
            _ => self.lex_regex(),
        }
    }

    fn lex_line_comment(&mut self) {
        let start = self.pos;
        self.pos += 2;
        while self.pos < self.bytes.len() && self.bytes[self.pos] != b'\n' {
            self.pos += 1;
        }
        let end = if self.pos > start + 2
            && self.bytes.get(self.pos) == Some(&b'\n')
            && self.bytes[self.pos - 1] == b'\r'
        {
            self.pos - 1
        } else {
            self.pos
        };
        self.comments.push(Comment {
            kind: CommentKind::Line,
            text: self.source[start..end].to_string(),
            span: self.span(start, end),
        });
    }

    fn lex_block_comment(&mut self) {
        let start = self.pos;
        self.pos += 2;
        while self.pos < self.bytes.len() {
            let b = self.bytes[self.pos];
            if b == b'\n' {
                self.saw_newline = true;
                self.pos += 1;
            } else if b == b'*' && self.bytes.get(self.pos + 1) == Some(&b'/') {
                self.pos += 2;
                let end = self.pos;
                self.comments.push(Comment {
                    kind: CommentKind::Block,
                    text: self.source[start..end].to_string(),
                    span: self.span(start, end),
                });
                return;
            } else {
                self.pos += 1;
            }
        }
        self.diags.push(
            Diagnostic::error("LEX001", "unterminated block comment")
                .with_label(self.span(start, self.bytes.len()), "expected closing `*/`"),
        );
    }

    fn lex_regex(&mut self) {
        let start = self.pos;
        self.pos += 1;
        let mut in_class = false;

        while self.pos < self.bytes.len() {
            let b = self.bytes[self.pos];
            match b {
                b'\\' => {
                    if self.pos + 1 >= self.bytes.len() {
                        self.pos = self.bytes.len();
                        self.diags.push(
                            Diagnostic::error("LEX003", "unterminated regex literal")
                                .with_label(self.span(start, self.pos), "expected closing `/`"),
                        );
                        return;
                    }
                    let next_len = self.source[self.pos + 1..]
                        .chars()
                        .next()
                        .map_or(1, char::len_utf8);
                    self.pos += 1 + next_len;
                }
                b'[' if !in_class => {
                    in_class = true;
                    self.pos += 1;
                    if self.bytes.get(self.pos) == Some(&b'^') {
                        self.pos += 1;
                    }
                    if self.bytes.get(self.pos) == Some(&b']') {
                        self.pos += 1;
                    }
                }
                b']' if in_class => {
                    in_class = false;
                    self.pos += 1;
                }
                b'/' if !in_class => {
                    let body_end = self.pos;
                    self.pos += 1;
                    let flags_start = self.pos;
                    while self.pos < self.bytes.len() && self.bytes[self.pos].is_ascii_alphabetic()
                    {
                        self.pos += 1;
                    }
                    let pattern = self.source[start + 1..body_end].to_string();
                    let flags = self.source[flags_start..self.pos].to_string();
                    self.push_token(TokenKind::Regex { pattern, flags }, start, self.pos);
                    return;
                }
                _ => {
                    self.pos += 1;
                }
            }
        }

        self.diags.push(
            Diagnostic::error("LEX003", "unterminated regex literal")
                .with_label(self.span(start, self.bytes.len()), "expected closing `/`"),
        );
    }

    fn lex_string(&mut self) {
        let start = self.pos;
        self.pos += 1;
        let mut value = String::new();

        while self.pos < self.bytes.len() {
            let b = self.bytes[self.pos];
            match b {
                b'"' => {
                    self.pos += 1;
                    if self.bytes.get(self.pos) == Some(&b'i')
                        && !self
                            .bytes
                            .get(self.pos + 1)
                            .is_some_and(|&nb| nb.is_ascii_alphanumeric() || nb == b'_')
                    {
                        self.pos += 1;
                        self.push_token(TokenKind::CiString(value), start, self.pos);
                    } else {
                        self.push_token(TokenKind::String(value), start, self.pos);
                    }
                    return;
                }
                b'\n' | b'\r' => {
                    self.diags.push(
                        Diagnostic::error("LEX002", "unterminated string literal").with_label(
                            self.span(start, self.pos),
                            "unescaped newline inside string literal",
                        ),
                    );
                    return;
                }
                b'\\' => {
                    if let Some(ch) = self.lex_string_escape(start) {
                        value.push(ch);
                    } else if self.pos >= self.bytes.len()
                        || matches!(self.bytes[self.pos], b'\n' | b'\r')
                    {
                        return;
                    }
                }
                _ => {
                    let ch = self.source[self.pos..].chars().next().unwrap();
                    value.push(ch);
                    self.pos += ch.len_utf8();
                }
            }
        }

        self.diags.push(
            Diagnostic::error("LEX002", "unterminated string literal")
                .with_label(self.span(start, self.bytes.len()), "expected closing `\"`"),
        );
    }

    fn lex_string_escape(&mut self, str_start: usize) -> Option<char> {
        let esc_start = self.pos;
        self.pos += 1;
        if self.pos >= self.bytes.len() {
            self.diags.push(
                Diagnostic::error("LEX002", "unterminated string literal")
                    .with_label(self.span(str_start, self.pos), "expected closing `\"`"),
            );
            return None;
        }

        let esc = self.bytes[self.pos];
        match esc {
            b'\n' | b'\r' => {
                self.diags.push(
                    Diagnostic::error("LEX002", "unterminated string literal").with_label(
                        self.span(str_start, self.pos),
                        "unescaped newline inside string literal",
                    ),
                );
                None
            }
            b'"' => {
                self.pos += 1;
                Some('"')
            }
            b'\\' => {
                self.pos += 1;
                Some('\\')
            }
            b'n' => {
                self.pos += 1;
                Some('\n')
            }
            b'r' => {
                self.pos += 1;
                Some('\r')
            }
            b't' => {
                self.pos += 1;
                Some('\t')
            }
            b'0' => {
                self.pos += 1;
                Some('\0')
            }
            b'x' => {
                self.pos += 1;
                let h1 = self.bytes.get(self.pos).copied();
                let h2 = self.bytes.get(self.pos + 1).copied();
                if let (Some(a), Some(b)) = (h1, h2)
                    && a.is_ascii_hexdigit()
                    && b.is_ascii_hexdigit()
                {
                    let hex = &self.source[self.pos..self.pos + 2];
                    self.pos += 2;
                    let val = u8::from_str_radix(hex, 16).expect("validated two hex digits");
                    Some(char::from(val))
                } else {
                    while self.pos < self.bytes.len()
                        && self.bytes[self.pos].is_ascii_hexdigit()
                        && self.pos < esc_start + 4
                    {
                        self.pos += 1;
                    }
                    self.diags.push(
                        Diagnostic::error(
                            "LEX004",
                            "invalid `\\xNN` hex escape sequence in string literal",
                        )
                        .with_label(
                            self.span(esc_start, self.pos),
                            "expected two hex digits after `\\x`",
                        ),
                    );
                    None
                }
            }
            b'u' => {
                self.pos += 1;
                if self.bytes.get(self.pos) != Some(&b'{') {
                    self.diags.push(
                        Diagnostic::error(
                            "LEX004",
                            "invalid `\\u{...}` Unicode escape in string literal",
                        )
                        .with_label(self.span(esc_start, self.pos), "expected `{` after `\\u`"),
                    );
                    return None;
                }
                self.pos += 1;
                let hex_start = self.pos;
                while self.pos < self.bytes.len() && self.bytes[self.pos].is_ascii_hexdigit() {
                    self.pos += 1;
                }
                let hex_end = self.pos;
                if self.bytes.get(self.pos) != Some(&b'}') {
                    while self.pos < self.bytes.len()
                        && !matches!(self.bytes[self.pos], b'}' | b'"' | b'\n' | b'\r')
                    {
                        self.pos += 1;
                    }
                    if self.bytes.get(self.pos) == Some(&b'}') {
                        self.pos += 1;
                    }
                    self.diags.push(
                        Diagnostic::error(
                            "LEX004",
                            "invalid `\\u{...}` Unicode escape in string literal",
                        )
                        .with_label(
                            self.span(esc_start, self.pos),
                            "expected 1 to 6 hex digits closed by `}`",
                        ),
                    );
                    return None;
                }
                self.pos += 1;
                let hex = &self.source[hex_start..hex_end];
                if hex.is_empty() || hex.len() > 6 {
                    self.diags.push(
                        Diagnostic::error(
                            "LEX004",
                            "invalid `\\u{...}` Unicode escape in string literal",
                        )
                        .with_label(
                            self.span(esc_start, self.pos),
                            "expected 1 to 6 hex digits inside `{...}`",
                        ),
                    );
                    return None;
                }
                let code = u32::from_str_radix(hex, 16).ok();
                match code.and_then(char::from_u32) {
                    Some(ch) => Some(ch),
                    None => {
                        self.diags.push(
                            Diagnostic::error(
                                "LEX004",
                                "invalid Unicode scalar value in `\\u{...}` escape",
                            )
                            .with_label(
                                self.span(esc_start, self.pos),
                                "not a valid Unicode scalar value",
                            ),
                        );
                        None
                    }
                }
            }
            _ => {
                let ch = self.source[self.pos..].chars().next().unwrap();
                self.pos += ch.len_utf8();
                self.diags.push(
                    Diagnostic::error("LEX004", format!("invalid escape sequence `\\{ch}`"))
                        .with_label(self.span(esc_start, self.pos), "unknown escape sequence"),
                );
                None
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn f() -> FileId {
        FileId(0)
    }

    #[test]
    fn lex_comments_and_spans() {
        let src = "// line one\r\n/* block\n   two */ expr // end";
        let out = lex(f(), src).expect("should lex");
        assert_eq!(out.comments.len(), 3);
        assert_eq!(out.comments[0].kind, CommentKind::Line);
        assert_eq!(out.comments[0].text, "// line one");
        assert_eq!(
            &src[out.comments[0].span.start as usize..out.comments[0].span.end as usize],
            "// line one"
        );
        assert_eq!(out.comments[1].kind, CommentKind::Block);
        assert_eq!(out.comments[1].text, "/* block\n   two */");
        assert_eq!(out.comments[2].kind, CommentKind::Line);
        assert_eq!(out.comments[2].text, "// end");

        assert_eq!(out.tokens.len(), 1);
        assert_eq!(out.tokens[0].kind, TokenKind::Ident("expr".into()));
        assert!(out.tokens[0].preceded_by_newline);
    }

    #[test]
    fn lex_strings_and_escapes() {
        let src = r#""a\"\\\/\n" "\n\r\t\0\x41\xff\u{42}\u{1F600}""#;
        // Note: `\/` is invalid escape in string; verify valid escapes separately first.
        let valid = r#""a\"\\\n\r\t\0\x41\xff\u{42}\u{1f600}""#;
        let out = lex(f(), valid).expect("valid escapes");
        assert_eq!(out.tokens.len(), 1);
        assert_eq!(
            out.tokens[0].kind,
            TokenKind::String("a\"\\\n\r\t\0A\u{ff}B\u{1f600}".to_string())
        );

        let err = lex(f(), src).expect_err("invalid \\/ escape in string");
        assert!(err.has_errors());
    }

    #[test]
    fn lex_string_errors() {
        for bad in [
            "\"unterminated",
            "\"line1\nline2\"",
            "\"line1\r\nline2\"",
            "\"bad \\q escape\"",
            "\"bad \\x1\"",
            "\"bad \\xZZ\"",
            "\"bad \\u1234\"",
            "\"bad \\u{}\"",
            "\"bad \\u{1234567}\"",
            "\"bad \\u{D800}\"",
            "\"bad \\u{110000}\"",
            "\"trailing \\",
        ] {
            let err = lex(f(), bad).expect_err(&format!("expected lex error for: {bad}"));
            assert!(err.has_errors());
        }
    }

    #[test]
    fn lex_regex_literals_and_char_classes() {
        let src = r"/[a-z]+/is /[a/b]/ /[a\/b]/ /[a\\]/ /\\/ /\\\// /\/\*[\s\S]*?\*\// /[^]]/ /[]a]/ /a/+";
        let out = lex(f(), src).expect("regexes should lex");
        let regexes: Vec<(&str, &str)> = out
            .tokens
            .iter()
            .filter_map(|t| match &t.kind {
                TokenKind::Regex { pattern, flags } => Some((pattern.as_str(), flags.as_str())),
                _ => None,
            })
            .collect();
        assert_eq!(
            regexes,
            vec![
                ("[a-z]+", "is"),
                ("[a/b]", ""),
                (r"[a\/b]", ""),
                (r"[a\\]", ""),
                (r"\\", ""),
                (r"\\\/", ""),
                (r"\/\*[\s\S]*?\*\/", ""),
                ("[^]]", ""),
                ("[]a]", ""),
                ("a", ""),
            ]
        );
        assert_eq!(out.tokens.last().unwrap().kind, TokenKind::Plus);
    }

    #[test]
    fn lex_regex_and_block_comment_errors() {
        for bad in [
            "/* unterminated",
            "/unterminated",
            r"/escape_eof\",
            "/[unclosed_class",
            "-",
            "$",
            "99999999999999999",
        ] {
            let err = lex(f(), bad).expect_err(&format!("expected lex error for: {bad}"));
            assert!(err.has_errors());
        }
    }

    #[test]
    fn lex_all_punctuation_and_contextual_keywords() {
        let src = "-> = | > < : ? * + @ ( ) , . { } ; use skip trivia fragment start inline prefix postfix left right nonassoc";
        let out = lex(f(), src).expect("should lex");
        assert_eq!(
            out.tokens.iter().map(|t| &t.kind).collect::<Vec<_>>(),
            vec![
                &TokenKind::Arrow,
                &TokenKind::Eq,
                &TokenKind::Pipe,
                &TokenKind::Gt,
                &TokenKind::Lt,
                &TokenKind::Colon,
                &TokenKind::Question,
                &TokenKind::Star,
                &TokenKind::Plus,
                &TokenKind::At,
                &TokenKind::LParen,
                &TokenKind::RParen,
                &TokenKind::Comma,
                &TokenKind::Dot,
                &TokenKind::LBrace,
                &TokenKind::RBrace,
                &TokenKind::Semi,
                &TokenKind::Ident("use".into()),
                &TokenKind::Ident("skip".into()),
                &TokenKind::Ident("trivia".into()),
                &TokenKind::Ident("fragment".into()),
                &TokenKind::Ident("start".into()),
                &TokenKind::Ident("inline".into()),
                &TokenKind::Ident("prefix".into()),
                &TokenKind::Ident("postfix".into()),
                &TokenKind::Ident("left".into()),
                &TokenKind::Ident("right".into()),
                &TokenKind::Ident("nonassoc".into()),
            ]
        );
    }
}
