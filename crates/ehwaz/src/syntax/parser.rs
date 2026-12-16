use crate::arena::FileId;
use crate::diagnostic::{Diagnostic, Diagnostics};
use crate::span::Span;
use crate::syntax::ast::{
    Arm, ChannelDecl, ChannelKind, ChannelTarget, GrammarFile, Ident, Item, PrecTier, RepeatKind,
    RuleBody, RuleDecl, SurfaceExpr, TerminalDecl, TerminalValue, TierFixity, UseDecl, UseTarget,
};
use crate::syntax::lexer::{LexOutput, Token, TokenKind};

pub fn parse(file: FileId, source: &str, tokens: &LexOutput) -> Result<GrammarFile, Diagnostics> {
    let _ = source;
    let mut parser = Parser::new(file, &tokens.tokens);
    let items = parser.parse_file();
    if parser.diags.has_errors() {
        Err(parser.diags)
    } else {
        Ok(GrammarFile {
            file,
            items,
            comments: tokens.comments.clone(),
        })
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Delim {
    Arm,
    Paren,
    Angle,
}

struct Parser<'a> {
    file: FileId,
    tokens: &'a [Token],
    pos: usize,
    diags: Diagnostics,
}

impl<'a> Parser<'a> {
    fn new(file: FileId, tokens: &'a [Token]) -> Self {
        Self {
            file,
            tokens,
            pos: 0,
            diags: Diagnostics::new(),
        }
    }

    fn peek(&self) -> Option<&'a Token> {
        self.tokens.get(self.pos)
    }

    fn peek_n(&self, n: usize) -> Option<&'a Token> {
        self.tokens.get(self.pos + n)
    }

    fn peek_kind(&self) -> Option<&'a TokenKind> {
        self.peek().map(|t| &t.kind)
    }

    fn peek_ident_at(&self, idx: usize) -> Option<&'a str> {
        match self.tokens.get(idx).map(|t| &t.kind) {
            Some(TokenKind::Ident(s)) => Some(s.as_str()),
            _ => None,
        }
    }

    fn advance(&mut self) -> Option<&'a Token> {
        let tok = self.tokens.get(self.pos)?;
        self.pos += 1;
        Some(tok)
    }

    fn eat(&mut self, kind: TokenKind) -> bool {
        if self.peek_kind() == Some(&kind) {
            self.pos += 1;
            true
        } else {
            false
        }
    }

    fn eat_tok(&mut self, kind: TokenKind) -> Option<&'a Token> {
        if self.peek_kind() == Some(&kind) {
            self.advance()
        } else {
            None
        }
    }

    fn eat_optional_semi(&mut self) {
        let _ = self.eat(TokenKind::Semi);
    }

    fn eof_span(&self) -> Span {
        let end = self.tokens.last().map_or(0, |t| t.span.end);
        Span::new(self.file, end, end)
    }

    fn current_span(&self) -> Span {
        self.peek().map_or_else(|| self.eof_span(), |t| t.span)
    }

    fn push_error(
        &mut self,
        code: &'static str,
        message: impl Into<String>,
        span: Span,
        label: impl Into<String>,
    ) {
        self.diags
            .push(Diagnostic::error(code, message).with_label(span, label));
    }

    fn expect_ident(&mut self, context: &str) -> Option<Ident> {
        match self.peek() {
            Some(tok) => match &tok.kind {
                TokenKind::Ident(name) => {
                    let span = tok.span;
                    let name = name.clone();
                    self.pos += 1;
                    Some(Ident { name, span })
                }
                other => {
                    let desc = other.description();
                    let span = tok.span;
                    self.push_error(
                        "SYN001",
                        format!("expected {context}, found {desc}"),
                        span,
                        format!("expected {context}"),
                    );
                    None
                }
            },
            None => {
                let span = self.eof_span();
                self.push_error(
                    "SYN001",
                    format!("expected {context}, found end of file"),
                    span,
                    format!("expected {context}"),
                );
                None
            }
        }
    }

    fn expect_punct(&mut self, kind: TokenKind, expected_desc: &str) -> Option<Span> {
        if let Some(tok) = self.peek() {
            if tok.kind == kind {
                let sp = tok.span;
                self.pos += 1;
                return Some(sp);
            }
            let desc = tok.kind.description();
            let sp = tok.span;
            self.push_error(
                "SYN001",
                format!("expected {expected_desc}, found {desc}"),
                sp,
                format!("expected {expected_desc}"),
            );
            None
        } else {
            let sp = self.eof_span();
            self.push_error(
                "SYN001",
                format!("expected {expected_desc}, found end of file"),
                sp,
                format!("expected {expected_desc}"),
            );
            None
        }
    }

    fn starts_ident_eq_decl(&self, idx: usize) -> bool {
        let Some(TokenKind::Ident(_)) = self.tokens.get(idx).map(|t| &t.kind) else {
            return false;
        };
        match self.tokens.get(idx + 1).map(|t| &t.kind) {
            Some(TokenKind::Eq) => true,
            Some(TokenKind::Lt) => {
                let mut j = idx + 2;
                let mut depth = 1usize;
                while let Some(tok) = self.tokens.get(j) {
                    match tok.kind {
                        TokenKind::Lt => depth += 1,
                        TokenKind::Gt => {
                            depth -= 1;
                            if depth == 0 {
                                return matches!(
                                    self.tokens.get(j + 1).map(|t| &t.kind),
                                    Some(TokenKind::Eq)
                                );
                            }
                        }
                        TokenKind::LParen
                        | TokenKind::RParen
                        | TokenKind::Eq
                        | TokenKind::Semi
                        | TokenKind::Pipe
                        | TokenKind::Arrow => return false,
                        _ => {}
                    }
                    j += 1;
                }
                false
            }
            _ => false,
        }
    }

    fn at_declaration_boundary(&self, paren_depth: usize, angle_depth: usize) -> bool {
        let Some(tok) = self.peek() else {
            return true;
        };
        if paren_depth > 0 || angle_depth > 0 {
            return false;
        }
        if matches!(tok.kind, TokenKind::Semi) {
            return true;
        }
        if self.starts_ident_eq_decl(self.pos) {
            return true;
        }
        if !tok.preceded_by_newline {
            return false;
        }
        match self.peek_ident_at(self.pos) {
            Some("use") => {
                matches!(self.peek_n(1).map(|t| &t.kind), Some(TokenKind::String(_)))
                    || (self.peek_ident_at(self.pos + 1).is_some()
                        && matches!(self.peek_n(2).map(|t| &t.kind), Some(TokenKind::Dot)))
            }
            Some("skip") | Some("trivia") => {
                matches!(
                    self.peek_n(1).map(|t| &t.kind),
                    Some(TokenKind::Regex { .. })
                ) || self.peek_ident_at(self.pos + 1).is_some_and(is_upper_ident)
            }
            Some("fragment") => {
                self.peek_ident_at(self.pos + 1).is_some()
                    && matches!(self.peek_n(2).map(|t| &t.kind), Some(TokenKind::Eq))
            }
            Some("start") => {
                (self.peek_ident_at(self.pos + 1) == Some("inline")
                    && self.starts_ident_eq_decl(self.pos + 2))
                    || self.starts_ident_eq_decl(self.pos + 1)
            }
            Some("inline") => {
                (self.peek_ident_at(self.pos + 1) == Some("start")
                    && self.starts_ident_eq_decl(self.pos + 2))
                    || self.starts_ident_eq_decl(self.pos + 1)
            }
            _ => false,
        }
    }

    fn synchronize_to_decl(&mut self) {
        while let Some(tok) = self.peek() {
            if matches!(tok.kind, TokenKind::Semi) {
                self.pos += 1;
                return;
            }
            if self.at_declaration_boundary(0, 0) {
                return;
            }
            self.pos += 1;
        }
    }

    fn parse_file(&mut self) -> Vec<Item> {
        let mut items = Vec::new();
        while self.peek().is_some() {
            if let Some(tok) = self.eat_tok(TokenKind::Semi) {
                self.push_error(
                    "SYN002",
                    "unexpected `;` at top level",
                    tok.span,
                    "stray semicolon",
                );
                continue;
            }
            if let Some(item) = self.parse_item() {
                items.push(item);
            }
        }
        items
    }

    fn parse_item(&mut self) -> Option<Item> {
        let tok = self.peek()?;
        let TokenKind::Ident(word) = &tok.kind else {
            let desc = tok.kind.description();
            let sp = tok.span;
            self.push_error(
                "SYN002",
                format!("expected top-level declaration, found {desc}"),
                sp,
                "expected `use`, `skip`, `trivia`, `fragment`, terminal, or rule declaration",
            );
            self.pos += 1;
            self.synchronize_to_decl();
            return None;
        };

        let next_is_eq_or_lt = matches!(
            self.peek_n(1).map(|t| &t.kind),
            Some(TokenKind::Eq | TokenKind::Lt)
        );

        match word.as_str() {
            "use" if !next_is_eq_or_lt => self.parse_use_decl(),
            "skip" if !next_is_eq_or_lt => self.parse_channel_decl(ChannelKind::Skip),
            "trivia" if !next_is_eq_or_lt => self.parse_channel_decl(ChannelKind::Trivia),
            "fragment" if !next_is_eq_or_lt => self.parse_fragment_decl(),
            "start" | "inline" if !next_is_eq_or_lt => self.parse_modified_rule_decl(),
            name => {
                let name = name.to_string();
                let sp = tok.span;
                match self.peek_n(1).map(|t| &t.kind) {
                    Some(TokenKind::Eq) => {
                        if is_upper_ident(&name) {
                            self.parse_terminal_decl()
                        } else if is_lower_ident(&name) {
                            self.parse_rule_decl(false, false, None)
                        } else {
                            self.push_error(
                                "SYN003",
                                format!(
                                    "invalid declaration name `{name}`: rules must be lowercase and terminals must be UPPERCASE"
                                ),
                                sp,
                                "invalid identifier casing",
                            );
                            self.pos += 1;
                            self.synchronize_to_decl();
                            None
                        }
                    }
                    Some(TokenKind::Lt) => {
                        if !is_lower_ident(&name) {
                            self.push_error(
                                "SYN003",
                                format!(
                                    "invalid parameterized rule name `{name}`: rule names must be lowercase"
                                ),
                                sp,
                                "expected lowercase rule name",
                            );
                        }
                        self.parse_rule_decl(false, false, None)
                    }
                    _ => {
                        self.push_error(
                            "SYN002",
                            format!("expected `=` or `<` after `{name}` in top-level declaration"),
                            sp,
                            "expected declaration",
                        );
                        self.pos += 1;
                        self.synchronize_to_decl();
                        None
                    }
                }
            }
        }
    }

    fn parse_use_decl(&mut self) -> Option<Item> {
        let use_tok = self.advance()?;
        let start_span = use_tok.span;

        if let Some(tok) = self.peek()
            && let TokenKind::String(path) = &tok.kind
        {
            let path = path.clone();
            let path_span = tok.span;
            self.pos += 1;
            self.eat_optional_semi();
            return Some(Item::Use(UseDecl {
                target: UseTarget::File { path, path_span },
                span: start_span.merge(path_span),
            }));
        }

        let first = match self.expect_ident("module path or file string in `use` declaration") {
            Some(id) => id,
            None => {
                self.synchronize_to_decl();
                return None;
            }
        };

        let mut segments = vec![first];
        let mut names = Vec::new();
        let mut end_span;

        loop {
            if self.expect_punct(TokenKind::Dot, "`.`").is_none() {
                self.synchronize_to_decl();
                return None;
            }
            if let Some(lbrace) = self.eat_tok(TokenKind::LBrace) {
                if let Some(rbrace) = self.eat_tok(TokenKind::RBrace) {
                    self.push_error(
                        "SYN004",
                        "empty import group `{}` in `use` declaration",
                        lbrace.span.merge(rbrace.span),
                        "expected at least one imported name",
                    );
                    self.eat_optional_semi();
                    return None;
                }
                loop {
                    let Some(item) = self.expect_ident("imported item name") else {
                        self.synchronize_to_decl();
                        return None;
                    };
                    names.push(item);
                    if self.eat(TokenKind::Comma) {
                        if matches!(self.peek_kind(), Some(TokenKind::RBrace)) {
                            break;
                        }
                    } else {
                        break;
                    }
                }
                let Some(rbrace_span) = self.expect_punct(TokenKind::RBrace, "`}`") else {
                    self.synchronize_to_decl();
                    return None;
                };
                end_span = rbrace_span;
                break;
            } else {
                let Some(seg) = self.expect_ident("imported item or submodule name") else {
                    self.synchronize_to_decl();
                    return None;
                };
                end_span = seg.span;
                segments.push(seg);
                if !matches!(self.peek_kind(), Some(TokenKind::Dot)) {
                    let last = segments.pop().expect("just pushed");
                    names.push(last);
                    break;
                }
            }
        }

        self.eat_optional_semi();
        Some(Item::Use(UseDecl {
            target: UseTarget::Module {
                prefix: segments,
                names,
            },
            span: start_span.merge(end_span),
        }))
    }

    fn parse_channel_decl(&mut self, kind: ChannelKind) -> Option<Item> {
        let kw_tok = self.advance()?;
        let start_span = kw_tok.span;
        let kw_name = match kind {
            ChannelKind::Skip => "skip",
            ChannelKind::Trivia => "trivia",
        };

        let mut targets = Vec::new();
        loop {
            match self.peek() {
                Some(tok) => match &tok.kind {
                    TokenKind::Ident(name) => {
                        let sp = tok.span;
                        let name = name.clone();
                        self.pos += 1;
                        if !is_upper_ident(&name) {
                            self.push_error(
                                "SYN005",
                                format!(
                                    "`{kw_name}` target `{name}` must be an UPPERCASE terminal or `/regex/`"
                                ),
                                sp,
                                "expected UPPERCASE terminal name",
                            );
                        }
                        targets.push(ChannelTarget::Ident(Ident { name, span: sp }));
                    }
                    TokenKind::Regex { pattern, flags } => {
                        let sp = tok.span;
                        let pattern = pattern.clone();
                        let flags = flags.clone();
                        self.pos += 1;
                        targets.push(ChannelTarget::Regex {
                            pattern,
                            flags,
                            span: sp,
                        });
                    }
                    other => {
                        let desc = other.description();
                        let sp = tok.span;
                        self.push_error(
                            "SYN005",
                            format!(
                                "expected UPPERCASE terminal or `/regex/` in `{kw_name}` declaration, found {desc}"
                            ),
                            sp,
                            "expected terminal name or `/regex/`",
                        );
                        self.synchronize_to_decl();
                        return None;
                    }
                },
                None => {
                    let sp = self.eof_span();
                    self.push_error(
                        "SYN005",
                        format!("expected target in `{kw_name}` declaration, found end of file"),
                        sp,
                        "expected terminal name or `/regex/`",
                    );
                    return None;
                }
            }

            if !self.eat(TokenKind::Comma) {
                break;
            }
        }

        let end_span = targets
            .last()
            .map(|t| match t {
                ChannelTarget::Ident(id) => id.span,
                ChannelTarget::Regex { span, .. } => *span,
            })
            .unwrap_or(start_span);
        self.eat_optional_semi();
        Some(Item::Channel(ChannelDecl {
            kind,
            targets,
            span: start_span.merge(end_span),
        }))
    }

    fn parse_fragment_decl(&mut self) -> Option<Item> {
        let frag_tok = self.advance()?;
        let frag_span = frag_tok.span;
        let Some(name) = self.expect_ident("UPPERCASE fragment name") else {
            self.synchronize_to_decl();
            return None;
        };
        if !is_upper_ident(&name.name) {
            self.push_error(
                "SYN006",
                format!("fragment name `{}` must be UPPERCASE", name.name),
                name.span,
                "expected UPPERCASE identifier",
            );
        }
        if self.expect_punct(TokenKind::Eq, "`=`").is_none() {
            self.synchronize_to_decl();
            return None;
        }
        let value = match self.peek() {
            Some(tok) => match &tok.kind {
                TokenKind::Regex { pattern, flags } => {
                    let sp = tok.span;
                    let val = TerminalValue::Regex {
                        pattern: pattern.clone(),
                        flags: flags.clone(),
                        span: sp,
                    };
                    self.pos += 1;
                    val
                }
                other => {
                    let desc = other.description();
                    let sp = tok.span;
                    self.push_error(
                        "SYN006",
                        format!(
                            "fragment `{}` requires a `/regex/` literal, found {desc}",
                            name.name
                        ),
                        sp,
                        "expected `/regex/` literal",
                    );
                    self.synchronize_to_decl();
                    return None;
                }
            },
            None => {
                let sp = self.eof_span();
                self.push_error(
                    "SYN006",
                    format!("expected `/regex/` literal for fragment `{}`", name.name),
                    sp,
                    "expected `/regex/` literal",
                );
                return None;
            }
        };

        let val_span = match &value {
            TerminalValue::Regex { span, .. } | TerminalValue::Literal { span, .. } => *span,
        };
        self.eat_optional_semi();
        Some(Item::Terminal(TerminalDecl {
            is_fragment: true,
            name,
            value,
            span: frag_span.merge(val_span),
        }))
    }

    fn parse_terminal_decl(&mut self) -> Option<Item> {
        let name = self.expect_ident("UPPERCASE terminal name")?;
        if self.expect_punct(TokenKind::Eq, "`=`").is_none() {
            self.synchronize_to_decl();
            return None;
        }
        let value = match self.peek() {
            Some(tok) => match &tok.kind {
                TokenKind::Regex { pattern, flags } => {
                    let sp = tok.span;
                    let val = TerminalValue::Regex {
                        pattern: pattern.clone(),
                        flags: flags.clone(),
                        span: sp,
                    };
                    self.pos += 1;
                    val
                }
                TokenKind::String(s) => {
                    let sp = tok.span;
                    let val = TerminalValue::Literal {
                        value: s.clone(),
                        span: sp,
                    };
                    self.pos += 1;
                    val
                }
                other => {
                    let desc = other.description();
                    let sp = tok.span;
                    self.push_error(
                        "SYN007",
                        format!(
                            "terminal `{}` requires a `/regex/` or string literal, found {desc}",
                            name.name
                        ),
                        sp,
                        "expected `/regex/` or string literal",
                    );
                    self.synchronize_to_decl();
                    return None;
                }
            },
            None => {
                let sp = self.eof_span();
                self.push_error(
                    "SYN007",
                    format!(
                        "expected `/regex/` or string literal for terminal `{}`",
                        name.name
                    ),
                    sp,
                    "expected `/regex/` or string literal",
                );
                return None;
            }
        };
        let val_span = match &value {
            TerminalValue::Regex { span, .. } | TerminalValue::Literal { span, .. } => *span,
        };
        self.eat_optional_semi();
        Some(Item::Terminal(TerminalDecl {
            is_fragment: false,
            span: name.span.merge(val_span),
            name,
            value,
        }))
    }

    fn parse_modified_rule_decl(&mut self) -> Option<Item> {
        let mut is_start = false;
        let mut is_inline = false;
        let mut start_span: Option<Span> = None;

        while let Some(word) = self.peek_ident_at(self.pos) {
            let next_is_header_end = matches!(
                self.peek_n(1).map(|t| &t.kind),
                Some(TokenKind::Eq | TokenKind::Lt)
            );
            if next_is_header_end {
                break;
            }
            match word {
                "start" => {
                    let sp = self.advance()?.span;
                    start_span.get_or_insert(sp);
                    if is_start {
                        self.push_error(
                            "SYN008",
                            "duplicate `start` modifier on rule declaration",
                            sp,
                            "duplicate `start`",
                        );
                    }
                    is_start = true;
                }
                "inline" => {
                    let sp = self.advance()?.span;
                    start_span.get_or_insert(sp);
                    if is_inline {
                        self.push_error(
                            "SYN008",
                            "duplicate `inline` modifier on rule declaration",
                            sp,
                            "duplicate `inline`",
                        );
                    }
                    is_inline = true;
                }
                _ => break,
            }
        }

        self.parse_rule_decl(is_start, is_inline, start_span)
    }

    fn parse_rule_decl(
        &mut self,
        is_start: bool,
        is_inline: bool,
        modifier_span: Option<Span>,
    ) -> Option<Item> {
        let Some(name) = self.expect_ident("lowercase rule name") else {
            self.synchronize_to_decl();
            return None;
        };
        if is_upper_ident(&name.name) {
            self.push_error(
                "SYN008",
                format!(
                    "`start`/`inline` cannot modify terminal `{}` (rule names must be lowercase)",
                    name.name
                ),
                name.span,
                "expected lowercase rule name",
            );
        } else if !is_lower_ident(&name.name) {
            self.push_error(
                "SYN008",
                format!("rule name `{}` must be lowercase", name.name),
                name.span,
                "expected lowercase rule name",
            );
        }

        let start_span = modifier_span.unwrap_or(name.span);

        let mut params = Vec::new();
        if let Some(lt_tok) = self.eat_tok(TokenKind::Lt) {
            if let Some(gt_tok) = self.eat_tok(TokenKind::Gt) {
                self.push_error(
                    "SYN009",
                    "empty rule parameter list `<>` is not allowed",
                    lt_tok.span.merge(gt_tok.span),
                    "expected at least one parameter",
                );
            } else {
                loop {
                    let Some(param) = self.expect_ident("rule parameter name") else {
                        self.synchronize_to_decl();
                        return None;
                    };
                    params.push(param);
                    if self.eat(TokenKind::Comma) {
                        if matches!(self.peek_kind(), Some(TokenKind::Gt)) {
                            self.push_error(
                                "SYN009",
                                "expected parameter name after `,`",
                                self.current_span(),
                                "trailing comma in parameter list",
                            );
                            break;
                        }
                    } else {
                        break;
                    }
                }
                if self.expect_punct(TokenKind::Gt, "`>`").is_none() {
                    self.synchronize_to_decl();
                    return None;
                }
            }
        }

        if self.expect_punct(TokenKind::Eq, "`=`").is_none() {
            self.synchronize_to_decl();
            return None;
        }

        let body = self.parse_rule_body(&name);
        let body_end = rule_body_span(&body).unwrap_or(name.span);
        self.eat_optional_semi();

        Some(Item::Rule(RuleDecl {
            is_start,
            is_inline,
            name,
            params,
            body,
            span: start_span.merge(body_end),
        }))
    }

    fn parse_rule_body(&mut self, rule_name: &Ident) -> RuleBody {
        let had_leading_pipe = self.eat(TokenKind::Pipe);

        if !had_leading_pipe && let Some(semi) = self.eat_tok(TokenKind::Semi) {
            return RuleBody::Arms(vec![Arm {
                expr: SurfaceExpr::Empty(semi.span),
                variant: None,
                span: semi.span,
            }]);
        }

        let mut atoms = Vec::new();
        if !had_leading_pipe && matches!(self.peek_kind(), Some(TokenKind::Gt)) {
            let sp = self.current_span();
            self.push_error(
                "SYN010",
                format!(
                    "expected at least one atom arm before precedence tier `>` in rule `{}`",
                    rule_name.name
                ),
                sp,
                "expected atom arm before `>`",
            );
        } else if !had_leading_pipe && self.at_declaration_boundary(0, 0) {
            let sp = self.current_span();
            self.push_error(
                "SYN010",
                format!("expected rule body after `=` in rule `{}`", rule_name.name),
                sp,
                "expected expression",
            );
            return RuleBody::Arms(atoms);
        } else {
            atoms.push(self.parse_arm());
            while self.eat(TokenKind::Pipe) {
                atoms.push(self.parse_arm());
            }
        }

        if !matches!(self.peek_kind(), Some(TokenKind::Gt)) {
            return RuleBody::Arms(atoms);
        }

        let mut tiers = Vec::new();
        while let Some(gt_tok) = self.eat_tok(TokenKind::Gt) {
            let (fixity, fixity_span) = self.parse_tier_fixity();
            let _ = self.eat(TokenKind::Pipe);

            let mut tier_arms = Vec::new();
            if self.at_declaration_boundary(0, 0) || matches!(self.peek_kind(), Some(TokenKind::Gt))
            {
                self.push_error(
                    "SYN011",
                    "expected at least one arm in precedence tier",
                    self.current_span(),
                    "expected tier arm",
                );
            } else {
                tier_arms.push(self.parse_arm());
                while self.eat(TokenKind::Pipe) {
                    tier_arms.push(self.parse_arm());
                }
            }

            let tier_end = tier_arms.last().map_or(fixity_span, |a| a.span);
            tiers.push(PrecTier {
                fixity,
                fixity_span,
                arms: tier_arms,
                span: gt_tok.span.merge(tier_end),
            });
        }

        RuleBody::Precedence { atoms, tiers }
    }

    fn parse_tier_fixity(&mut self) -> (TierFixity, Span) {
        match self.peek() {
            Some(tok) => match &tok.kind {
                TokenKind::Ident(word) => {
                    let sp = tok.span;
                    let parsed = match word.as_str() {
                        "prefix" => Some(TierFixity::Prefix),
                        "postfix" => Some(TierFixity::Postfix),
                        "left" => Some(TierFixity::Left),
                        "right" => Some(TierFixity::Right),
                        "nonassoc" => Some(TierFixity::Nonassoc),
                        _ => None,
                    };
                    if let Some(fixity) = parsed {
                        self.pos += 1;
                        (fixity, sp)
                    } else {
                        self.push_error(
                            "SYN011",
                            format!(
                                "invalid precedence tier fixity `{word}`; expected `prefix`, `postfix`, `left`, `right`, or `nonassoc`"
                            ),
                            sp,
                            "expected tier fixity",
                        );
                        self.pos += 1;
                        (TierFixity::Left, sp)
                    }
                }
                other => {
                    let sp = tok.span;
                    let desc = other.description();
                    self.push_error(
                        "SYN011",
                        format!(
                            "expected precedence tier fixity (`prefix`, `postfix`, `left`, `right`, or `nonassoc`) after `>`, found {desc}"
                        ),
                        sp,
                        "expected tier fixity",
                    );
                    (TierFixity::Left, sp)
                }
            },
            None => {
                let sp = self.eof_span();
                self.push_error(
                    "SYN011",
                    "expected precedence tier fixity after `>`, found end of file",
                    sp,
                    "expected tier fixity",
                );
                (TierFixity::Left, sp)
            }
        }
    }

    fn parse_arm(&mut self) -> Arm {
        if let Some(arrow) = self.eat_tok(TokenKind::Arrow) {
            let empty_span = Span::new(self.file, arrow.span.start, arrow.span.start);
            let variant = self.expect_ident("variant name after `->`");
            self.finish_arm_tail();
            let end = variant.as_ref().map_or(arrow.span, |v| v.span);
            return Arm {
                expr: SurfaceExpr::Empty(empty_span),
                variant,
                span: arrow.span.merge(end),
            };
        }

        if self.at_declaration_boundary(0, 0)
            || matches!(self.peek_kind(), Some(TokenKind::Pipe | TokenKind::Gt))
        {
            let sp = self.current_span();
            self.push_error(
                "SYN012",
                "expected expression in rule arm",
                sp,
                "expected expression",
            );
            return Arm {
                expr: SurfaceExpr::Empty(sp),
                variant: None,
                span: sp,
            };
        }

        let expr = self.parse_seq_expr(Delim::Arm);
        if let Some(arrow) = self.eat_tok(TokenKind::Arrow) {
            let variant = self.expect_ident("variant name after `->`");
            self.finish_arm_tail();
            let end = variant.as_ref().map_or(arrow.span, |v| v.span);
            return Arm {
                span: expr.span().merge(end),
                expr,
                variant,
            };
        }

        if !self.at_declaration_boundary(0, 0)
            && !matches!(self.peek_kind(), Some(TokenKind::Pipe | TokenKind::Gt))
        {
            let sp = self.current_span();
            let desc = self
                .peek_kind()
                .map_or("end of file", TokenKind::description);
            self.push_error(
                "SYN012",
                format!("unexpected {desc} in rule arm"),
                sp,
                "unexpected token",
            );
            self.sync_to_arm_end();
        }

        Arm {
            span: expr.span(),
            expr,
            variant: None,
        }
    }

    fn finish_arm_tail(&mut self) {
        if !self.at_declaration_boundary(0, 0)
            && !matches!(self.peek_kind(), Some(TokenKind::Pipe | TokenKind::Gt))
        {
            let sp = self.current_span();
            let desc = self
                .peek_kind()
                .map_or("end of file", TokenKind::description);
            self.push_error(
                "SYN012",
                format!("unexpected {desc} after `-> VariantName`"),
                sp,
                "expected `|`, `>`, or new declaration",
            );
            self.sync_to_arm_end();
        }
    }

    fn sync_to_arm_end(&mut self) {
        while let Some(tok) = self.peek() {
            if self.at_declaration_boundary(0, 0)
                || matches!(tok.kind, TokenKind::Pipe | TokenKind::Gt)
            {
                return;
            }
            self.pos += 1;
        }
    }

    fn parse_alt_expr(&mut self, delim: Delim) -> SurfaceExpr {
        let first = self.parse_seq_expr(delim);
        if !self.eat(TokenKind::Pipe) {
            return first;
        }
        let mut arms = vec![first];
        loop {
            if self.at_seq_end(delim) {
                self.push_error(
                    "SYN013",
                    "expected expression after `|`",
                    self.current_span(),
                    "expected alternative expression",
                );
                break;
            }
            arms.push(self.parse_seq_expr(delim));
            if !self.eat(TokenKind::Pipe) {
                break;
            }
        }
        let span = arms
            .first()
            .unwrap()
            .span()
            .merge(arms.last().unwrap().span());
        SurfaceExpr::Alt { arms, span }
    }

    fn at_seq_end(&self, delim: Delim) -> bool {
        match delim {
            Delim::Arm => {
                self.at_declaration_boundary(0, 0)
                    || matches!(
                        self.peek_kind(),
                        Some(TokenKind::Pipe | TokenKind::Gt | TokenKind::Arrow)
                    )
            }
            Delim::Paren => {
                self.peek().is_none()
                    || self.starts_ident_eq_decl(self.pos)
                    || matches!(
                        self.peek_kind(),
                        Some(
                            TokenKind::RParen
                                | TokenKind::Pipe
                                | TokenKind::Semi
                                | TokenKind::Eq
                                | TokenKind::Arrow
                                | TokenKind::Comma
                                | TokenKind::Gt
                        )
                    )
            }
            Delim::Angle => {
                self.peek().is_none()
                    || self.starts_ident_eq_decl(self.pos)
                    || matches!(
                        self.peek_kind(),
                        Some(
                            TokenKind::Gt
                                | TokenKind::Comma
                                | TokenKind::Pipe
                                | TokenKind::Semi
                                | TokenKind::Eq
                                | TokenKind::Arrow
                                | TokenKind::RParen
                        )
                    )
            }
        }
    }

    fn parse_seq_expr(&mut self, delim: Delim) -> SurfaceExpr {
        let mut items = Vec::new();
        while !self.at_seq_end(delim) {
            items.push(self.parse_labeled_item(delim));
        }

        if items.is_empty() {
            let sp = self.current_span();
            self.push_error(
                "SYN013",
                "expected expression",
                sp,
                "expected expression here",
            );
            return SurfaceExpr::Empty(sp);
        }

        if items.len() == 1 {
            items.pop().unwrap()
        } else {
            let span = items
                .first()
                .unwrap()
                .span()
                .merge(items.last().unwrap().span());
            SurfaceExpr::Seq { items, span }
        }
    }

    fn parse_labeled_item(&mut self, delim: Delim) -> SurfaceExpr {
        if matches!(self.peek_kind(), Some(TokenKind::Ident(_)))
            && matches!(self.peek_n(1).map(|t| &t.kind), Some(TokenKind::Colon))
        {
            let name = self.expect_ident("field label").expect("checked Ident");
            let colon_span = self.advance().expect("checked Colon").span;
            if self.at_seq_end(delim) {
                self.push_error(
                    "SYN014",
                    format!("expected expression after label `{}:`", name.name),
                    colon_span,
                    "expected labeled expression",
                );
                return SurfaceExpr::Empty(name.span.merge(colon_span));
            }
            let expr = self.parse_postfix_expr(delim);
            let span = name.span.merge(expr.span());
            return SurfaceExpr::Label {
                name,
                expr: Box::new(expr),
                span,
            };
        }
        self.parse_postfix_expr(delim)
    }

    fn parse_postfix_expr(&mut self, delim: Delim) -> SurfaceExpr {
        let mut expr = self.parse_atom(delim);
        loop {
            let kind = match self.peek_kind() {
                Some(TokenKind::Question) => RepeatKind::Optional,
                Some(TokenKind::Star) => RepeatKind::ZeroOrMore,
                Some(TokenKind::Plus) => RepeatKind::OneOrMore,
                _ => break,
            };
            let op_tok = self.advance().expect("checked op");
            let span = expr.span().merge(op_tok.span);
            expr = SurfaceExpr::Repeat {
                inner: Box::new(expr),
                kind,
                span,
            };
        }
        expr
    }

    fn parse_atom(&mut self, delim: Delim) -> SurfaceExpr {
        let Some(tok) = self.peek() else {
            let sp = self.eof_span();
            self.push_error("SYN013", "unexpected end of file", sp, "expected atom");
            return SurfaceExpr::Empty(sp);
        };
        let sp = tok.span;

        match &tok.kind {
            TokenKind::String(value) => {
                let value = value.clone();
                self.pos += 1;
                SurfaceExpr::Literal { value, span: sp }
            }
            TokenKind::Regex { pattern, flags } => {
                let pattern = pattern.clone();
                let flags = flags.clone();
                self.pos += 1;
                SurfaceExpr::Regex {
                    pattern,
                    flags,
                    span: sp,
                }
            }
            TokenKind::LParen => {
                self.pos += 1;
                if let Some(rparen) = self.eat_tok(TokenKind::RParen) {
                    return SurfaceExpr::Empty(sp.merge(rparen.span));
                }
                let inner = self.parse_alt_expr(Delim::Paren);
                if let Some(rparen) = self.eat_tok(TokenKind::RParen) {
                    SurfaceExpr::Group {
                        span: sp.merge(rparen.span),
                        inner: Box::new(inner),
                    }
                } else {
                    if matches!(self.peek_kind(), Some(TokenKind::Arrow)) {
                        self.push_error(
                            "SYN015",
                            "`-> Variant` is only allowed on top-level arms, not inside parentheses",
                            self.current_span(),
                            "remove `-> Variant` from inside `(...)`",
                        );
                    } else {
                        self.push_error(
                            "SYN015",
                            "unclosed `(` in expression",
                            sp,
                            "matching `)` not found",
                        );
                    }
                    self.sync_inside_parens();
                    SurfaceExpr::Group {
                        span: sp.merge(inner.span()),
                        inner: Box::new(inner),
                    }
                }
            }
            TokenKind::Ident(name) => {
                let ident = Ident {
                    name: name.clone(),
                    span: sp,
                };
                self.pos += 1;
                if let Some(lt) = self.eat_tok(TokenKind::Lt) {
                    let args = self.parse_template_args(lt.span);
                    let end = args.last().map_or(lt.span, SurfaceExpr::span);
                    let full_span = if self
                        .tokens
                        .get(self.pos.saturating_sub(1))
                        .is_some_and(|t| t.kind == TokenKind::Gt)
                    {
                        ident.span.merge(self.tokens[self.pos - 1].span)
                    } else {
                        ident.span.merge(end)
                    };
                    SurfaceExpr::Ident {
                        name: ident,
                        args,
                        span: full_span,
                    }
                } else {
                    SurfaceExpr::Ident {
                        name: ident,
                        args: Vec::new(),
                        span: sp,
                    }
                }
            }
            other => {
                let desc = other.description();
                self.push_error(
                    "SYN013",
                    format!("expected expression atom, found {desc}"),
                    sp,
                    "unexpected token",
                );
                let _ = delim;
                self.pos += 1;
                SurfaceExpr::Empty(sp)
            }
        }
    }

    fn parse_template_args(&mut self, lt_span: Span) -> Vec<SurfaceExpr> {
        let mut args = Vec::new();
        if let Some(gt) = self.eat_tok(TokenKind::Gt) {
            self.push_error(
                "SYN016",
                "empty template argument list `<>` is not allowed",
                lt_span.merge(gt.span),
                "expected at least one template argument",
            );
            return args;
        }

        loop {
            if self.at_seq_end(Delim::Angle) {
                self.push_error(
                    "SYN016",
                    "expected template argument inside `<...>`",
                    self.current_span(),
                    "expected expression",
                );
                break;
            }
            args.push(self.parse_alt_expr(Delim::Angle));
            if self.eat(TokenKind::Comma) {
                if matches!(self.peek_kind(), Some(TokenKind::Gt)) {
                    self.push_error(
                        "SYN016",
                        "expected template argument after `,`",
                        self.current_span(),
                        "trailing comma in template arguments",
                    );
                    break;
                }
            } else {
                break;
            }
        }

        if self.eat_tok(TokenKind::Gt).is_none() {
            self.push_error(
                "SYN016",
                "unclosed `<` in parameterized rule reference",
                lt_span,
                "expected closing `>` (or quote literal `\"<\"`)",
            );
            self.sync_inside_angles();
        }
        args
    }

    fn sync_inside_parens(&mut self) {
        let mut depth = 1usize;
        while let Some(tok) = self.peek() {
            if self.starts_ident_eq_decl(self.pos)
                || matches!(tok.kind, TokenKind::Semi | TokenKind::Eq)
            {
                return;
            }
            match tok.kind {
                TokenKind::LParen => {
                    depth += 1;
                    self.pos += 1;
                }
                TokenKind::RParen => {
                    self.pos += 1;
                    depth -= 1;
                    if depth == 0 {
                        return;
                    }
                }
                _ => {
                    self.pos += 1;
                }
            }
        }
    }

    fn sync_inside_angles(&mut self) {
        let mut depth = 1usize;
        while let Some(tok) = self.peek() {
            if self.starts_ident_eq_decl(self.pos)
                || matches!(tok.kind, TokenKind::Semi | TokenKind::Eq)
            {
                return;
            }
            match tok.kind {
                TokenKind::Lt => {
                    depth += 1;
                    self.pos += 1;
                }
                TokenKind::Gt => {
                    self.pos += 1;
                    depth -= 1;
                    if depth == 0 {
                        return;
                    }
                }
                _ => {
                    self.pos += 1;
                }
            }
        }
    }
}

fn rule_body_span(body: &RuleBody) -> Option<Span> {
    match body {
        RuleBody::Arms(arms) => arms.last().map(|a| a.span),
        RuleBody::Precedence { atoms, tiers } => tiers
            .last()
            .map(|t| t.span)
            .or_else(|| atoms.last().map(|a| a.span)),
    }
}

pub(crate) fn is_upper_ident(name: &str) -> bool {
    name.chars().any(|c| c.is_ascii_uppercase()) && !name.chars().any(|c| c.is_ascii_lowercase())
}

pub(crate) fn is_lower_ident(name: &str) -> bool {
    !is_upper_ident(name)
        && name
            .chars()
            .next()
            .is_some_and(|c| c.is_ascii_lowercase() || c == '_')
        && name.chars().any(|c| c.is_ascii_lowercase())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::syntax::parse_grammar;

    fn parse_ok(src: &str) -> GrammarFile {
        parse_grammar(FileId(0), src).unwrap_or_else(|diags| {
            panic!(
                "expected parse success, got {} error(s): {:#?}",
                diags.len(),
                diags.into_vec()
            )
        })
    }

    #[test]
    fn parse_top_level_declarations() {
        let src = r#"
use std.IDENT
use a.b.{NUM, STR};
use "common.ehwaz"

skip WS, /\/\/[^\n]*/
trivia COMMENT_ML;

fragment DIGIT = /[0-9]/
NUMBER = /[0-9]+/i
PLUS = "+"

start inline expr = NUMBER
inline start helper<T, SEP> = T (SEP T)*;
"#;
        let file = parse_ok(src);
        assert_eq!(file.items.len(), 10);

        match &file.items[0] {
            Item::Use(u) => match &u.target {
                UseTarget::Module { prefix, names } => {
                    assert_eq!(
                        prefix.iter().map(|i| i.name.as_str()).collect::<Vec<_>>(),
                        vec!["std"]
                    );
                    assert_eq!(
                        names.iter().map(|i| i.name.as_str()).collect::<Vec<_>>(),
                        vec!["IDENT"]
                    );
                }
                _ => panic!("expected module use"),
            },
            _ => panic!("expected use"),
        }
        match &file.items[1] {
            Item::Use(u) => match &u.target {
                UseTarget::Module { prefix, names } => {
                    assert_eq!(
                        prefix.iter().map(|i| i.name.as_str()).collect::<Vec<_>>(),
                        vec!["a", "b"]
                    );
                    assert_eq!(
                        names.iter().map(|i| i.name.as_str()).collect::<Vec<_>>(),
                        vec!["NUM", "STR"]
                    );
                }
                _ => panic!("expected module use"),
            },
            _ => panic!("expected use"),
        }
        match &file.items[2] {
            Item::Use(u) => match &u.target {
                UseTarget::File { path, .. } => assert_eq!(path, "common.ehwaz"),
                _ => panic!("expected file use"),
            },
            _ => panic!("expected use"),
        }
        match &file.items[3] {
            Item::Channel(c) => {
                assert_eq!(c.kind, ChannelKind::Skip);
                assert_eq!(c.targets.len(), 2);
            }
            _ => panic!("expected channel"),
        }
        match &file.items[4] {
            Item::Channel(c) => {
                assert_eq!(c.kind, ChannelKind::Trivia);
                assert_eq!(c.targets.len(), 1);
            }
            _ => panic!("expected channel"),
        }
        match &file.items[5] {
            Item::Terminal(t) => {
                assert!(t.is_fragment);
                assert_eq!(t.name.name, "DIGIT");
            }
            _ => panic!("expected fragment"),
        }
        match &file.items[6] {
            Item::Terminal(t) => {
                assert!(!t.is_fragment);
                assert_eq!(t.name.name, "NUMBER");
                match &t.value {
                    TerminalValue::Regex { pattern, flags, .. } => {
                        assert_eq!(pattern, "[0-9]+");
                        assert_eq!(flags, "i");
                    }
                    _ => panic!("expected regex"),
                }
            }
            _ => panic!("expected terminal"),
        }
        match &file.items[8] {
            Item::Rule(r) => {
                assert!(r.is_start);
                assert!(r.is_inline);
                assert_eq!(r.name.name, "expr");
            }
            _ => panic!("expected rule"),
        }
        match &file.items[9] {
            Item::Rule(r) => {
                assert!(r.is_start);
                assert!(r.is_inline);
                assert_eq!(r.name.name, "helper");
                assert_eq!(
                    r.params.iter().map(|p| p.name.as_str()).collect::<Vec<_>>(),
                    vec!["T", "SEP"]
                );
            }
            _ => panic!("expected rule"),
        }
    }

    #[test]
    fn parse_label_and_repeat_precedence() {
        let src = r#"
block = stmts:stmt* (":" ty:IDENT)?
"#;
        let file = parse_ok(src);
        let Item::Rule(r) = &file.items[0] else {
            panic!("expected rule");
        };
        let RuleBody::Arms(arms) = &r.body else {
            panic!("expected arms");
        };
        let SurfaceExpr::Seq { items, .. } = &arms[0].expr else {
            panic!("expected seq");
        };
        assert_eq!(items.len(), 2);

        // stmts:stmt* => Label("stmts", Repeat(Ident("stmt"), ZeroOrMore))
        match &items[0] {
            SurfaceExpr::Label { name, expr, .. } => {
                assert_eq!(name.name, "stmts");
                match expr.as_ref() {
                    SurfaceExpr::Repeat { inner, kind, .. } => {
                        assert_eq!(*kind, RepeatKind::ZeroOrMore);
                        match inner.as_ref() {
                            SurfaceExpr::Ident { name, args, .. } => {
                                assert_eq!(name.name, "stmt");
                                assert!(args.is_empty());
                            }
                            other => panic!("unexpected inner: {other:?}"),
                        }
                    }
                    other => panic!("unexpected repeat: {other:?}"),
                }
            }
            other => panic!("unexpected first item: {other:?}"),
        }

        // (":" ty:IDENT)? => Repeat(Group(Seq([Literal(":"), Label("ty", Ident("IDENT"))])), Optional)
        match &items[1] {
            SurfaceExpr::Repeat { inner, kind, .. } => {
                assert_eq!(*kind, RepeatKind::Optional);
                match inner.as_ref() {
                    SurfaceExpr::Group { inner, .. } => match inner.as_ref() {
                        SurfaceExpr::Seq { items, .. } => {
                            assert_eq!(items.len(), 2);
                            assert!(
                                matches!(&items[0], SurfaceExpr::Literal { value, .. } if value == ":")
                            );
                            assert!(
                                matches!(&items[1], SurfaceExpr::Label { name, .. } if name.name == "ty")
                            );
                        }
                        other => panic!("unexpected group inner: {other:?}"),
                    },
                    other => panic!("unexpected group: {other:?}"),
                }
            }
            other => panic!("unexpected second item: {other:?}"),
        }
    }

    #[test]
    fn parse_precedence_tiers_and_contextual_fields() {
        let src = r#"
expr = NUMBER -> Lit
     | IDENT  -> Var
     > prefix
       "-" operand:expr -> Neg
     | "!" operand:expr -> Not
     > postfix
       operand:expr "?" -> Try
     > left
       left:expr "*" right:expr -> Mul
     | left:expr "/" right:expr -> Div
     > right
       left:expr "^" right:expr -> Pow
     > nonassoc
       left:expr "==" right:expr -> Eq
"#;
        let file = parse_ok(src);
        let Item::Rule(r) = &file.items[0] else {
            panic!("expected rule");
        };
        let RuleBody::Precedence { atoms, tiers } = &r.body else {
            panic!("expected precedence body");
        };
        assert_eq!(atoms.len(), 2);
        assert_eq!(atoms[0].variant.as_ref().unwrap().name, "Lit");
        assert_eq!(atoms[1].variant.as_ref().unwrap().name, "Var");

        assert_eq!(tiers.len(), 5);
        assert_eq!(tiers[0].fixity, TierFixity::Prefix);
        assert_eq!(tiers[0].arms.len(), 2);
        assert_eq!(tiers[1].fixity, TierFixity::Postfix);
        assert_eq!(tiers[2].fixity, TierFixity::Left);
        assert_eq!(tiers[2].arms.len(), 2);
        assert_eq!(tiers[3].fixity, TierFixity::Right);
        assert_eq!(tiers[4].fixity, TierFixity::Nonassoc);
    }

    #[test]
    fn parse_parameterized_rule_calls_and_nested_angles() {
        let src = r#"
sep_by<T, SEP> = T (SEP T)*
call = items:sep_by<expr, ",">
     | nested:sep_by<pair<IDENT, (a | b)>, ",">*
"#;
        let file = parse_ok(src);
        assert_eq!(file.items.len(), 2);
        let Item::Rule(r) = &file.items[1] else {
            panic!("expected rule");
        };
        let RuleBody::Arms(arms) = &r.body else {
            panic!("expected arms");
        };
        assert_eq!(arms.len(), 2);
        match &arms[0].expr {
            SurfaceExpr::Label { name, expr, .. } => {
                assert_eq!(name.name, "items");
                match expr.as_ref() {
                    SurfaceExpr::Ident { name, args, .. } => {
                        assert_eq!(name.name, "sep_by");
                        assert_eq!(args.len(), 2);
                    }
                    other => panic!("unexpected expr: {other:?}"),
                }
            }
            other => panic!("unexpected arm 0: {other:?}"),
        }
        match &arms[1].expr {
            SurfaceExpr::Label { name, expr, .. } => {
                assert_eq!(name.name, "nested");
                match expr.as_ref() {
                    SurfaceExpr::Repeat { inner, kind, .. } => {
                        assert_eq!(*kind, RepeatKind::ZeroOrMore);
                        match inner.as_ref() {
                            SurfaceExpr::Ident { name, args, .. } => {
                                assert_eq!(name.name, "sep_by");
                                assert_eq!(args.len(), 2);
                                assert!(
                                    matches!(&args[0], SurfaceExpr::Ident { name, args, .. } if name.name == "pair" && args.len() == 2)
                                );
                            }
                            other => panic!("unexpected inner: {other:?}"),
                        }
                    }
                    other => panic!("unexpected repeat: {other:?}"),
                }
            }
            other => panic!("unexpected arm 1: {other:?}"),
        }
    }

    #[test]
    fn parse_without_indentation_asi() {
        let src = r#"
decl =
"let"
name:IDENT
("=" value:expr)?
";"
use std.IDENT
skip WS
start next_rule =
left
right
prefix
postfix
nonassoc
start:IDENT
use:IDENT
left = "left"
right = "right"
prefix = "prefix"
postfix = "postfix"
nonassoc = "nonassoc"
start = "start"
inline = "inline"
use = "use"
skip = "skip"
trivia = "trivia"
fragment = "fragment"
"#;
        let file = parse_ok(src);
        assert_eq!(file.items.len(), 15);

        let Item::Rule(decl) = &file.items[0] else {
            panic!("expected rule decl");
        };
        assert_eq!(decl.name.name, "decl");
        let RuleBody::Arms(decl_arms) = &decl.body else {
            panic!("expected arms");
        };
        let SurfaceExpr::Seq { items, .. } = &decl_arms[0].expr else {
            panic!("expected seq");
        };
        assert_eq!(items.len(), 4);

        let Item::Rule(next_rule) = &file.items[3] else {
            panic!("expected next_rule");
        };
        assert!(next_rule.is_start);
        assert_eq!(next_rule.name.name, "next_rule");
        let RuleBody::Arms(nr_arms) = &next_rule.body else {
            panic!("expected arms");
        };
        let SurfaceExpr::Seq { items, .. } = &nr_arms[0].expr else {
            panic!("expected seq");
        };
        assert_eq!(items.len(), 7);
    }

    #[test]
    fn parse_empty_arms_and_paren_alts() {
        let src = r#"
opt = "a" -> Some | -> None
empty = ;
paren = ("a" | "b" "c") ()
"#;
        let file = parse_ok(src);
        assert_eq!(file.items.len(), 3);
        let Item::Rule(opt) = &file.items[0] else {
            panic!("expected opt");
        };
        let RuleBody::Arms(arms) = &opt.body else {
            panic!("expected arms");
        };
        assert_eq!(arms.len(), 2);
        assert!(matches!(arms[1].expr, SurfaceExpr::Empty(_)));
        assert_eq!(arms[1].variant.as_ref().unwrap().name, "None");
    }

    #[test]
    fn parse_invalid_syntax_diagnostics() {
        let cases = [
            "use std",
            "use std.{}",
            "skip lowercase",
            "fragment lower = /a/",
            "fragment DIGIT = \"0\"",
            "start NUMBER = /[0-9]/",
            "start start a = \"x\"",
            "PascalCase = \"x\"",
            "foo<> = \"x\"",
            "foo = > left \"x\"",
            "foo = \"a\" > middle \"b\"",
            "foo = \"a\" > left > right \"b\"",
            "foo = \"a\" |",
            "foo = (\"a\" -> Variant)",
            "foo = (\"a\"",
            "foo = sep_by<expr",
            "foo = sep_by<>",
            "foo = sep_by<expr,>",
            "foo = a:b:c",
            "foo = \"a\" ->",
            "foo = \"a\" -> Variant \"extra\"",
            "foo =",
        ];

        for bad in cases {
            let err = parse_grammar(FileId(0), bad)
                .expect_err(&format!("expected syntax error for: {bad}"));
            assert!(err.has_errors(), "expected error diagnostic for: {bad}");
        }
    }
}
