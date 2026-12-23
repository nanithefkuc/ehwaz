use std::collections::BTreeSet;
use std::fmt::Write;

use rustc_hash::FxHashSet;

use crate::arena::{FieldId, Idx, NodeKindId, OpRuleId, RuleId, TermId};
use crate::emit::symbols::{Language, string_literal};
use crate::hir::RuleVisibility;
use crate::plan::{CompiledGrammar, LlOp, LookaheadSym, PrattLedKind, PrattPlan, PredictivePlan};

use super::names::RustNames;

pub(super) fn emit_ll_parser(
    out: &mut String,
    compiled: &CompiledGrammar,
    plan: &PredictivePlan,
    names: &RustNames,
) {
    let eof_var = &names.eof_variant;
    let err_nk = &names.node_kind_variants[0];
    let none_fld = &names.field_none_variant;
    let has_trivia = !compiled.hir.trivia_terms.is_empty();
    let total_token_kinds = compiled.lex.terminals.len() + 1;
    let sentinels = (plan.max_k as usize).max(1);

    write!(
        out,
        "#[allow(dead_code)]\nconst LL_RULE_NAMES: &[&str] = &["
    )
    .ok();
    for (i, rule) in compiled.hir.rules.values().iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        out.push_str(&string_literal(Language::Rust, &rule.name));
    }
    writeln!(out, "];").ok();

    let start_idx = plan.start.index();

    if has_trivia {
        writeln!(
            out,
            "#[allow(dead_code)]
fn ll_build_non_trivia(tokens: &[Token], trivia_mask: &[bool]) -> (Vec<u32>, usize) {{
    let mut non_trivia = Vec::with_capacity(trivia_mask.len() + {sentinels});
    for (i, &is_t) in trivia_mask.iter().enumerate() {{
        if !is_t {{
            non_trivia.push(i as u32);
        }}
    }}
    let token_count = non_trivia.len();
    let eof_idx = (tokens.len() - {sentinels}) as u32;
    for _ in 0..{sentinels} {{
        non_trivia.push(eof_idx);
    }}
    (non_trivia, token_count)
}}

#[allow(dead_code)]
pub fn parse<'src>(source: &'src str) -> Result<Parsed<'src>, ParseError> {{
    let (tokens, trivia_mask) = Lexer::tokenize_with_sentinels::<{sentinels}>(source)?;
    let (non_trivia, token_count) = ll_build_non_trivia(&tokens, &trivia_mask);
    let init_cur = tokens[non_trivia[0] as usize].kind;
    let (tokens, trivia_mask) = {{
        let mut parser = LlParser::<'src, '_, false, false> {{
            source,
            non_trivia: &non_trivia,
            token_count,
            pos: 0,
            cur: init_cur,
            builder: TreeBuilder::new_with_sentinels(source, tokens, trivia_mask, {sentinels}),
            error: None,
            errors: Vec::new(),
            max_errors: 0,
            rule_stack: Vec::new(),
        }};
        if parser.parse_rule_{start_idx}() && parser.cur == TokenKind::{eof_var} {{
            let tree = parser.builder.finish_top();
            return Ok(Parsed {{ tree }});
        }}
        parser.builder.into_tokens()
    }};

    let mut parser = LlParser::<'src, '_, false, true> {{
        source,
        non_trivia: &non_trivia,
        token_count,
        pos: 0,
        cur: init_cur,
        builder: TreeBuilder::new_with_sentinels(source, tokens, trivia_mask, {sentinels}),
        error: None,
        errors: Vec::new(),
        max_errors: 0,
        rule_stack: Vec::new(),
    }};
    let ok = parser.parse_rule_{start_idx}();
    if !ok {{
        if let Some(mut err) = parser.error.take() {{
            err.rules.reverse();
            return Err(err);
        }}
    }}
    let found = parser.cur.display();
    Err(parser.error_expected(
        \"E_PARSE_UNEXPECTED\",
        format!(\"unexpected trailing token {{found}}\"),
        &[\"<EOF>\"],
    ))
}}

#[allow(dead_code)]
pub fn parse_recovering<'src>(
    source: &'src str,
    options: RecoveryOptions,
) -> ParseReport<'src> {{
    let (tokens, trivia_mask, errors) =
        Lexer::tokenize_recovering_with_sentinels::<{sentinels}>(source, options.max_errors);
    let (non_trivia, token_count) = ll_build_non_trivia(&tokens, &trivia_mask);
    let init_cur = tokens[non_trivia[0] as usize].kind;
    let mut parser = LlParser::<'src, '_, true, true> {{
        source,
        non_trivia: &non_trivia,
        token_count,
        pos: 0,
        cur: init_cur,
        builder: TreeBuilder::new_with_sentinels(source, tokens, trivia_mask, {sentinels}),
        error: None,
        errors,
        max_errors: options.max_errors,
        rule_stack: Vec::new(),
    }};
    let _ = parser.parse_rule_{start_idx}();
    if parser.cur != TokenKind::{eof_var} {{
        let found = parser.cur.display();
        let err = parser.error_expected(
            \"E_PARSE_UNEXPECTED\",
            format!(\"unexpected trailing token {{found}}\"),
            &[\"<EOF>\"],
        );
        parser.push_error(err);
        let err_mark = parser.builder.mark();
        while parser.cur != TokenKind::{eof_var} {{
            parser.bump_token();
        }}
        parser.builder.wrap(err_mark, NodeKind::{err_nk});
    }}
    let tree = parser.builder.finish_top();
    ParseReport {{
        tree,
        errors: parser.errors,
    }}
}}"
        )
        .ok();
    } else {
        writeln!(
            out,
            "#[allow(dead_code)]
pub fn parse<'src>(source: &'src str) -> Result<Parsed<'src>, ParseError> {{
    let (tokens, trivia_mask) = Lexer::tokenize_with_sentinels::<{sentinels}>(source)?;
    let token_count = tokens.len() - {sentinels};
    let init_cur = tokens[0].kind;
    let (tokens, trivia_mask) = {{
        let mut parser = LlParser::<'src, false, false> {{
            source,
            token_count,
            pos: 0,
            cur: init_cur,
            builder: TreeBuilder::new_with_sentinels(source, tokens, trivia_mask, {sentinels}),
            error: None,
            errors: Vec::new(),
            max_errors: 0,
            rule_stack: Vec::new(),
        }};
        if parser.parse_rule_{start_idx}() && parser.cur == TokenKind::{eof_var} {{
            let tree = parser.builder.finish_top();
            return Ok(Parsed {{ tree }});
        }}
        parser.builder.into_tokens()
    }};

    let mut parser = LlParser::<'src, false, true> {{
        source,
        token_count,
        pos: 0,
        cur: init_cur,
        builder: TreeBuilder::new_with_sentinels(source, tokens, trivia_mask, {sentinels}),
        error: None,
        errors: Vec::new(),
        max_errors: 0,
        rule_stack: Vec::new(),
    }};
    let ok = parser.parse_rule_{start_idx}();
    if !ok {{
        if let Some(mut err) = parser.error.take() {{
            err.rules.reverse();
            return Err(err);
        }}
    }}
    let found = parser.cur.display();
    Err(parser.error_expected(
        \"E_PARSE_UNEXPECTED\",
        format!(\"unexpected trailing token {{found}}\"),
        &[\"<EOF>\"],
    ))
}}

#[allow(dead_code)]
pub fn parse_recovering<'src>(
    source: &'src str,
    options: RecoveryOptions,
) -> ParseReport<'src> {{
    let (tokens, trivia_mask, errors) =
        Lexer::tokenize_recovering_with_sentinels::<{sentinels}>(source, options.max_errors);
    let token_count = tokens.len() - {sentinels};
    let init_cur = tokens[0].kind;
    let mut parser = LlParser::<'src, true, true> {{
        source,
        token_count,
        pos: 0,
        cur: init_cur,
        builder: TreeBuilder::new_with_sentinels(source, tokens, trivia_mask, {sentinels}),
        error: None,
        errors,
        max_errors: options.max_errors,
        rule_stack: Vec::new(),
    }};
    let _ = parser.parse_rule_{start_idx}();
    if parser.cur != TokenKind::{eof_var} {{
        let found = parser.cur.display();
        let err = parser.error_expected(
            \"E_PARSE_UNEXPECTED\",
            format!(\"unexpected trailing token {{found}}\"),
            &[\"<EOF>\"],
        );
        parser.push_error(err);
        let err_mark = parser.builder.mark();
        while parser.cur != TokenKind::{eof_var} {{
            parser.bump_token();
        }}
        parser.builder.wrap(err_mark, NodeKind::{err_nk});
    }}
    let tree = parser.builder.finish_top();
    ParseReport {{
        tree,
        errors: parser.errors,
    }}
}}"
        )
        .ok();
    }

    if has_trivia {
        writeln!(
            out,
            "#[allow(dead_code)]
struct LlParser<'src, 'nt, const RECOVERING: bool, const TRACK_ERRORS: bool> {{
    source: &'src str,
    non_trivia: &'nt [u32],
    token_count: usize,
    pos: usize,
    cur: TokenKind,
    builder: TreeBuilder<'src>,
    error: Option<ParseError>,
    errors: Vec<ParseError>,
    max_errors: usize,
    rule_stack: Vec<(u32, usize)>,
}}

#[allow(dead_code, unused_labels)]
impl<'src, 'nt, const RECOVERING: bool, const TRACK_ERRORS: bool>
    LlParser<'src, 'nt, RECOVERING, TRACK_ERRORS>
{{
    #[inline(always)]
    fn peek0(&self) -> TokenKind {{
        self.cur
    }}

    #[inline(always)]
    fn peek(&self, offset: usize) -> TokenKind {{
        if offset == 0 {{
            return self.cur;
        }}
        let idx = self.pos + offset;
        if let Some(&ti) = self.non_trivia.get(idx) {{
            self.builder.token(ti).kind
        }} else {{
            TokenKind::{eof_var}
        }}
    }}

    #[cold]
    #[inline(never)]
    fn peek_span(&self) -> Span {{
        if self.pos < self.token_count {{
            self.builder.token(self.non_trivia[self.pos]).span()
        }} else {{
            let eof = self.source.len() as u32;
            Span::new(eof, eof)
        }}
    }}

    #[inline(always)]
    fn bump_token(&mut self) {{
        let p = self.pos;
        if p < self.token_count {{
            let ti = self.non_trivia[p];
            self.builder.push_token(ti, FieldId::{none_fld});
            let next = p + 1;
            self.pos = next;
            self.cur = self.builder.token(self.non_trivia[next]).kind;
        }}
    }}

    #[inline(always)]
    fn bump_token_field(&mut self, field: FieldId) {{
        let p = self.pos;
        if p < self.token_count {{
            let ti = self.non_trivia[p];
            self.builder.push_token(ti, field);
            let next = p + 1;
            self.pos = next;
            self.cur = self.builder.token(self.non_trivia[next]).kind;
        }}
    }}

    #[inline(always)]
    fn bump_known(&mut self, field: FieldId) {{
        let p = self.pos;
        let ti = self.non_trivia[p];
        self.builder.push_token(ti, field);
        let next = p + 1;
        self.pos = next;
        self.cur = self.builder.token(self.non_trivia[next]).kind;
    }}

    #[inline(always)]
    fn is_adjacent(&self) -> bool {{
        self.pos > 0
            && self.pos < self.token_count
            && self.builder.token(self.non_trivia[self.pos - 1]).end
                == self.builder.token(self.non_trivia[self.pos]).start
    }}"
        )
        .ok();
    } else {
        writeln!(
            out,
            "#[allow(dead_code)]
struct LlParser<'src, const RECOVERING: bool, const TRACK_ERRORS: bool> {{
    source: &'src str,
    token_count: usize,
    pos: usize,
    cur: TokenKind,
    builder: TreeBuilder<'src>,
    error: Option<ParseError>,
    errors: Vec<ParseError>,
    max_errors: usize,
    rule_stack: Vec<(u32, usize)>,
}}

#[allow(dead_code, unused_labels)]
impl<'src, const RECOVERING: bool, const TRACK_ERRORS: bool>
    LlParser<'src, RECOVERING, TRACK_ERRORS>
{{
    #[inline(always)]
    fn peek0(&self) -> TokenKind {{
        self.cur
    }}

    #[inline(always)]
    fn peek(&self, offset: usize) -> TokenKind {{
        if offset == 0 {{
            return self.cur;
        }}
        let idx = self.pos + offset;
        if let Some(tok) = self.builder.tokens.get(idx) {{
            tok.kind
        }} else {{
            TokenKind::{eof_var}
        }}
    }}

    #[cold]
    #[inline(never)]
    fn peek_span(&self) -> Span {{
        if self.pos < self.token_count {{
            self.builder.tokens[self.pos].span()
        }} else {{
            let eof = self.source.len() as u32;
            Span::new(eof, eof)
        }}
    }}

    #[inline(always)]
    fn bump_token(&mut self) {{
        let p = self.pos;
        if p < self.token_count {{
            self.builder.push_token(p as u32, FieldId::{none_fld});
            let next = p + 1;
            self.pos = next;
            self.cur = self.builder.tokens[next].kind;
        }}
    }}

    #[inline(always)]
    fn bump_token_field(&mut self, field: FieldId) {{
        let p = self.pos;
        if p < self.token_count {{
            self.builder.push_token(p as u32, field);
            let next = p + 1;
            self.pos = next;
            self.cur = self.builder.tokens[next].kind;
        }}
    }}

    #[inline(always)]
    fn bump_known(&mut self, field: FieldId) {{
        let p = self.pos;
        self.builder.push_token(p as u32, field);
        let next = p + 1;
        self.pos = next;
        self.cur = self.builder.tokens[next].kind;
    }}

    #[inline(always)]
    fn is_adjacent(&self) -> bool {{
        self.pos > 0
            && self.pos < self.token_count
            && self.builder.tokens[self.pos - 1].end == self.builder.tokens[self.pos].start
    }}"
        )
        .ok();
    }

    writeln!(
        out,
        "    #[inline]
    fn matches_seq(&self, seq: &[TokenKind]) -> bool {{
        for (i, &expected) in seq.iter().enumerate() {{
            if self.peek(i) != expected {{
                return false;
            }}
        }}
        true
    }}

    #[inline]
    fn matches_any(&self, alts: &[&[TokenKind]]) -> bool {{
        for &seq in alts {{
            if self.matches_seq(seq) {{
                return true;
            }}
        }}
        false
    }}

    #[cold]
    #[inline(never)]
    fn error_expected(
        &self,
        code: &'static str,
        message: String,
        expected: &[&str],
    ) -> ParseError {{
        let span = self.peek_span();
        let found_kind = self.cur;
        let rules = if RECOVERING {{
            self.rule_stack
                .iter()
                .filter_map(|&(rid, _)| LL_RULE_NAMES.get(rid as usize).map(|s| (*s).to_string()))
                .collect()
        }} else {{
            Vec::new()
        }};
        ParseError {{
            code,
            message,
            start: span.start,
            end: span.end,
            found: Some(found_kind.display().to_string()),
            expected: expected.iter().map(|s| (*s).to_string()).collect(),
            rules,
        }}
    }}

    #[cold]
    #[inline(never)]
    fn tag_rule_err(&mut self, rid: usize) {{
        if let Some(ref mut err) = self.error {{
            if let Some(&name) = LL_RULE_NAMES.get(rid) {{
                err.rules.push(name.to_string());
            }}
        }}
    }}

    #[cold]
    #[inline(never)]
    fn push_error(&mut self, err: ParseError) {{
        if self.errors.len() < self.max_errors {{
            self.errors.push(err);
        }}
    }}

    #[inline(always)]
    fn expect(&mut self, kind: TokenKind, expected_name: &str) -> bool {{
        if self.cur == kind {{
            self.bump_known(FieldId::{none_fld});
            return true;
        }}
        if !TRACK_ERRORS {{
            return false;
        }}
        self.expect_fail(kind, expected_name, FieldId::{none_fld})
    }}

    #[inline(always)]
    fn expect_field(&mut self, kind: TokenKind, expected_name: &str, field: FieldId) -> bool {{
        if self.cur == kind {{
            self.bump_known(field);
            return true;
        }}
        if !TRACK_ERRORS {{
            return false;
        }}
        self.expect_fail(kind, expected_name, field)
    }}

    #[inline(always)]
    fn check_adjacent(&mut self) -> bool {{
        if self.is_adjacent() {{
            return true;
        }}
        if !TRACK_ERRORS {{
            return false;
        }}
        self.adjacent_fail()
    }}

    #[cold]
    #[inline(never)]
    fn adjacent_fail(&mut self) -> bool {{
        let err = self.error_expected(
            \"E_PARSE_UNEXPECTED\",
            \"expected adjacent token without whitespace\".to_string(),
            &[],
        );
        if !RECOVERING {{
            self.error = Some(err);
            return false;
        }}
        self.push_error(err);
        true
    }}

    #[cold]
    #[inline(never)]
    fn expect_fail(&mut self, kind: TokenKind, expected_name: &str, field: FieldId) -> bool {{
        let found = self.cur.display();
        let err = self.error_expected(
            \"E_PARSE_UNEXPECTED\",
            format!(\"expected {{expected_name}}, found {{found}}\"),
            &[expected_name],
        );
        if !RECOVERING {{
            self.error = Some(err);
            return false;
        }}
        self.push_error(err);
        if self.peek(1) == kind && self.cur != TokenKind::{eof_var} {{
            let mark = self.builder.mark();
            self.bump_token();
            self.builder.wrap(mark, NodeKind::{err_nk});
            self.bump_token_field(field);
        }}
        true
    }}

    #[cold]
    #[inline(never)]
    fn handle_choice_error(&mut self, expected: &[&str]) -> bool {{
        if !TRACK_ERRORS {{
            return false;
        }}
        let found = self.cur.display();
        let err = self.error_expected(
            \"E_PARSE_UNEXPECTED\",
            format!(\"unexpected {{found}}\"),
            expected,
        );
        if !RECOVERING {{
            self.error = Some(err);
            return false;
        }}
        self.push_error(err);
        let mark = self.builder.mark();
        if self.cur != TokenKind::{eof_var} {{
            self.bump_token();
        }}
        self.builder.wrap(mark, NodeKind::{err_nk});
        true
    }}

    #[cold]
    #[inline(never)]
    fn handle_nonassoc_error(&mut self) -> bool {{
        if !TRACK_ERRORS {{
            return false;
        }}
        let found = self.cur.display();
        let err = self.error_expected(
            \"E_PARSE_NONASSOC\",
            format!(\"non-associative operator {{found}} cannot be chained\"),
            &[],
        );
        if !RECOVERING {{
            self.error = Some(err);
            return false;
        }}
        self.push_error(err);
        true
    }}"
    )
    .ok();

    let mut ctx = EmitLlCtx {
        compiled,
        plan,
        names,
        total_token_kinds,
        var_counter: 0,
    };

    for (rid, rule_opt) in plan.rules.iter() {
        let Some(rule_plan) = rule_opt else {
            continue;
        };
        emit_rule_fn(out, rid, &rule_plan.body, &mut ctx);
    }

    for (op_id, pratt_plan) in plan.pratt.iter() {
        emit_pratt_fn(out, op_id, pratt_plan, &mut ctx);
    }

    writeln!(out, "}}").ok();
}

struct EmitLlCtx<'a> {
    compiled: &'a CompiledGrammar,
    plan: &'a PredictivePlan,
    names: &'a RustNames,
    total_token_kinds: usize,
    var_counter: usize,
}

impl<'a> EmitLlCtx<'a> {
    fn next_id(&mut self) -> usize {
        let id = self.var_counter;
        self.var_counter += 1;
        id
    }

    fn sym_variant(&self, sym: LookaheadSym) -> &str {
        match sym {
            LookaheadSym::Term(tid) => self
                .names
                .token_variant(tid)
                .expect("valid TermId in lookahead"),
            LookaheadSym::Eof => &self.names.eof_variant,
        }
    }

    fn single_token_variants(&self, tuples: &[Vec<LookaheadSym>]) -> Option<Vec<&'a str>> {
        if tuples.is_empty() || tuples.iter().any(|t| t.len() != 1) {
            return None;
        }
        let mut seen = FxHashSet::default();
        let mut out = Vec::with_capacity(tuples.len());
        for t in tuples {
            let var = match t[0] {
                LookaheadSym::Term(tid) => self
                    .names
                    .token_variant(tid)
                    .expect("valid TermId in lookahead"),
                LookaheadSym::Eof => self.names.eof_variant.as_str(),
            };
            if seen.insert(var) {
                out.push(var);
            }
        }
        Some(out)
    }

    fn single_term_from_tuples(&self, tuples: &[Vec<LookaheadSym>]) -> Option<TermId> {
        if tuples.len() == 1
            && tuples[0].len() == 1
            && let LookaheadSym::Term(tid) = tuples[0][0]
        {
            return Some(tid);
        }
        None
    }

    fn format_pattern(&self, variants: &[&str]) -> String {
        let mut out = String::new();
        for (i, var) in variants.iter().enumerate() {
            if i > 0 {
                out.push_str(" | ");
            }
            write!(out, "TokenKind::{var}").ok();
        }
        out
    }

    fn collect_disjoint_arm_patterns(
        &self,
        groups: &[&[Vec<LookaheadSym>]],
    ) -> Option<(Vec<Vec<&'a str>>, usize)> {
        let mut seen = FxHashSet::default();
        let mut per_arm = Vec::with_capacity(groups.len());
        for group in groups {
            let vars = self.single_token_variants(group)?;
            for &v in &vars {
                if !seen.insert(v) {
                    return None;
                }
            }
            per_arm.push(vars);
        }
        Some((per_arm, seen.len()))
    }

    fn format_lookahead_alts(&self, alts: &[Vec<LookaheadSym>]) -> String {
        let mut out = String::from("&[");
        for (i, tuple) in alts.iter().enumerate() {
            if i > 0 {
                out.push_str(", ");
            }
            out.push_str("&[");
            for (j, &sym) in tuple.iter().enumerate() {
                if j > 0 {
                    out.push_str(", ");
                }
                let tok_var = self.sym_variant(sym);
                write!(out, "TokenKind::{tok_var}").ok();
            }
            out.push(']');
        }
        out.push(']');
        out
    }

    fn format_expected_syms(&self, syms: &[LookaheadSym]) -> String {
        let mut out = String::from("&[");
        for (i, &sym) in syms.iter().enumerate() {
            if i > 0 {
                out.push_str(", ");
            }
            let disp = self.sym_display(sym);
            out.push_str(&string_literal(Language::Rust, disp));
        }
        out.push(']');
        out
    }

    fn sym_display(&self, sym: LookaheadSym) -> &str {
        match sym {
            LookaheadSym::Term(tid) => {
                let info = &self.compiled.lex.terminals[tid.index()];
                if info.display.is_empty() {
                    &info.name
                } else {
                    &info.display
                }
            }
            LookaheadSym::Eof => "<EOF>",
        }
    }
}

fn is_single_wrapped_node(ops: &[LlOp]) -> bool {
    if ops.len() < 2 {
        return false;
    }
    if !matches!(ops.first(), Some(LlOp::StartNode(_)))
        || !matches!(ops.last(), Some(LlOp::FinishNode))
    {
        return false;
    }
    let mut depth = 0i32;
    for (i, op) in ops.iter().enumerate() {
        match op {
            LlOp::StartNode(_) => depth += 1,
            LlOp::FinishNode => {
                depth -= 1;
                if depth == 0 && i + 1 < ops.len() {
                    return false;
                }
            }
            _ => {}
        }
    }
    depth == 0
}

fn emit_rule_fn(out: &mut String, rid: RuleId, body: &[LlOp], ctx: &mut EmitLlCtx<'_>) {
    let idx = rid.index();
    let rule_u32 = rid.as_u32();
    let err_nk = &ctx.names.node_kind_variants[0];
    let is_inline_rule = ctx.compiled.hir.rules[rid].visibility == RuleVisibility::Inline;
    let is_pratt_wrapper = matches!(body, [LlOp::Pratt(_)]);
    let inline_attr = if is_inline_rule || is_pratt_wrapper {
        "    #[inline(always)]\n"
    } else {
        "    #[inline]\n"
    };

    if let [LlOp::Pratt(op_id)] = body {
        let op_idx = op_id.index();
        writeln!(
            out,
            "{inline_attr}    fn parse_rule_{idx}(&mut self) -> bool {{
        if RECOVERING {{
            if self.rule_stack.contains(&({rule_u32}, self.pos)) {{
                let err_mark = self.builder.mark();
                self.builder.wrap(err_mark, NodeKind::{err_nk});
                return true;
            }}
            self.rule_stack.push(({rule_u32}, self.pos));
        }}
        let ok = self.parse_pratt_{op_idx}(0);
        if RECOVERING {{
            self.rule_stack.pop();
        }} else if TRACK_ERRORS && !ok {{
            self.tag_rule_err({idx});
        }}
        ok
    }}"
        )
        .ok();
        return;
    }

    let lbl = format!("'rule_{idx}");
    writeln!(
        out,
        "{inline_attr}    fn parse_rule_{idx}(&mut self) -> bool {{
        if RECOVERING {{
            if self.rule_stack.contains(&({rule_u32}, self.pos)) {{
                let err_mark = self.builder.mark();
                self.builder.wrap(err_mark, NodeKind::{err_nk});
                return true;
            }}
            self.rule_stack.push(({rule_u32}, self.pos));
        }}
        let ok = {lbl}: {{"
    )
    .ok();

    emit_ops_block(out, body, &lbl, None, None, ctx, 3);

    writeln!(
        out,
        "            true
        }};
        if RECOVERING {{
            self.rule_stack.pop();
        }} else if TRACK_ERRORS && !ok {{
            self.tag_rule_err({idx});
        }}
        ok
    }}"
    )
    .ok();
}

fn emit_ops_block(
    out: &mut String,
    ops: &[LlOp],
    fail_lbl: &str,
    known_tok: Option<TermId>,
    outer_wrap_field: Option<FieldId>,
    ctx: &mut EmitLlCtx<'_>,
    depth: usize,
) {
    let mut open_nodes: Vec<(String, NodeKindId, Option<FieldId>)> = Vec::new();
    let mut known = known_tok;
    emit_ops_inner(
        out,
        ops,
        fail_lbl,
        &mut known,
        outer_wrap_field,
        ctx,
        &mut open_nodes,
        depth,
    );
}

#[allow(clippy::too_many_arguments)]
fn emit_ops_inner(
    out: &mut String,
    ops: &[LlOp],
    fail_lbl: &str,
    known_tok: &mut Option<TermId>,
    outer_wrap_field: Option<FieldId>,
    ctx: &mut EmitLlCtx<'_>,
    open_nodes: &mut Vec<(String, NodeKindId, Option<FieldId>)>,
    depth: usize,
) {
    let pad = "    ".repeat(depth);
    let none_fld = &ctx.names.field_none_variant;

    for (op_i, op) in ops.iter().enumerate() {
        match op {
            LlOp::StartNode(nk) => {
                let id = ctx.next_id();
                let var = format!("node_mark_{id}");
                writeln!(out, "{pad}let {var} = self.builder.mark();").ok();
                let wrap_fld = if op_i == 0 && open_nodes.is_empty() {
                    outer_wrap_field
                } else {
                    None
                };
                open_nodes.push((var, *nk, wrap_fld));
            }
            LlOp::FinishNode => {
                let (var, nk, wrap_fld) = open_nodes
                    .pop()
                    .expect("balanced StartNode / FinishNode in LlOp sequence");
                let nk_var = ctx.names.node_kind_variant(nk).expect("valid NodeKindId");
                match wrap_fld {
                    Some(fld) if !fld.is_none() => {
                        let fld_var = ctx.names.field_variant(fld);
                        writeln!(
                            out,
                            "{pad}self.builder.wrap_with_field({var}, NodeKind::{nk_var}, FieldId::{fld_var});"
                        )
                        .ok();
                    }
                    _ => {
                        writeln!(out, "{pad}self.builder.wrap({var}, NodeKind::{nk_var});").ok();
                    }
                }
            }
            LlOp::TagField { field, body } => {
                if field.is_none() {
                    emit_ops_inner(out, body, fail_lbl, known_tok, None, ctx, open_nodes, depth);
                } else if let [LlOp::Expect(tid)] = body.as_slice() {
                    let fld_var = ctx.names.field_variant(*field);
                    if *known_tok == Some(*tid) {
                        writeln!(out, "{pad}self.bump_known(FieldId::{fld_var});").ok();
                    } else {
                        let tok_var = ctx.names.token_variant(*tid).expect("valid TermId");
                        let info = &ctx.compiled.lex.terminals[tid.index()];
                        let disp = if info.display.is_empty() {
                            &info.name
                        } else {
                            &info.display
                        };
                        let lit = string_literal(Language::Rust, disp);
                        writeln!(
                            out,
                            "{pad}if !self.expect_field(TokenKind::{tok_var}, {lit}, FieldId::{fld_var}) {{ break {fail_lbl} false; }}"
                        )
                        .ok();
                    }
                    *known_tok = None;
                } else if is_single_wrapped_node(body) {
                    emit_ops_inner(
                        out,
                        body,
                        fail_lbl,
                        known_tok,
                        Some(*field),
                        ctx,
                        open_nodes,
                        depth,
                    );
                } else if let [
                    LlOp::Repeat {
                        decision,
                        min,
                        max,
                        when,
                        body: rep_body,
                    },
                ] = body.as_slice()
                {
                    // Push TagField inside Repeat so each iteration tags its edges while hot in L1.
                    let wrapped = [LlOp::Repeat {
                        decision: *decision,
                        min: *min,
                        max: *max,
                        when: when.clone(),
                        body: vec![LlOp::TagField {
                            field: *field,
                            body: rep_body.clone(),
                        }],
                    }];
                    emit_ops_inner(
                        out, &wrapped, fail_lbl, known_tok, None, ctx, open_nodes, depth,
                    );
                } else if let [
                    LlOp::Optional {
                        decision,
                        when,
                        body: opt_body,
                    },
                ] = body.as_slice()
                {
                    let wrapped = [LlOp::Optional {
                        decision: *decision,
                        when: when.clone(),
                        body: vec![LlOp::TagField {
                            field: *field,
                            body: opt_body.clone(),
                        }],
                    }];
                    emit_ops_inner(
                        out, &wrapped, fail_lbl, known_tok, None, ctx, open_nodes, depth,
                    );
                } else {
                    let id = ctx.next_id();
                    let fld_var = ctx.names.field_variant(*field);
                    writeln!(out, "{pad}let fld_start_{id} = self.builder.mark();").ok();
                    emit_ops_inner(out, body, fail_lbl, known_tok, None, ctx, open_nodes, depth);
                    writeln!(out, "{pad}let fld_end_{id} = self.builder.mark();").ok();
                    writeln!(
                        out,
                        "{pad}self.builder.tag_range(fld_start_{id}, fld_end_{id}, FieldId::{fld_var});"
                    )
                    .ok();
                }
            }
            LlOp::Expect(tid) => {
                if *known_tok == Some(*tid) {
                    writeln!(out, "{pad}self.bump_known(FieldId::{none_fld});").ok();
                } else {
                    let tok_var = ctx.names.token_variant(*tid).expect("valid TermId");
                    let info = &ctx.compiled.lex.terminals[tid.index()];
                    let disp = if info.display.is_empty() {
                        &info.name
                    } else {
                        &info.display
                    };
                    let lit = string_literal(Language::Rust, disp);
                    writeln!(
                        out,
                        "{pad}if !self.expect(TokenKind::{tok_var}, {lit}) {{ break {fail_lbl} false; }}"
                    )
                    .ok();
                }
                *known_tok = None;
            }
            LlOp::Call(rid) => {
                let target_idx = rid.index();
                writeln!(
                    out,
                    "{pad}if !self.parse_rule_{target_idx}() {{ break {fail_lbl} false; }}"
                )
                .ok();
                *known_tok = None;
            }
            LlOp::Choice { decision, arms } => {
                let dec = &ctx.plan.decisions[*decision];
                let expected = ctx.format_expected_syms(&dec.expected_first);
                if arms.is_empty() {
                    writeln!(
                        out,
                        "{pad}if !self.handle_choice_error({expected}) {{ break {fail_lbl} false; }}"
                    )
                    .ok();
                } else {
                    let la_slices: Vec<&[Vec<LookaheadSym>]> =
                        arms.iter().map(|a| a.lookahead.as_slice()).collect();
                    if let Some((arm_pats, covered)) = ctx.collect_disjoint_arm_patterns(&la_slices)
                    {
                        writeln!(out, "{pad}match self.cur {{").ok();
                        for (arm, vars) in arms.iter().zip(arm_pats) {
                            let pat = ctx.format_pattern(&vars);
                            let arm_known = ctx.single_term_from_tuples(&arm.lookahead);
                            writeln!(out, "{pad}    {pat} => {{").ok();
                            emit_ops_block(
                                out,
                                &arm.ops,
                                fail_lbl,
                                arm_known,
                                None,
                                ctx,
                                depth + 2,
                            );
                            writeln!(out, "{pad}    }}").ok();
                        }
                        if covered < ctx.total_token_kinds {
                            writeln!(
                                out,
                                "{pad}    _ => if !self.handle_choice_error({expected}) {{ break {fail_lbl} false; }},"
                            )
                            .ok();
                        }
                        writeln!(out, "{pad}}}").ok();
                    } else {
                        for (ai, arm) in arms.iter().enumerate() {
                            let alts = ctx.format_lookahead_alts(&arm.lookahead);
                            if ai == 0 {
                                writeln!(out, "{pad}if self.matches_any({alts}) {{").ok();
                            } else {
                                writeln!(out, "{pad}}} else if self.matches_any({alts}) {{").ok();
                            }
                            emit_ops_block(out, &arm.ops, fail_lbl, None, None, ctx, depth + 1);
                        }
                        writeln!(out, "{pad}}} else {{").ok();
                        writeln!(
                            out,
                            "{pad}    if !self.handle_choice_error({expected}) {{ break {fail_lbl} false; }}"
                        )
                        .ok();
                        writeln!(out, "{pad}}}").ok();
                    }
                }
                *known_tok = None;
            }
            LlOp::Optional {
                decision: _,
                when,
                body,
            } => {
                let opt_known = ctx.single_term_from_tuples(when);
                if let Some(vars) = ctx.single_token_variants(when) {
                    if vars.len() == 1 {
                        writeln!(out, "{pad}if self.cur == TokenKind::{} {{", vars[0]).ok();
                    } else {
                        let pat = ctx.format_pattern(&vars);
                        writeln!(out, "{pad}if matches!(self.cur, {pat}) {{").ok();
                    }
                } else {
                    let alts = ctx.format_lookahead_alts(when);
                    writeln!(out, "{pad}if self.matches_any({alts}) {{").ok();
                }
                emit_ops_block(out, body, fail_lbl, opt_known, None, ctx, depth + 1);
                writeln!(out, "{pad}}}").ok();
                *known_tok = None;
            }
            LlOp::Repeat {
                decision: _,
                min,
                max,
                when,
                body,
            } => {
                if *min == 1 {
                    emit_ops_block(out, body, fail_lbl, *known_tok, None, ctx, depth);
                } else if *min > 1 {
                    writeln!(out, "{pad}for _ in 0..{min}u32 {{").ok();
                    emit_ops_block(out, body, fail_lbl, None, None, ctx, depth + 1);
                    writeln!(out, "{pad}}}").ok();
                }

                let rep_known = ctx.single_term_from_tuples(when);
                let cond = if let Some(vars) = ctx.single_token_variants(when) {
                    if vars.len() == 1 {
                        format!("self.cur == TokenKind::{}", vars[0])
                    } else {
                        let pat = ctx.format_pattern(&vars);
                        format!("matches!(self.cur, {pat})")
                    }
                } else {
                    let alts = ctx.format_lookahead_alts(when);
                    format!("self.matches_any({alts})")
                };

                match max {
                    None => {
                        let id = ctx.next_id();
                        writeln!(out, "{pad}while {cond} {{").ok();
                        writeln!(
                            out,
                            "{pad}    let rep_before_{id} = if RECOVERING {{ self.pos }} else {{ 0 }};"
                        )
                        .ok();
                        emit_ops_block(out, body, fail_lbl, rep_known, None, ctx, depth + 1);
                        writeln!(
                            out,
                            "{pad}    if RECOVERING && self.pos == rep_before_{id} {{ break; }}"
                        )
                        .ok();
                        writeln!(out, "{pad}}}").ok();
                    }
                    Some(m) if *m > *min => {
                        let id = ctx.next_id();
                        writeln!(out, "{pad}let mut rep_count_{id} = {min}u32;").ok();
                        writeln!(out, "{pad}while rep_count_{id} < {m}u32 && {cond} {{").ok();
                        writeln!(
                            out,
                            "{pad}    let rep_before_{id} = if RECOVERING {{ self.pos }} else {{ 0 }};"
                        )
                        .ok();
                        emit_ops_block(out, body, fail_lbl, rep_known, None, ctx, depth + 1);
                        writeln!(
                            out,
                            "{pad}    if RECOVERING && self.pos == rep_before_{id} {{ break; }}"
                        )
                        .ok();
                        writeln!(out, "{pad}    rep_count_{id} += 1;").ok();
                        writeln!(out, "{pad}}}").ok();
                    }
                    Some(_) => {}
                }
                *known_tok = None;
            }
            LlOp::Pratt(op_id) => {
                let op_idx = op_id.index();
                writeln!(
                    out,
                    "{pad}if !self.parse_pratt_{op_idx}(0) {{ break {fail_lbl} false; }}"
                )
                .ok();
                *known_tok = None;
            }
            LlOp::Adjacent => {
                writeln!(
                    out,
                    "{pad}if !self.check_adjacent() {{ break {fail_lbl} false; }}"
                )
                .ok();
            }
            LlOp::AndTerms(terms) => {
                let vars: Vec<&str> = terms
                    .iter()
                    .map(|&tid| {
                        ctx.names
                            .token_variant(tid)
                            .expect("valid TermId in AndTerms")
                    })
                    .collect();
                let pat = ctx.format_pattern(&vars);
                let syms: Vec<LookaheadSym> =
                    terms.iter().map(|&t| LookaheadSym::Term(t)).collect();
                let expected = ctx.format_expected_syms(&syms);
                writeln!(
                    out,
                    "{pad}if !matches!(self.cur, {pat}) {{ if !self.handle_choice_error({expected}) {{ break {fail_lbl} false; }} }}"
                )
                .ok();
            }
            LlOp::NotTerms(terms) => {
                let vars: Vec<&str> = terms
                    .iter()
                    .map(|&tid| {
                        ctx.names
                            .token_variant(tid)
                            .expect("valid TermId in NotTerms")
                    })
                    .collect();
                let pat = ctx.format_pattern(&vars);
                writeln!(
                    out,
                    "{pad}if matches!(self.cur, {pat}) {{ if !self.handle_choice_error(&[]) {{ break {fail_lbl} false; }} }}"
                )
                .ok();
            }
        }
    }
}

fn emit_pratt_nud_prefix(
    out: &mut String,
    p: &crate::plan::PrattPrefix,
    idx: usize,
    fail_lbl: &str,
    known_tok: Option<TermId>,
    ctx: &mut EmitLlCtx<'_>,
    depth: usize,
) {
    let pad = "    ".repeat(depth);
    let id = ctx.next_id();
    writeln!(
        out,
        "{pad}let head_pos_{id} = if RECOVERING {{ self.pos }} else {{ 0 }};"
    )
    .ok();
    writeln!(out, "{pad}let p_mark_{id} = self.builder.mark();").ok();
    emit_ops_block(out, &p.head_ops, fail_lbl, known_tok, None, ctx, depth);
    writeln!(out, "{pad}if !RECOVERING || self.pos > head_pos_{id} {{").ok();
    if !p.operand_field.is_none() {
        let fld_var = ctx.names.field_variant(p.operand_field);
        writeln!(out, "{pad}    let op_start_{id} = self.builder.mark();").ok();
        writeln!(
            out,
            "{pad}    if !self.parse_pratt_{idx}({}) {{ break {fail_lbl} false; }}",
            p.bp
        )
        .ok();
        writeln!(out, "{pad}    let op_end_{id} = self.builder.mark();").ok();
        writeln!(
            out,
            "{pad}    self.builder.tag_range(op_start_{id}, op_end_{id}, FieldId::{fld_var});"
        )
        .ok();
    } else {
        writeln!(
            out,
            "{pad}    if !self.parse_pratt_{idx}({}) {{ break {fail_lbl} false; }}",
            p.bp
        )
        .ok();
    }
    writeln!(out, "{pad}}}").ok();
    let nk_var = ctx
        .names
        .node_kind_variant(p.node_kind)
        .expect("valid NodeKindId");
    writeln!(
        out,
        "{pad}self.builder.wrap(p_mark_{id}, NodeKind::{nk_var});"
    )
    .ok();
}

fn emit_pratt_nud_atom(
    out: &mut String,
    a: &crate::plan::PrattAtom,
    fail_lbl: &str,
    known_tok: Option<TermId>,
    ctx: &mut EmitLlCtx<'_>,
    depth: usize,
) {
    let pad = "    ".repeat(depth);
    if let Some(nk) = a.variant_node {
        let id = ctx.next_id();
        let nk_var = ctx.names.node_kind_variant(nk).expect("valid NodeKindId");
        writeln!(out, "{pad}let a_mark_{id} = self.builder.mark();").ok();
        emit_ops_block(out, &a.ops, fail_lbl, known_tok, None, ctx, depth);
        writeln!(
            out,
            "{pad}self.builder.wrap(a_mark_{id}, NodeKind::{nk_var});"
        )
        .ok();
    } else {
        emit_ops_block(out, &a.ops, fail_lbl, known_tok, None, ctx, depth);
    }
}

#[allow(clippy::too_many_arguments)]
fn emit_pratt_led_body(
    out: &mut String,
    led: &crate::plan::PrattLed,
    idx: usize,
    fail_lbl: &str,
    known_tok: Option<TermId>,
    has_nonassoc: bool,
    ctx: &mut EmitLlCtx<'_>,
    depth: usize,
) {
    let pad = "    ".repeat(depth);
    writeln!(out, "{pad}if {} < min_bp {{ break; }}", led.lbp).ok();

    if has_nonassoc && led.nonassoc {
        writeln!(
            out,
            "{pad}if locked_nonassoc == Some({}) {{
{pad}    if !self.handle_nonassoc_error() {{ break {fail_lbl} false; }}
{pad}    break;
{pad}}}",
            led.tier_id
        )
        .ok();
    }

    if !led.lhs_field.is_none() {
        let id = ctx.next_id();
        let lhs_fld = ctx.names.field_variant(led.lhs_field);
        writeln!(out, "{pad}let lhs_end_{id} = self.builder.mark();").ok();
        writeln!(
            out,
            "{pad}self.builder.tag_range(lhs_mark, lhs_end_{id}, FieldId::{lhs_fld});"
        )
        .ok();
    }

    match led.kind {
        PrattLedKind::Postfix => {
            emit_ops_block(out, &led.op_ops, fail_lbl, known_tok, None, ctx, depth);
        }
        PrattLedKind::Binary => {
            let id = ctx.next_id();
            writeln!(
                out,
                "{pad}let op_pos_{id} = if RECOVERING {{ self.pos }} else {{ 0 }};"
            )
            .ok();
            emit_ops_block(out, &led.op_ops, fail_lbl, known_tok, None, ctx, depth);
            writeln!(out, "{pad}if !RECOVERING || self.pos > op_pos_{id} {{").ok();
            if !led.rhs_field.is_none() {
                let rhs_fld = ctx.names.field_variant(led.rhs_field);
                writeln!(out, "{pad}    let rhs_start_{id} = self.builder.mark();").ok();
                writeln!(
                    out,
                    "{pad}    if !self.parse_pratt_{idx}({}) {{ break {fail_lbl} false; }}",
                    led.rbp
                )
                .ok();
                writeln!(out, "{pad}    let rhs_end_{id} = self.builder.mark();").ok();
                writeln!(
                    out,
                    "{pad}    self.builder.tag_range(rhs_start_{id}, rhs_end_{id}, FieldId::{rhs_fld});"
                )
                .ok();
            } else {
                writeln!(
                    out,
                    "{pad}    if !self.parse_pratt_{idx}({}) {{ break {fail_lbl} false; }}",
                    led.rbp
                )
                .ok();
            }
            writeln!(out, "{pad}}}").ok();
        }
        PrattLedKind::Ternary => {
            let id = ctx.next_id();
            writeln!(
                out,
                "{pad}let first_pos_{id} = if RECOVERING {{ self.pos }} else {{ 0 }};"
            )
            .ok();
            emit_ops_block(out, &led.op_ops, fail_lbl, known_tok, None, ctx, depth);
            writeln!(out, "{pad}if !RECOVERING || self.pos > first_pos_{id} {{").ok();
            if !led.mid_field.is_none() {
                let mid_fld = ctx.names.field_variant(led.mid_field);
                writeln!(out, "{pad}    let mid_start_{id} = self.builder.mark();").ok();
                writeln!(
                    out,
                    "{pad}    if !self.parse_pratt_{idx}(0) {{ break {fail_lbl} false; }}"
                )
                .ok();
                writeln!(out, "{pad}    let mid_end_{id} = self.builder.mark();").ok();
                writeln!(
                    out,
                    "{pad}    self.builder.tag_range(mid_start_{id}, mid_end_{id}, FieldId::{mid_fld});"
                )
                .ok();
            } else {
                writeln!(
                    out,
                    "{pad}    if !self.parse_pratt_{idx}(0) {{ break {fail_lbl} false; }}"
                )
                .ok();
            }
            writeln!(out, "{pad}}}").ok();

            writeln!(
                out,
                "{pad}let second_pos_{id} = if RECOVERING {{ self.pos }} else {{ 0 }};"
            )
            .ok();
            emit_ops_block(out, &led.second_ops, fail_lbl, None, None, ctx, depth);
            writeln!(out, "{pad}if !RECOVERING || self.pos > second_pos_{id} {{").ok();
            if !led.rhs_field.is_none() {
                let rhs_fld = ctx.names.field_variant(led.rhs_field);
                writeln!(out, "{pad}    let rhs_start_{id} = self.builder.mark();").ok();
                writeln!(
                    out,
                    "{pad}    if !self.parse_pratt_{idx}({}) {{ break {fail_lbl} false; }}",
                    led.rbp
                )
                .ok();
                writeln!(out, "{pad}    let rhs_end_{id} = self.builder.mark();").ok();
                writeln!(
                    out,
                    "{pad}    self.builder.tag_range(rhs_start_{id}, rhs_end_{id}, FieldId::{rhs_fld});"
                )
                .ok();
            } else {
                writeln!(
                    out,
                    "{pad}    if !self.parse_pratt_{idx}({}) {{ break {fail_lbl} false; }}",
                    led.rbp
                )
                .ok();
            }
            writeln!(out, "{pad}}}").ok();
        }
    }

    let nk_var = ctx
        .names
        .node_kind_variant(led.node_kind)
        .expect("valid NodeKindId");
    writeln!(out, "{pad}self.builder.wrap(lhs_mark, NodeKind::{nk_var});").ok();
    if has_nonassoc {
        if led.nonassoc {
            writeln!(out, "{pad}locked_nonassoc = Some({});", led.tier_id).ok();
        } else {
            writeln!(out, "{pad}locked_nonassoc = None;").ok();
        }
    }
}

fn emit_pratt_fn(out: &mut String, op_id: OpRuleId, pratt: &PrattPlan, ctx: &mut EmitLlCtx<'_>) {
    let idx = op_id.index();
    let min_bp_param = if pratt.led.is_empty() {
        "_min_bp: u8"
    } else {
        "min_bp: u8"
    };
    let lbl = format!("'pratt_{idx}");

    writeln!(
        out,
        "    #[inline]
    fn parse_pratt_{idx}(&mut self, {min_bp_param}) -> bool {{
        {lbl}: {{
        let lhs_mark = self.builder.mark();"
    )
    .ok();

    let mut nud_first_set: BTreeSet<LookaheadSym> = BTreeSet::new();
    for p in &pratt.prefix {
        for tuple in &p.lookahead {
            if let Some(&sym) = tuple.first() {
                nud_first_set.insert(sym);
            }
        }
    }
    for a in &pratt.atoms {
        for tuple in &a.lookahead {
            if let Some(&sym) = tuple.first() {
                nud_first_set.insert(sym);
            }
        }
    }
    let nud_first: Vec<LookaheadSym> = nud_first_set.into_iter().collect();
    let nud_expected = ctx.format_expected_syms(&nud_first);

    let total_nud = pratt.prefix.len() + pratt.atoms.len();
    if total_nud == 0 {
        writeln!(
            out,
            "        if !self.handle_choice_error({nud_expected}) {{ break {lbl} false; }}"
        )
        .ok();
    } else {
        let mut nud_la: Vec<&[Vec<LookaheadSym>]> = Vec::with_capacity(total_nud);
        for p in &pratt.prefix {
            nud_la.push(p.lookahead.as_slice());
        }
        for a in &pratt.atoms {
            nud_la.push(a.lookahead.as_slice());
        }

        if let Some((arm_pats, covered)) = ctx.collect_disjoint_arm_patterns(&nud_la) {
            writeln!(out, "        match self.cur {{").ok();
            let mut pat_iter = arm_pats.into_iter();
            for p in &pratt.prefix {
                let vars = pat_iter.next().expect("prefix pattern");
                let pat = ctx.format_pattern(&vars);
                let arm_known = ctx.single_term_from_tuples(&p.lookahead);
                writeln!(out, "            {pat} => {{").ok();
                emit_pratt_nud_prefix(out, p, idx, &lbl, arm_known, ctx, 4);
                writeln!(out, "            }}").ok();
            }
            for a in &pratt.atoms {
                let vars = pat_iter.next().expect("atom pattern");
                let pat = ctx.format_pattern(&vars);
                let arm_known = ctx.single_term_from_tuples(&a.lookahead);
                writeln!(out, "            {pat} => {{").ok();
                emit_pratt_nud_atom(out, a, &lbl, arm_known, ctx, 4);
                writeln!(out, "            }}").ok();
            }
            if covered < ctx.total_token_kinds {
                writeln!(
                    out,
                    "            _ => if !self.handle_choice_error({nud_expected}) {{ break {lbl} false; }},"
                )
                .ok();
            }
            writeln!(out, "        }}").ok();
        } else {
            let mut arm_idx = 0usize;
            for p in &pratt.prefix {
                let alts = ctx.format_lookahead_alts(&p.lookahead);
                if arm_idx == 0 {
                    writeln!(out, "        if self.matches_any({alts}) {{").ok();
                } else {
                    writeln!(out, "        }} else if self.matches_any({alts}) {{").ok();
                }
                arm_idx += 1;
                emit_pratt_nud_prefix(out, p, idx, &lbl, None, ctx, 3);
            }
            for a in &pratt.atoms {
                let alts = ctx.format_lookahead_alts(&a.lookahead);
                if arm_idx == 0 {
                    writeln!(out, "        if self.matches_any({alts}) {{").ok();
                } else {
                    writeln!(out, "        }} else if self.matches_any({alts}) {{").ok();
                }
                arm_idx += 1;
                emit_pratt_nud_atom(out, a, &lbl, None, ctx, 3);
            }
            writeln!(out, "        }} else {{").ok();
            writeln!(
                out,
                "            if !self.handle_choice_error({nud_expected}) {{ break {lbl} false; }}"
            )
            .ok();
            writeln!(out, "        }}").ok();
        }
    }

    if pratt.led.is_empty() {
        writeln!(out, "        let _ = lhs_mark;").ok();
    } else {
        let has_nonassoc = pratt.led.iter().any(|l| l.nonassoc);
        if has_nonassoc {
            writeln!(out, "        let mut locked_nonassoc: Option<u16> = None;").ok();
        }
        let led_la: Vec<&[Vec<LookaheadSym>]> =
            pratt.led.iter().map(|l| l.lookahead.as_slice()).collect();

        writeln!(out, "        loop {{").ok();
        if let Some((arm_pats, covered)) = ctx.collect_disjoint_arm_patterns(&led_la) {
            writeln!(out, "            match self.cur {{").ok();
            for (led, vars) in pratt.led.iter().zip(arm_pats) {
                let pat = ctx.format_pattern(&vars);
                let arm_known = ctx.single_term_from_tuples(&led.lookahead);
                writeln!(out, "                {pat} => {{").ok();
                emit_pratt_led_body(out, led, idx, &lbl, arm_known, has_nonassoc, ctx, 5);
                writeln!(out, "                }}").ok();
            }
            if covered < ctx.total_token_kinds {
                writeln!(out, "                _ => break,").ok();
            }
            writeln!(out, "            }}").ok();
        } else {
            for led in &pratt.led {
                let alts = ctx.format_lookahead_alts(&led.lookahead);
                writeln!(out, "            if self.matches_any({alts}) {{").ok();
                emit_pratt_led_body(out, led, idx, &lbl, None, has_nonassoc, ctx, 4);
                writeln!(out, "                continue;").ok();
                writeln!(out, "            }}").ok();
            }
            writeln!(out, "            break;").ok();
        }
        writeln!(out, "        }}").ok();
    }

    writeln!(out, "        true\n        }}\n    }}").ok();
}
