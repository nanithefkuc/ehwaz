use std::collections::BTreeSet;
use std::fmt::Write;

use rustc_hash::FxHashSet;

use crate::arena::{Idx, OpRuleId, RuleId};
use crate::emit::symbols::{Language, string_literal};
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
pub fn parse<'src>(source: &'src str) -> Result<Parsed<'src>, ParseError> {{
    let (tokens, trivia_mask) = Lexer::tokenize(source)?;
    let mut non_trivia = Vec::with_capacity(tokens.len());
    for (i, &is_t) in trivia_mask.iter().enumerate() {{
        if !is_t {{
            non_trivia.push(i as u32);
        }}
    }}
    let mut parser = LlParser::<'src, false> {{
        source,
        non_trivia,
        pos: 0,
        builder: TreeBuilder::new(source, tokens, trivia_mask),
        errors: Vec::new(),
        max_errors: 0,
        rule_stack: Vec::new(),
    }};
    if let Err(mut err) = parser.parse_rule_{start_idx}() {{
        err.rules.reverse();
        return Err(*err);
    }}
    if parser.peek0() != TokenKind::{eof_var} {{
        let found = parser.peek0().display();
        return Err(*parser.error_expected(
            \"E_PARSE_UNEXPECTED\",
            format!(\"unexpected trailing token {{found}}\"),
            &[\"<EOF>\"],
        ));
    }}
    let tree = parser.builder.finish_top();
    Ok(Parsed {{ tree }})
}}

#[allow(dead_code)]
pub fn parse_recovering<'src>(
    source: &'src str,
    options: RecoveryOptions,
) -> ParseReport<'src> {{
    let (tokens, trivia_mask, errors) = Lexer::tokenize_recovering(source, options.max_errors);
    let mut non_trivia = Vec::with_capacity(tokens.len());
    for (i, &is_t) in trivia_mask.iter().enumerate() {{
        if !is_t {{
            non_trivia.push(i as u32);
        }}
    }}
    let mut parser = LlParser::<'src, true> {{
        source,
        non_trivia,
        pos: 0,
        builder: TreeBuilder::new(source, tokens, trivia_mask),
        errors,
        max_errors: options.max_errors,
        rule_stack: Vec::new(),
    }};
    let _ = parser.parse_rule_{start_idx}();
    if parser.peek0() != TokenKind::{eof_var} {{
        let found = parser.peek0().display();
        let err = *parser.error_expected(
            \"E_PARSE_UNEXPECTED\",
            format!(\"unexpected trailing token {{found}}\"),
            &[\"<EOF>\"],
        );
        parser.push_error(err);
        let err_mark = parser.builder.mark();
        while parser.peek0() != TokenKind::{eof_var} {{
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
    let (tokens, trivia_mask) = Lexer::tokenize(source)?;
    let mut parser = LlParser::<'src, false> {{
        source,
        pos: 0,
        builder: TreeBuilder::new(source, tokens, trivia_mask),
        errors: Vec::new(),
        max_errors: 0,
        rule_stack: Vec::new(),
    }};
    if let Err(mut err) = parser.parse_rule_{start_idx}() {{
        err.rules.reverse();
        return Err(*err);
    }}
    if parser.peek0() != TokenKind::{eof_var} {{
        let found = parser.peek0().display();
        return Err(*parser.error_expected(
            \"E_PARSE_UNEXPECTED\",
            format!(\"unexpected trailing token {{found}}\"),
            &[\"<EOF>\"],
        ));
    }}
    let tree = parser.builder.finish_top();
    Ok(Parsed {{ tree }})
}}

#[allow(dead_code)]
pub fn parse_recovering<'src>(
    source: &'src str,
    options: RecoveryOptions,
) -> ParseReport<'src> {{
    let (tokens, trivia_mask, errors) = Lexer::tokenize_recovering(source, options.max_errors);
    let mut parser = LlParser::<'src, true> {{
        source,
        pos: 0,
        builder: TreeBuilder::new(source, tokens, trivia_mask),
        errors,
        max_errors: options.max_errors,
        rule_stack: Vec::new(),
    }};
    let _ = parser.parse_rule_{start_idx}();
    if parser.peek0() != TokenKind::{eof_var} {{
        let found = parser.peek0().display();
        let err = *parser.error_expected(
            \"E_PARSE_UNEXPECTED\",
            format!(\"unexpected trailing token {{found}}\"),
            &[\"<EOF>\"],
        );
        parser.push_error(err);
        let err_mark = parser.builder.mark();
        while parser.peek0() != TokenKind::{eof_var} {{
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
struct LlParser<'src, const RECOVERING: bool> {{
    source: &'src str,
    non_trivia: Vec<u32>,
    pos: usize,
    builder: TreeBuilder<'src>,
    errors: Vec<ParseError>,
    max_errors: usize,
    rule_stack: Vec<(u32, usize)>,
}}

#[allow(dead_code)]
impl<'src, const RECOVERING: bool> LlParser<'src, RECOVERING> {{
    #[inline(always)]
    fn peek0(&self) -> TokenKind {{
        self.non_trivia
            .get(self.pos)
            .map_or(TokenKind::{eof_var}, |&idx| self.builder.token(idx).kind)
    }}

    #[inline]
    fn peek(&self, offset: usize) -> TokenKind {{
        self.pos
            .checked_add(offset)
            .and_then(|i| self.non_trivia.get(i))
            .map_or(TokenKind::{eof_var}, |&idx| self.builder.token(idx).kind)
    }}

    #[cold]
    #[inline(never)]
    fn peek_span(&self) -> Span {{
        if let Some(&idx) = self.non_trivia.get(self.pos) {{
            self.builder.token(idx).span()
        }} else {{
            let eof = self.source.len() as u32;
            Span::new(eof, eof)
        }}
    }}

    #[inline(always)]
    fn bump_token(&mut self) {{
        if let Some(&idx) = self.non_trivia.get(self.pos) {{
            self.builder.push_token(idx, FieldId::{none_fld});
            self.pos += 1;
        }}
    }}

    #[inline(always)]
    fn bump_token_field(&mut self, field: FieldId) {{
        if let Some(&idx) = self.non_trivia.get(self.pos) {{
            self.builder.push_token(idx, field);
            self.pos += 1;
        }}
    }}"
        )
        .ok();
    } else {
        writeln!(
            out,
            "#[allow(dead_code)]
struct LlParser<'src, const RECOVERING: bool> {{
    source: &'src str,
    pos: usize,
    builder: TreeBuilder<'src>,
    errors: Vec<ParseError>,
    max_errors: usize,
    rule_stack: Vec<(u32, usize)>,
}}

#[allow(dead_code)]
impl<'src, const RECOVERING: bool> LlParser<'src, RECOVERING> {{
    #[inline(always)]
    fn peek0(&self) -> TokenKind {{
        self.builder
            .tokens
            .get(self.pos)
            .map_or(TokenKind::{eof_var}, |t| t.kind)
    }}

    #[inline]
    fn peek(&self, offset: usize) -> TokenKind {{
        self.pos
            .checked_add(offset)
            .and_then(|i| self.builder.tokens.get(i))
            .map_or(TokenKind::{eof_var}, |t| t.kind)
    }}

    #[cold]
    #[inline(never)]
    fn peek_span(&self) -> Span {{
        if let Some(tok) = self.builder.tokens.get(self.pos) {{
            tok.span()
        }} else {{
            let eof = self.source.len() as u32;
            Span::new(eof, eof)
        }}
    }}

    #[inline(always)]
    fn bump_token(&mut self) {{
        if self.pos < self.builder.tokens.len() {{
            self.builder.push_token(self.pos as u32, FieldId::{none_fld});
            self.pos += 1;
        }}
    }}

    #[inline(always)]
    fn bump_token_field(&mut self, field: FieldId) {{
        if self.pos < self.builder.tokens.len() {{
            self.builder.push_token(self.pos as u32, field);
            self.pos += 1;
        }}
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
    ) -> Box<ParseError> {{
        let span = self.peek_span();
        let found_kind = self.peek0();
        let rules = if RECOVERING {{
            self.rule_stack
                .iter()
                .filter_map(|&(rid, _)| LL_RULE_NAMES.get(rid as usize).map(|s| (*s).to_string()))
                .collect()
        }} else {{
            Vec::new()
        }};
        Box::new(ParseError {{
            code,
            message,
            start: span.start,
            end: span.end,
            found: Some(found_kind.display().to_string()),
            expected: expected.iter().map(|s| (*s).to_string()).collect(),
            rules,
        }})
    }}

    #[cold]
    #[inline(never)]
    fn tag_rule_err(mut err: Box<ParseError>, rid: usize) -> Box<ParseError> {{
        if let Some(&name) = LL_RULE_NAMES.get(rid) {{
            err.rules.push(name.to_string());
        }}
        err
    }}

    #[cold]
    #[inline(never)]
    fn push_error(&mut self, err: ParseError) {{
        if self.errors.len() < self.max_errors {{
            self.errors.push(err);
        }}
    }}

    #[inline(always)]
    fn expect(&mut self, kind: TokenKind, expected_name: &str) -> Result<(), Box<ParseError>> {{
        if self.peek0() == kind {{
            self.bump_token();
            return Ok(());
        }}
        self.expect_fail(kind, expected_name, FieldId::{none_fld})
    }}

    #[inline(always)]
    fn expect_field(
        &mut self,
        kind: TokenKind,
        expected_name: &str,
        field: FieldId,
    ) -> Result<(), Box<ParseError>> {{
        if self.peek0() == kind {{
            self.bump_token_field(field);
            return Ok(());
        }}
        self.expect_fail(kind, expected_name, field)
    }}

    #[cold]
    #[inline(never)]
    fn expect_fail(
        &mut self,
        kind: TokenKind,
        expected_name: &str,
        field: FieldId,
    ) -> Result<(), Box<ParseError>> {{
        let found = self.peek0().display();
        let err = self.error_expected(
            \"E_PARSE_UNEXPECTED\",
            format!(\"expected {{expected_name}}, found {{found}}\"),
            &[expected_name],
        );
        if !RECOVERING {{
            return Err(err);
        }}
        self.push_error(*err);
        if self.peek(1) == kind && self.peek0() != TokenKind::{eof_var} {{
            let mark = self.builder.mark();
            self.bump_token();
            self.builder.wrap(mark, NodeKind::{err_nk});
            self.bump_token_field(field);
        }}
        Ok(())
    }}

    #[cold]
    #[inline(never)]
    fn handle_choice_error(&mut self, expected: &[&str]) -> Result<(), Box<ParseError>> {{
        let found = self.peek0().display();
        let err = self.error_expected(
            \"E_PARSE_UNEXPECTED\",
            format!(\"unexpected {{found}}\"),
            expected,
        );
        if !RECOVERING {{
            return Err(err);
        }}
        self.push_error(*err);
        let mark = self.builder.mark();
        if self.peek0() != TokenKind::{eof_var} {{
            self.bump_token();
        }}
        self.builder.wrap(mark, NodeKind::{err_nk});
        Ok(())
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

fn emit_rule_fn(out: &mut String, rid: RuleId, body: &[LlOp], ctx: &mut EmitLlCtx<'_>) {
    let idx = rid.index();
    let rule_u32 = rid.as_u32();
    let err_nk = &ctx.names.node_kind_variants[0];

    writeln!(
        out,
        "    fn parse_rule_{idx}(&mut self) -> Result<(), Box<ParseError>> {{
        if RECOVERING {{
            if self.rule_stack.contains(&({rule_u32}, self.pos)) {{
                let err_mark = self.builder.mark();
                self.builder.wrap(err_mark, NodeKind::{err_nk});
                return Ok(());
            }}
            self.rule_stack.push(({rule_u32}, self.pos));
        }}
        let res = (|| -> Result<(), Box<ParseError>> {{"
    )
    .ok();

    emit_ops_block(out, body, ctx, 3);

    writeln!(
        out,
        "            Ok(())
        }})();
        if RECOVERING {{
            self.rule_stack.pop();
            res
        }} else {{
            match res {{
                Ok(()) => Ok(()),
                Err(err) => Err(Self::tag_rule_err(err, {idx})),
            }}
        }}
    }}"
    )
    .ok();
}

fn emit_ops_block(out: &mut String, ops: &[LlOp], ctx: &mut EmitLlCtx<'_>, depth: usize) {
    let mut open_nodes: Vec<(String, crate::arena::NodeKindId)> = Vec::new();
    emit_ops_inner(out, ops, ctx, &mut open_nodes, depth);
}

fn emit_ops_inner(
    out: &mut String,
    ops: &[LlOp],
    ctx: &mut EmitLlCtx<'_>,
    open_nodes: &mut Vec<(String, crate::arena::NodeKindId)>,
    depth: usize,
) {
    let pad = "    ".repeat(depth);
    for op in ops {
        match op {
            LlOp::StartNode(nk) => {
                let id = ctx.next_id();
                let var = format!("node_mark_{id}");
                writeln!(out, "{pad}let {var} = self.builder.mark();").ok();
                open_nodes.push((var, *nk));
            }
            LlOp::FinishNode => {
                let (var, nk) = open_nodes
                    .pop()
                    .expect("balanced StartNode / FinishNode in LlOp sequence");
                let nk_var = ctx.names.node_kind_variant(nk).expect("valid NodeKindId");
                writeln!(out, "{pad}self.builder.wrap({var}, NodeKind::{nk_var});").ok();
            }
            LlOp::TagField { field, body } => {
                if field.is_none() {
                    emit_ops_inner(out, body, ctx, open_nodes, depth);
                } else if let [LlOp::Expect(tid)] = body.as_slice() {
                    let tok_var = ctx.names.token_variant(*tid).expect("valid TermId");
                    let info = &ctx.compiled.lex.terminals[tid.index()];
                    let disp = if info.display.is_empty() {
                        &info.name
                    } else {
                        &info.display
                    };
                    let lit = string_literal(Language::Rust, disp);
                    let fld_var = ctx.names.field_variant(*field);
                    writeln!(
                        out,
                        "{pad}self.expect_field(TokenKind::{tok_var}, {lit}, FieldId::{fld_var})?;"
                    )
                    .ok();
                } else {
                    let id = ctx.next_id();
                    let fld_var = ctx.names.field_variant(*field);
                    writeln!(out, "{pad}let fld_start_{id} = self.builder.mark();").ok();
                    emit_ops_inner(out, body, ctx, open_nodes, depth);
                    writeln!(out, "{pad}let fld_end_{id} = self.builder.mark();").ok();
                    writeln!(
                        out,
                        "{pad}self.builder.tag_range(fld_start_{id}, fld_end_{id}, FieldId::{fld_var});"
                    )
                    .ok();
                }
            }
            LlOp::Expect(tid) => {
                let tok_var = ctx.names.token_variant(*tid).expect("valid TermId");
                let info = &ctx.compiled.lex.terminals[tid.index()];
                let disp = if info.display.is_empty() {
                    &info.name
                } else {
                    &info.display
                };
                let lit = string_literal(Language::Rust, disp);
                writeln!(out, "{pad}self.expect(TokenKind::{tok_var}, {lit})?;").ok();
            }
            LlOp::Call(rid) => {
                let target_idx = rid.index();
                writeln!(out, "{pad}self.parse_rule_{target_idx}()?;").ok();
            }
            LlOp::Choice { decision, arms } => {
                let dec = &ctx.plan.decisions[*decision];
                let expected = ctx.format_expected_syms(&dec.expected_first);
                if arms.is_empty() {
                    writeln!(out, "{pad}self.handle_choice_error({expected})?;").ok();
                } else {
                    let la_slices: Vec<&[Vec<LookaheadSym>]> =
                        arms.iter().map(|a| a.lookahead.as_slice()).collect();
                    if let Some((arm_pats, covered)) = ctx.collect_disjoint_arm_patterns(&la_slices)
                    {
                        writeln!(out, "{pad}match self.peek0() {{").ok();
                        for (arm, vars) in arms.iter().zip(arm_pats) {
                            let pat = ctx.format_pattern(&vars);
                            writeln!(out, "{pad}    {pat} => {{").ok();
                            emit_ops_block(out, &arm.ops, ctx, depth + 2);
                            writeln!(out, "{pad}    }}").ok();
                        }
                        if covered < ctx.total_token_kinds {
                            writeln!(out, "{pad}    _ => self.handle_choice_error({expected})?,")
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
                            emit_ops_block(out, &arm.ops, ctx, depth + 1);
                        }
                        writeln!(out, "{pad}}} else {{").ok();
                        writeln!(out, "{pad}    self.handle_choice_error({expected})?;").ok();
                        writeln!(out, "{pad}}}").ok();
                    }
                }
            }
            LlOp::Optional {
                decision: _,
                when,
                body,
            } => {
                if let Some(vars) = ctx.single_token_variants(when) {
                    let pat = ctx.format_pattern(&vars);
                    writeln!(out, "{pad}if matches!(self.peek0(), {pat}) {{").ok();
                } else {
                    let alts = ctx.format_lookahead_alts(when);
                    writeln!(out, "{pad}if self.matches_any({alts}) {{").ok();
                }
                emit_ops_block(out, body, ctx, depth + 1);
                writeln!(out, "{pad}}}").ok();
            }
            LlOp::Repeat {
                decision: _,
                min,
                max,
                when,
                body,
            } => {
                if *min == 1 {
                    emit_ops_block(out, body, ctx, depth);
                } else if *min > 1 {
                    writeln!(out, "{pad}for _ in 0..{min}u32 {{").ok();
                    emit_ops_block(out, body, ctx, depth + 1);
                    writeln!(out, "{pad}}}").ok();
                }

                let cond = if let Some(vars) = ctx.single_token_variants(when) {
                    let pat = ctx.format_pattern(&vars);
                    format!("matches!(self.peek0(), {pat})")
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
                        emit_ops_block(out, body, ctx, depth + 1);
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
                        emit_ops_block(out, body, ctx, depth + 1);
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
            }
            LlOp::Pratt(op_id) => {
                let op_idx = op_id.index();
                writeln!(out, "{pad}self.parse_pratt_{op_idx}(0)?;").ok();
            }
        }
    }
}

fn emit_pratt_nud_prefix(
    out: &mut String,
    p: &crate::plan::PrattPrefix,
    idx: usize,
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
    emit_ops_block(out, &p.head_ops, ctx, depth);
    writeln!(out, "{pad}if !RECOVERING || self.pos > head_pos_{id} {{").ok();
    if !p.operand_field.is_none() {
        let fld_var = ctx.names.field_variant(p.operand_field);
        writeln!(out, "{pad}    let op_start_{id} = self.builder.mark();").ok();
        writeln!(out, "{pad}    self.parse_pratt_{idx}({})?;", p.bp).ok();
        writeln!(out, "{pad}    let op_end_{id} = self.builder.mark();").ok();
        writeln!(
            out,
            "{pad}    self.builder.tag_range(op_start_{id}, op_end_{id}, FieldId::{fld_var});"
        )
        .ok();
    } else {
        writeln!(out, "{pad}    self.parse_pratt_{idx}({})?;", p.bp).ok();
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
    ctx: &mut EmitLlCtx<'_>,
    depth: usize,
) {
    let pad = "    ".repeat(depth);
    if let Some(nk) = a.variant_node {
        let id = ctx.next_id();
        let nk_var = ctx.names.node_kind_variant(nk).expect("valid NodeKindId");
        writeln!(out, "{pad}let a_mark_{id} = self.builder.mark();").ok();
        emit_ops_block(out, &a.ops, ctx, depth);
        writeln!(
            out,
            "{pad}self.builder.wrap(a_mark_{id}, NodeKind::{nk_var});"
        )
        .ok();
    } else {
        emit_ops_block(out, &a.ops, ctx, depth);
    }
}

fn emit_pratt_led_body(
    out: &mut String,
    led: &crate::plan::PrattLed,
    idx: usize,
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
{pad}    let found = self.peek0().display();
{pad}    let err = self.error_expected(
{pad}        \"E_PARSE_NONASSOC\",
{pad}        format!(\"non-associative operator {{found}} cannot be chained\"),
{pad}        &[],
{pad}    );
{pad}    if !RECOVERING {{
{pad}        return Err(err);
{pad}    }}
{pad}    self.push_error(*err);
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
            emit_ops_block(out, &led.op_ops, ctx, depth);
        }
        PrattLedKind::Binary => {
            let id = ctx.next_id();
            writeln!(
                out,
                "{pad}let op_pos_{id} = if RECOVERING {{ self.pos }} else {{ 0 }};"
            )
            .ok();
            emit_ops_block(out, &led.op_ops, ctx, depth);
            writeln!(out, "{pad}if !RECOVERING || self.pos > op_pos_{id} {{").ok();
            if !led.rhs_field.is_none() {
                let rhs_fld = ctx.names.field_variant(led.rhs_field);
                writeln!(out, "{pad}    let rhs_start_{id} = self.builder.mark();").ok();
                writeln!(out, "{pad}    self.parse_pratt_{idx}({})?;", led.rbp).ok();
                writeln!(out, "{pad}    let rhs_end_{id} = self.builder.mark();").ok();
                writeln!(
                    out,
                    "{pad}    self.builder.tag_range(rhs_start_{id}, rhs_end_{id}, FieldId::{rhs_fld});"
                )
                .ok();
            } else {
                writeln!(out, "{pad}    self.parse_pratt_{idx}({})?;", led.rbp).ok();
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
            emit_ops_block(out, &led.op_ops, ctx, depth);
            writeln!(out, "{pad}if !RECOVERING || self.pos > first_pos_{id} {{").ok();
            if !led.mid_field.is_none() {
                let mid_fld = ctx.names.field_variant(led.mid_field);
                writeln!(out, "{pad}    let mid_start_{id} = self.builder.mark();").ok();
                writeln!(out, "{pad}    self.parse_pratt_{idx}(0)?;").ok();
                writeln!(out, "{pad}    let mid_end_{id} = self.builder.mark();").ok();
                writeln!(
                    out,
                    "{pad}    self.builder.tag_range(mid_start_{id}, mid_end_{id}, FieldId::{mid_fld});"
                )
                .ok();
            } else {
                writeln!(out, "{pad}    self.parse_pratt_{idx}(0)?;").ok();
            }
            writeln!(out, "{pad}}}").ok();

            writeln!(
                out,
                "{pad}let second_pos_{id} = if RECOVERING {{ self.pos }} else {{ 0 }};"
            )
            .ok();
            emit_ops_block(out, &led.second_ops, ctx, depth);
            writeln!(out, "{pad}if !RECOVERING || self.pos > second_pos_{id} {{").ok();
            if !led.rhs_field.is_none() {
                let rhs_fld = ctx.names.field_variant(led.rhs_field);
                writeln!(out, "{pad}    let rhs_start_{id} = self.builder.mark();").ok();
                writeln!(out, "{pad}    self.parse_pratt_{idx}({})?;", led.rbp).ok();
                writeln!(out, "{pad}    let rhs_end_{id} = self.builder.mark();").ok();
                writeln!(
                    out,
                    "{pad}    self.builder.tag_range(rhs_start_{id}, rhs_end_{id}, FieldId::{rhs_fld});"
                )
                .ok();
            } else {
                writeln!(out, "{pad}    self.parse_pratt_{idx}({})?;", led.rbp).ok();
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

    writeln!(
        out,
        "    fn parse_pratt_{idx}(&mut self, {min_bp_param}) -> Result<(), Box<ParseError>> {{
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
        writeln!(out, "        self.handle_choice_error({nud_expected})?;").ok();
    } else {
        let mut nud_la: Vec<&[Vec<LookaheadSym>]> = Vec::with_capacity(total_nud);
        for p in &pratt.prefix {
            nud_la.push(p.lookahead.as_slice());
        }
        for a in &pratt.atoms {
            nud_la.push(a.lookahead.as_slice());
        }

        if let Some((arm_pats, covered)) = ctx.collect_disjoint_arm_patterns(&nud_la) {
            writeln!(out, "        match self.peek0() {{").ok();
            let mut pat_iter = arm_pats.into_iter();
            for p in &pratt.prefix {
                let vars = pat_iter.next().expect("prefix pattern");
                let pat = ctx.format_pattern(&vars);
                writeln!(out, "            {pat} => {{").ok();
                emit_pratt_nud_prefix(out, p, idx, ctx, 4);
                writeln!(out, "            }}").ok();
            }
            for a in &pratt.atoms {
                let vars = pat_iter.next().expect("atom pattern");
                let pat = ctx.format_pattern(&vars);
                writeln!(out, "            {pat} => {{").ok();
                emit_pratt_nud_atom(out, a, ctx, 4);
                writeln!(out, "            }}").ok();
            }
            if covered < ctx.total_token_kinds {
                writeln!(
                    out,
                    "            _ => self.handle_choice_error({nud_expected})?,"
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
                emit_pratt_nud_prefix(out, p, idx, ctx, 3);
            }
            for a in &pratt.atoms {
                let alts = ctx.format_lookahead_alts(&a.lookahead);
                if arm_idx == 0 {
                    writeln!(out, "        if self.matches_any({alts}) {{").ok();
                } else {
                    writeln!(out, "        }} else if self.matches_any({alts}) {{").ok();
                }
                arm_idx += 1;
                emit_pratt_nud_atom(out, a, ctx, 3);
            }
            writeln!(out, "        }} else {{").ok();
            writeln!(
                out,
                "            self.handle_choice_error({nud_expected})?;"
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
            writeln!(out, "            match self.peek0() {{").ok();
            for (led, vars) in pratt.led.iter().zip(arm_pats) {
                let pat = ctx.format_pattern(&vars);
                writeln!(out, "                {pat} => {{").ok();
                emit_pratt_led_body(out, led, idx, has_nonassoc, ctx, 5);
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
                emit_pratt_led_body(out, led, idx, has_nonassoc, ctx, 4);
                writeln!(out, "                continue;").ok();
                writeln!(out, "            }}").ok();
            }
            writeln!(out, "            break;").ok();
        }
        writeln!(out, "        }}").ok();
    }

    writeln!(out, "        Ok(())\n    }}").ok();
}
