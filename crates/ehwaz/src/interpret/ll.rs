use std::collections::BTreeSet;

use crate::arena::{FieldId, Idx, NodeKindId, OpRuleId, RuleId};
use crate::cst::{Token, Tree, TreeBuilder};
use crate::plan::{
    CompiledGrammar, LlArm, LlOp, LookaheadSym, PrattAtom, PrattLedKind, PrattPlan, PrattPrefix,
    PredictivePlan,
};

use super::lex::LexOutput;
use super::types::{ParseError, ParseReport};
use super::{
    current_error_location, finalize_recovering_builder, format_lookahead_sym, format_term_kind,
    rule_names_from_ids, wrap_remaining_tokens_as_error,
};

enum ParseFailure {
    Strict(ParseError),
    Aborted,
}

pub(crate) fn parse_ll<'src>(
    compiled: &CompiledGrammar,
    plan: &PredictivePlan,
    source: &'src str,
    lex: LexOutput,
) -> Result<Tree<'src>, ParseError> {
    let mut driver = LlDriver::new(compiled, plan, source, lex, false, 1);
    match driver.call_rule(plan.start, &[]) {
        Ok(()) => {
            if driver.pos < driver.non_trivia.len() {
                return Err(driver.trailing_error());
            }
            Ok(driver.builder.finish_top())
        }
        Err(ParseFailure::Strict(err)) => Err(err),
        Err(ParseFailure::Aborted) => unreachable!("strict mode never aborts via budget"),
    }
}

pub(crate) fn parse_ll_recovering<'src>(
    compiled: &CompiledGrammar,
    plan: &PredictivePlan,
    source: &'src str,
    lex: LexOutput,
    max_errors: usize,
) -> ParseReport<'src> {
    let mut driver = LlDriver::new(compiled, plan, source, lex, true, max_errors);
    let res = driver.call_rule(plan.start, &[]);
    match res {
        Ok(()) => {
            if driver.pos < driver.non_trivia.len() {
                let err = driver.trailing_error();
                if driver.errors.len() < driver.max_errors {
                    driver.errors.push(err);
                }
                wrap_remaining_tokens_as_error(
                    &mut driver.builder,
                    &driver.non_trivia,
                    &mut driver.pos,
                );
            }
        }
        Err(ParseFailure::Aborted) => {
            while let Some((nk, mark)) = driver.node_stack.pop() {
                driver.builder.wrap(mark, nk);
            }
            wrap_remaining_tokens_as_error(
                &mut driver.builder,
                &driver.non_trivia,
                &mut driver.pos,
            );
        }
        Err(ParseFailure::Strict(_)) => unreachable!("recovering mode never returns Strict"),
    }

    while let Some((nk, mark)) = driver.node_stack.pop() {
        driver.builder.wrap(mark, nk);
    }

    let tree = finalize_recovering_builder(driver.builder);
    ParseReport {
        tree,
        errors: driver.errors,
    }
}

struct LlDriver<'a, 'src> {
    compiled: &'a CompiledGrammar,
    plan: &'a PredictivePlan,
    source: &'src str,
    tokens: Vec<Token>,
    non_trivia: Vec<u32>,
    builder: TreeBuilder<'src>,
    node_stack: Vec<(NodeKindId, u32)>,
    rule_stack: Vec<RuleId>,
    pos: usize,
    recovering: bool,
    max_errors: usize,
    errors: Vec<ParseError>,
}

impl<'a, 'src> LlDriver<'a, 'src> {
    fn new(
        compiled: &'a CompiledGrammar,
        plan: &'a PredictivePlan,
        source: &'src str,
        lex: LexOutput,
        recovering: bool,
        max_errors: usize,
    ) -> Self {
        let LexOutput {
            tokens,
            trivia_mask,
            non_trivia,
            errors,
        } = lex;
        let tokens_clone = tokens.clone();
        let builder = TreeBuilder::new(source, tokens, trivia_mask);
        Self {
            compiled,
            plan,
            source,
            tokens: tokens_clone,
            non_trivia,
            builder,
            node_stack: Vec::new(),
            rule_stack: Vec::new(),
            pos: 0,
            recovering,
            max_errors,
            errors,
        }
    }

    #[inline]
    fn peek_kind(&self, offset: usize) -> u16 {
        self.non_trivia
            .get(self.pos + offset)
            .and_then(|&tok_idx| self.tokens.get(tok_idx as usize))
            .map_or(self.compiled.lex.eof_kind, |tok| tok.kind)
    }

    #[inline]
    fn sym_kind(&self, sym: LookaheadSym) -> u16 {
        match sym {
            LookaheadSym::Term(t) => t.0 as u16,
            LookaheadSym::Eof => self.compiled.lex.eof_kind,
        }
    }

    #[inline]
    fn matches_tuple(&self, tuple: &[LookaheadSym]) -> bool {
        tuple
            .iter()
            .enumerate()
            .all(|(i, &s)| self.peek_kind(i) == self.sym_kind(s))
    }

    #[inline]
    fn matches_non_empty_tuple(&self, tuple: &[LookaheadSym]) -> bool {
        !tuple.is_empty() && self.matches_tuple(tuple)
    }

    #[inline]
    fn matches_any(&self, tuples: &[Vec<LookaheadSym>]) -> bool {
        tuples.iter().any(|tuple| self.matches_tuple(tuple))
    }

    fn match_choice_arm<'p>(&self, arms: &'p [LlArm]) -> Option<&'p LlArm> {
        arms.iter()
            .find(|arm| {
                arm.lookahead
                    .iter()
                    .any(|tuple| self.matches_non_empty_tuple(tuple))
            })
            .or_else(|| {
                arms.iter()
                    .find(|arm| arm.lookahead.iter().any(|tuple| tuple.is_empty()))
            })
    }

    fn fail_or_record(&mut self, err: ParseError) -> Result<(), ParseFailure> {
        if !self.recovering {
            return Err(ParseFailure::Strict(err));
        }
        if self.errors.len() >= self.max_errors {
            return Err(ParseFailure::Aborted);
        }
        self.errors.push(err);
        Ok(())
    }

    fn make_error(&self, code: &'static str, message: String, expected: Vec<String>) -> ParseError {
        let (start, end, found) =
            current_error_location(self.source, &self.tokens, &self.non_trivia, self.pos);
        ParseError {
            code,
            message,
            start,
            end,
            found,
            expected,
            rules: rule_names_from_ids(self.compiled, &self.rule_stack),
        }
    }

    fn trailing_error(&self) -> ParseError {
        let (start, end, found) =
            current_error_location(self.source, &self.tokens, &self.non_trivia, self.pos);
        let message = match &found {
            Some(text) => format!("unexpected trailing token `{text}`"),
            None => "unexpected trailing input".to_string(),
        };
        let rules = self
            .compiled
            .hir
            .rules
            .get(self.plan.start)
            .map(|r| vec![r.name.clone()])
            .unwrap_or_default();
        ParseError {
            code: "E_PARSE_TRAILING",
            message,
            start,
            end,
            found,
            expected: vec!["EOF".to_string()],
            rules,
        }
    }

    fn unexpected_message(&self) -> String {
        if let Some(&tok_idx) = self.non_trivia.get(self.pos)
            && let Some(tok) = self.tokens.get(tok_idx as usize)
        {
            return format!("unexpected token `{}`", tok.text(self.source));
        }
        "unexpected end of input".to_string()
    }

    fn nonassoc_message(&self) -> String {
        if let Some(&tok_idx) = self.non_trivia.get(self.pos)
            && let Some(tok) = self.tokens.get(tok_idx as usize)
        {
            return format!(
                "non-associative operator `{}` cannot be chained",
                tok.text(self.source)
            );
        }
        "non-associative operator cannot be chained".to_string()
    }

    fn call_rule(&mut self, rid: RuleId, sync: &[u16]) -> Result<(), ParseFailure> {
        let Some(Some(rule_plan)) = self.plan.rules.get(rid) else {
            let err = self.make_error(
                "E_PARSE_UNEXPECTED",
                format!("missing LL plan for rule {}", rid.index()),
                Vec::new(),
            );
            return self.fail_or_record(err);
        };
        self.rule_stack.push(rid);
        let res = self.exec_ops(&rule_plan.body, sync);
        self.rule_stack.pop();
        res
    }

    fn exec_ops(&mut self, ops: &[LlOp], sync: &[u16]) -> Result<(), ParseFailure> {
        for (idx, op) in ops.iter().enumerate() {
            let next_sync;
            let op_sync = if self.recovering {
                next_sync = self.collect_sync_from_tail(&ops[idx + 1..], sync);
                next_sync.as_slice()
            } else {
                &[]
            };

            match op {
                LlOp::StartNode(nk) => {
                    self.node_stack.push((*nk, self.builder.mark()));
                }
                LlOp::FinishNode => {
                    if let Some((nk, mark)) = self.node_stack.pop() {
                        self.builder.wrap(mark, nk);
                    }
                }
                LlOp::TagField { field, body } => {
                    let mark = self.builder.mark();
                    self.exec_ops(body, op_sync)?;
                    self.builder.tag_range(mark, self.builder.mark(), *field);
                }
                LlOp::Expect(tid) => {
                    let expected_kind = tid.0 as u16;
                    if self.peek_kind(0) == expected_kind {
                        self.builder
                            .push_token(self.non_trivia[self.pos], FieldId::NONE);
                        self.pos += 1;
                    } else {
                        let expected = vec![format_term_kind(self.compiled, expected_kind)];
                        let err = self.make_error(
                            "E_PARSE_UNEXPECTED",
                            self.unexpected_message(),
                            expected,
                        );
                        self.fail_or_record(err)?;

                        if self.pos < self.non_trivia.len() && self.peek_kind(1) == expected_kind {
                            let err_mark = self.builder.mark();
                            self.builder
                                .push_token(self.non_trivia[self.pos], FieldId::NONE);
                            self.builder.wrap(err_mark, NodeKindId(0));
                            self.pos += 1;

                            self.builder
                                .push_token(self.non_trivia[self.pos], FieldId::NONE);
                            self.pos += 1;
                        } else {
                            let err_mark = self.builder.mark();
                            self.builder.wrap(err_mark, NodeKindId(0));
                        }
                    }
                }
                LlOp::Call(rid) => {
                    self.call_rule(*rid, op_sync)?;
                }
                LlOp::Choice { decision, arms } => {
                    if let Some(arm) = self.match_choice_arm(arms) {
                        self.exec_ops(&arm.ops, op_sync)?;
                    } else {
                        let expected = self
                            .plan
                            .decisions
                            .get(*decision)
                            .map(|d| {
                                d.expected_first
                                    .iter()
                                    .map(|&s| format_lookahead_sym(self.compiled, s))
                                    .collect()
                            })
                            .unwrap_or_default();
                        let err = self.make_error(
                            "E_PARSE_UNEXPECTED",
                            self.unexpected_message(),
                            expected,
                        );
                        self.fail_or_record(err)?;

                        let err_mark = self.builder.mark();
                        let mut skipped = false;
                        while self.pos < self.non_trivia.len() {
                            if arms.iter().any(|arm| {
                                arm.lookahead
                                    .iter()
                                    .any(|t| self.matches_non_empty_tuple(t))
                            }) {
                                break;
                            }
                            if op_sync.contains(&self.peek_kind(0)) {
                                break;
                            }
                            self.builder
                                .push_token(self.non_trivia[self.pos], FieldId::NONE);
                            self.pos += 1;
                            skipped = true;
                        }
                        if skipped {
                            self.builder.wrap(err_mark, NodeKindId(0));
                        }
                        if let Some(arm) = self.match_choice_arm(arms) {
                            self.exec_ops(&arm.ops, op_sync)?;
                        } else if !skipped {
                            self.builder.wrap(err_mark, NodeKindId(0));
                        }
                    }
                }
                LlOp::Optional { when, body, .. } => {
                    if self.matches_any(when) {
                        self.exec_ops(body, op_sync)?;
                    }
                }
                LlOp::Repeat {
                    min,
                    max,
                    when,
                    body,
                    ..
                } => {
                    let body_sync;
                    let iter_sync = if self.recovering {
                        body_sync = self.repeat_body_sync(when, op_sync);
                        body_sync.as_slice()
                    } else {
                        &[]
                    };
                    let mut count = 0u32;
                    while count < *min {
                        self.exec_ops(body, iter_sync)?;
                        count += 1;
                    }
                    while max.is_none_or(|m| count < m) && self.matches_any(when) {
                        let before = self.pos;
                        self.exec_ops(body, iter_sync)?;
                        count += 1;
                        if self.recovering && self.pos == before {
                            break;
                        }
                    }
                }
                LlOp::Pratt(op_id) => {
                    let pratt_rule = self.plan.pratt.get(*op_id).map(|p| p.rule);
                    let pushed = match pratt_rule {
                        Some(rid) if self.rule_stack.last().copied() != Some(rid) => {
                            self.rule_stack.push(rid);
                            true
                        }
                        _ => false,
                    };
                    let res = self.parse_pratt(*op_id, 0, op_sync);
                    if pushed {
                        self.rule_stack.pop();
                    }
                    res?;
                }
                LlOp::Adjacent => {
                    let ok = self.pos > 0
                        && self.pos < self.non_trivia.len()
                        && self.tokens[self.non_trivia[self.pos - 1] as usize].end
                            == self.tokens[self.non_trivia[self.pos] as usize].start;
                    if !ok {
                        let err = self.make_error(
                            "E_PARSE_UNEXPECTED",
                            "expected adjacent token without whitespace".to_string(),
                            Vec::new(),
                        );
                        self.fail_or_record(err)?;
                    }
                }
                LlOp::AndTerms(terms) => {
                    let cur = self.peek_kind(0);
                    if !terms.iter().any(|t| t.0 as u16 == cur) {
                        let expected = terms
                            .iter()
                            .map(|t| format_term_kind(self.compiled, t.0 as u16))
                            .collect();
                        let err = self.make_error(
                            "E_PARSE_UNEXPECTED",
                            self.unexpected_message(),
                            expected,
                        );
                        self.fail_or_record(err)?;
                    }
                }
                LlOp::NotTerms(terms) => {
                    let cur = self.peek_kind(0);
                    if terms.iter().any(|t| t.0 as u16 == cur) {
                        let err = self.make_error(
                            "E_PARSE_UNEXPECTED",
                            self.unexpected_message(),
                            Vec::new(),
                        );
                        self.fail_or_record(err)?;
                    }
                }
            }
        }
        Ok(())
    }

    fn parse_pratt(
        &mut self,
        op_id: OpRuleId,
        min_bp: u8,
        sync: &[u16],
    ) -> Result<(), ParseFailure> {
        let Some(pratt) = self.plan.pratt.get(op_id) else {
            let err = self.make_error(
                "E_PARSE_UNEXPECTED",
                format!("missing Pratt operator plan {}", op_id.index()),
                Vec::new(),
            );
            return self.fail_or_record(err);
        };

        let mut lhs_mark = self.builder.mark();

        // 1. NUD: always check ALL prefix arms (regardless of min_bp) and atoms.
        if let Some(p) = self.match_pratt_prefix_non_empty(&pratt.prefix) {
            self.exec_pratt_prefix(op_id, p, lhs_mark, sync)?;
        } else if let Some(a) = self.match_pratt_atom_non_empty(&pratt.atoms) {
            self.exec_pratt_atom(a, lhs_mark, sync)?;
        } else if let Some(p) = pratt
            .prefix
            .iter()
            .find(|p| p.lookahead.iter().any(|t| t.is_empty()))
        {
            self.exec_pratt_prefix(op_id, p, lhs_mark, sync)?;
        } else if let Some(a) = pratt
            .atoms
            .iter()
            .find(|a| a.lookahead.iter().any(|t| t.is_empty()))
        {
            self.exec_pratt_atom(a, lhs_mark, sync)?;
        } else {
            let expected = self.pratt_nud_expected(pratt);
            let err = self.make_error("E_PARSE_UNEXPECTED", self.unexpected_message(), expected);
            self.fail_or_record(err)?;

            let err_mark = self.builder.mark();
            let mut skipped = false;
            while self.pos < self.non_trivia.len() {
                if self.matches_nud_start(pratt) || sync.contains(&self.peek_kind(0)) {
                    break;
                }
                self.builder
                    .push_token(self.non_trivia[self.pos], FieldId::NONE);
                self.pos += 1;
                skipped = true;
            }
            if skipped {
                self.builder.wrap(err_mark, NodeKindId(0));
                lhs_mark = self.builder.mark();
            }
            if let Some(p) = self.match_pratt_prefix_non_empty(&pratt.prefix) {
                self.exec_pratt_prefix(op_id, p, lhs_mark, sync)?;
            } else if let Some(a) = self.match_pratt_atom_non_empty(&pratt.atoms) {
                self.exec_pratt_atom(a, lhs_mark, sync)?;
            } else {
                if !skipped {
                    self.builder.wrap(err_mark, NodeKindId(0));
                }
                return Ok(());
            }
        }

        // 2. LED loop
        let mut locked_nonassoc: Option<u16> = None;
        while let Some(arm) = pratt
            .led
            .iter()
            .find(|arm| self.matches_any(&arm.lookahead))
        {
            if arm.lbp < min_bp {
                break;
            }
            let node_kind = if arm.nonassoc && locked_nonassoc == Some(arm.tier_id) {
                let err = self.make_error("E_PARSE_NONASSOC", self.nonassoc_message(), Vec::new());
                self.fail_or_record(err)?;
                NodeKindId(0)
            } else {
                arm.node_kind
            };

            let before = self.pos;
            let lhs_end = self.builder.mark();
            self.builder.tag_range(lhs_mark, lhs_end, arm.lhs_field);
            self.exec_ops(&arm.op_ops, sync)?;

            match arm.kind {
                PrattLedKind::Postfix => {}
                PrattLedKind::Binary => {
                    let rhs_m = self.builder.mark();
                    self.parse_pratt(op_id, arm.rbp, sync)?;
                    self.builder
                        .tag_range(rhs_m, self.builder.mark(), arm.rhs_field);
                }
                PrattLedKind::Ternary => {
                    let mid_m = self.builder.mark();
                    let mid_sync_vec;
                    let mid_sync = if self.recovering {
                        mid_sync_vec = self.collect_sync_from_tail(&arm.second_ops, sync);
                        mid_sync_vec.as_slice()
                    } else {
                        &[]
                    };
                    self.parse_pratt(op_id, 0, mid_sync)?;
                    self.builder
                        .tag_range(mid_m, self.builder.mark(), arm.mid_field);
                    self.exec_ops(&arm.second_ops, sync)?;
                    let rhs_m = self.builder.mark();
                    self.parse_pratt(op_id, arm.rbp, sync)?;
                    self.builder
                        .tag_range(rhs_m, self.builder.mark(), arm.rhs_field);
                }
            }

            self.builder.wrap(lhs_mark, node_kind);
            locked_nonassoc = if arm.nonassoc {
                Some(arm.tier_id)
            } else {
                None
            };

            if self.recovering && self.pos == before {
                break;
            }
        }

        Ok(())
    }

    fn exec_pratt_prefix(
        &mut self,
        op_id: OpRuleId,
        p: &PrattPrefix,
        lhs_mark: u32,
        sync: &[u16],
    ) -> Result<(), ParseFailure> {
        self.exec_ops(&p.head_ops, sync)?;
        let op_mark = self.builder.mark();
        self.parse_pratt(op_id, p.bp, sync)?;
        self.builder
            .tag_range(op_mark, self.builder.mark(), p.operand_field);
        self.builder.wrap(lhs_mark, p.node_kind);
        Ok(())
    }

    fn exec_pratt_atom(
        &mut self,
        a: &PrattAtom,
        lhs_mark: u32,
        sync: &[u16],
    ) -> Result<(), ParseFailure> {
        self.exec_ops(&a.ops, sync)?;
        if let Some(nk) = a.variant_node {
            self.builder.wrap(lhs_mark, nk);
        }
        Ok(())
    }

    fn match_pratt_prefix_non_empty<'p>(
        &self,
        prefixes: &'p [PrattPrefix],
    ) -> Option<&'p PrattPrefix> {
        prefixes.iter().find(|p| {
            p.lookahead
                .iter()
                .any(|tuple| self.matches_non_empty_tuple(tuple))
        })
    }

    fn match_pratt_atom_non_empty<'p>(&self, atoms: &'p [PrattAtom]) -> Option<&'p PrattAtom> {
        atoms.iter().find(|a| {
            a.lookahead
                .iter()
                .any(|tuple| self.matches_non_empty_tuple(tuple))
        })
    }

    fn matches_nud_start(&self, pratt: &PrattPlan) -> bool {
        self.match_pratt_prefix_non_empty(&pratt.prefix).is_some()
            || self.match_pratt_atom_non_empty(&pratt.atoms).is_some()
    }

    fn pratt_nud_expected(&self, pratt: &PrattPlan) -> Vec<String> {
        let mut syms = BTreeSet::new();
        for p in &pratt.prefix {
            for tuple in &p.lookahead {
                if let Some(&first) = tuple.first() {
                    syms.insert(first);
                }
            }
        }
        for a in &pratt.atoms {
            for tuple in &a.lookahead {
                if let Some(&first) = tuple.first() {
                    syms.insert(first);
                }
            }
        }
        syms.into_iter()
            .map(|s| format_lookahead_sym(self.compiled, s))
            .collect()
    }

    fn collect_sync_from_tail(&self, tail: &[LlOp], outer_sync: &[u16]) -> Vec<u16> {
        let mut sync = Vec::new();
        if self.collect_first_sync(tail, &mut sync) {
            for &k in outer_sync {
                if !sync.contains(&k) {
                    sync.push(k);
                }
            }
        }
        sync
    }

    fn collect_first_sync(&self, ops: &[LlOp], out: &mut Vec<u16>) -> bool {
        for op in ops {
            match op {
                LlOp::StartNode(_)
                | LlOp::FinishNode
                | LlOp::Adjacent
                | LlOp::AndTerms(_)
                | LlOp::NotTerms(_) => {}
                LlOp::Expect(tid) => {
                    let kind = tid.0 as u16;
                    if !out.contains(&kind) {
                        out.push(kind);
                    }
                    return false;
                }
                LlOp::TagField { body, .. } => {
                    if !self.collect_first_sync(body, out) {
                        return false;
                    }
                }
                LlOp::Optional { when, .. } => {
                    self.push_first_terms(when, out);
                }
                LlOp::Repeat {
                    min, when, body, ..
                } => {
                    if *min > 0 {
                        if !self.collect_first_sync(body, out) {
                            return false;
                        }
                    } else {
                        self.push_first_terms(when, out);
                    }
                }
                LlOp::Choice { arms, .. } => {
                    let mut has_empty = false;
                    for arm in arms {
                        if arm.lookahead.iter().any(|t| t.is_empty()) {
                            has_empty = true;
                        }
                        self.push_first_terms(&arm.lookahead, out);
                    }
                    if !has_empty {
                        return false;
                    }
                }
                LlOp::Call(_) | LlOp::Pratt(_) => {
                    return true;
                }
            }
        }
        true
    }

    fn push_first_terms(&self, tuples: &[Vec<LookaheadSym>], out: &mut Vec<u16>) {
        for tuple in tuples {
            if let Some(&LookaheadSym::Term(tid)) = tuple.first() {
                let kind = tid.0 as u16;
                if !out.contains(&kind) {
                    out.push(kind);
                }
            }
        }
    }

    fn repeat_body_sync(&self, when: &[Vec<LookaheadSym>], outer_sync: &[u16]) -> Vec<u16> {
        let mut sync = Vec::new();
        self.push_first_terms(when, &mut sync);
        for &k in outer_sync {
            if !sync.contains(&k) {
                sync.push(k);
            }
        }
        sync
    }
}
