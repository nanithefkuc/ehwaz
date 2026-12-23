use crate::arena::{FieldId, Idx, NodeKindId, OpRuleId, RuleId, TermId};
use crate::cst::{Edge, Token, Tree, TreeBuilder};
use crate::plan::{CompiledGrammar, PackratOp, PackratPlan, PrattLedKind};

use super::lex::LexOutput;
use super::types::{ParseError, ParseReport};
use super::{
    current_error_location, finalize_recovering_builder, format_term_kind, rule_names_from_ids,
    wrap_remaining_tokens_as_error,
};

pub(crate) fn parse_packrat<'src>(
    compiled: &CompiledGrammar,
    plan: &PackratPlan,
    source: &'src str,
    lex: LexOutput,
) -> Result<Tree<'src>, ParseError> {
    let mut driver = PackratDriver::new(compiled, plan, source, lex, false, 1);
    let start_ok = driver.call_rule(plan.start);
    if !start_ok || driver.pos < driver.non_trivia.len() {
        return Err(driver.build_strict_error(start_ok));
    }
    Ok(driver.builder.finish_top())
}

pub(crate) fn parse_packrat_recovering<'src>(
    compiled: &CompiledGrammar,
    plan: &PackratPlan,
    source: &'src str,
    lex: LexOutput,
    max_errors: usize,
) -> ParseReport<'src> {
    let mut driver = PackratDriver::new(compiled, plan, source, lex, true, max_errors);
    let start_ok = driver.call_rule(plan.start);
    if !start_ok || driver.pos < driver.non_trivia.len() {
        if driver.errors.len() < driver.max_errors {
            driver.emit_top_level_error(start_ok);
        }
        wrap_remaining_tokens_as_error(&mut driver.builder, &driver.non_trivia, &mut driver.pos);
    }
    let tree = finalize_recovering_builder(driver.builder);
    ParseReport {
        tree,
        errors: driver.errors,
    }
}

const TAG_EMPTY: u8 = 0;
const TAG_FAIL: u8 = 1;
const TAG_MATCH_EMPTY: u8 = 2;
const TAG_MATCH_ONE: u8 = 3;
const TAG_MATCH_MANY: u8 = 4;

#[derive(Clone, Copy)]
enum MemoResult {
    Fail,
    MatchEmpty { end_pos: u32 },
    MatchOne { end_pos: u32, edge: Edge },
    MatchMany { end_pos: u32, start: u32, len: u32 },
}

#[derive(Clone, Copy)]
struct MemoSlot {
    key: u64,
    end_pos: u32,
    data_a: u32,
    data_b: u32,
    tag: u8,
}

impl MemoSlot {
    const EMPTY: Self = Self {
        key: 0,
        end_pos: 0,
        data_a: 0,
        data_b: 0,
        tag: TAG_EMPTY,
    };

    #[inline]
    fn from_result(key: u64, res: MemoResult) -> Self {
        match res {
            MemoResult::Fail => Self {
                key,
                end_pos: 0,
                data_a: 0,
                data_b: 0,
                tag: TAG_FAIL,
            },
            MemoResult::MatchEmpty { end_pos } => Self {
                key,
                end_pos,
                data_a: 0,
                data_b: 0,
                tag: TAG_MATCH_EMPTY,
            },
            MemoResult::MatchOne { end_pos, edge } => Self {
                key,
                end_pos,
                data_a: edge.child.0,
                data_b: edge.field.0,
                tag: TAG_MATCH_ONE,
            },
            MemoResult::MatchMany {
                end_pos,
                start,
                len,
            } => Self {
                key,
                end_pos,
                data_a: start,
                data_b: len,
                tag: TAG_MATCH_MANY,
            },
        }
    }

    #[inline]
    fn into_result(self) -> MemoResult {
        match self.tag {
            TAG_FAIL => MemoResult::Fail,
            TAG_MATCH_EMPTY => MemoResult::MatchEmpty {
                end_pos: self.end_pos,
            },
            TAG_MATCH_ONE => MemoResult::MatchOne {
                end_pos: self.end_pos,
                edge: Edge {
                    child: crate::cst::ElementId(self.data_a),
                    field: FieldId(self.data_b),
                },
            },
            TAG_MATCH_MANY => MemoResult::MatchMany {
                end_pos: self.end_pos,
                start: self.data_a,
                len: self.data_b,
            },
            _ => unreachable!("empty memo slot cannot be converted to MemoResult"),
        }
    }
}

struct MemoTable {
    slots: Vec<MemoSlot>,
    len: usize,
}

impl MemoTable {
    fn with_token_hint(token_count: usize) -> Self {
        let cap = (token_count.saturating_mul(4))
            .clamp(64, 1 << 18)
            .next_power_of_two();
        Self {
            slots: vec![MemoSlot::EMPTY; cap],
            len: 0,
        }
    }

    #[inline]
    fn hash_key(key: u64) -> usize {
        let h = (key ^ (key >> 32)).wrapping_mul(0x517cc1b727220a95);
        (h ^ (h >> 32)) as usize
    }

    #[inline]
    fn get(&self, key: u64) -> Option<MemoResult> {
        let mask = self.slots.len() - 1;
        let mut idx = Self::hash_key(key) & mask;
        loop {
            let slot = self.slots[idx];
            if slot.tag == TAG_EMPTY {
                return None;
            }
            if slot.key == key {
                return Some(slot.into_result());
            }
            idx = (idx + 1) & mask;
        }
    }

    #[inline]
    fn insert(&mut self, key: u64, res: MemoResult) {
        if (self.len + 1) * 10 >= self.slots.len() * 7 {
            self.grow();
        }
        let mask = self.slots.len() - 1;
        let mut idx = Self::hash_key(key) & mask;
        loop {
            let slot = &mut self.slots[idx];
            if slot.tag == TAG_EMPTY {
                *slot = MemoSlot::from_result(key, res);
                self.len += 1;
                return;
            }
            if slot.key == key {
                *slot = MemoSlot::from_result(key, res);
                return;
            }
            idx = (idx + 1) & mask;
        }
    }

    fn grow(&mut self) {
        let new_cap = (self.slots.len() * 2).max(64);
        let old_slots = std::mem::replace(&mut self.slots, vec![MemoSlot::EMPTY; new_cap]);
        let mask = new_cap - 1;
        for slot in old_slots {
            if slot.tag == TAG_EMPTY {
                continue;
            }
            let mut idx = Self::hash_key(slot.key) & mask;
            while self.slots[idx].tag != TAG_EMPTY {
                idx = (idx + 1) & mask;
            }
            self.slots[idx] = slot;
        }
    }
}

#[inline]
fn memo_rule_key(rule_id: RuleId, pos: usize) -> Option<u64> {
    let id = rule_id.as_u32();
    if id >= (1 << 23) || pos > u32::MAX as usize {
        return None;
    }
    Some(((id as u64) << 40) | (pos as u64))
}

#[inline]
fn memo_pratt_key(op_id: OpRuleId, min_bp: u8, pos: usize) -> Option<u64> {
    let id = op_id.as_u32();
    if id >= (1 << 23) || pos > u32::MAX as usize {
        return None;
    }
    Some((1u64 << 63) | ((id as u64) << 40) | ((min_bp as u64) << 32) | (pos as u64))
}

struct SavedFurthest {
    pos: usize,
    expected: Vec<u16>,
    rules: Vec<RuleId>,
    nonassoc: Option<(usize, Vec<RuleId>)>,
    nonassoc_reported_at: Option<usize>,
}

struct PackratDriver<'a, 'src> {
    compiled: &'a CompiledGrammar,
    plan: &'a PackratPlan,
    source: &'src str,
    tokens: Vec<Token>,
    non_trivia: Vec<u32>,
    builder: TreeBuilder<'src>,
    pos: usize,
    speculative_depth: usize,
    rule_stack: Vec<RuleId>,
    memo: MemoTable,
    memo_edges: Vec<Edge>,
    furthest_pos: usize,
    furthest_expected: Vec<u16>,
    furthest_rules: Vec<RuleId>,
    furthest_nonassoc: Option<(usize, Vec<RuleId>)>,
    nonassoc_reported_at: Option<usize>,
    recovering: bool,
    max_errors: usize,
    errors: Vec<ParseError>,
}

impl<'a, 'src> PackratDriver<'a, 'src> {
    fn new(
        compiled: &'a CompiledGrammar,
        plan: &'a PackratPlan,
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
        let memo = MemoTable::with_token_hint(non_trivia.len());
        let builder = TreeBuilder::new(source, tokens, trivia_mask);
        Self {
            compiled,
            plan,
            source,
            tokens: tokens_clone,
            non_trivia,
            builder,
            pos: 0,
            speculative_depth: 0,
            rule_stack: Vec::new(),
            memo,
            memo_edges: Vec::new(),
            furthest_pos: 0,
            furthest_expected: Vec::new(),
            furthest_rules: Vec::new(),
            furthest_nonassoc: None,
            nonassoc_reported_at: None,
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
    fn can_use_memo(&self, errors_before: usize) -> bool {
        !self.recovering || self.speculative_depth > 0 || self.errors.len() == errors_before
    }

    #[inline]
    fn apply_memo_hit(&mut self, hit: MemoResult) -> bool {
        match hit {
            MemoResult::Fail => false,
            MemoResult::MatchEmpty { end_pos } => {
                self.pos = end_pos as usize;
                true
            }
            MemoResult::MatchOne { end_pos, edge } => {
                self.pos = end_pos as usize;
                self.builder.push_edge(edge);
                true
            }
            MemoResult::MatchMany {
                end_pos,
                start,
                len,
            } => {
                self.pos = end_pos as usize;
                let s = start as usize;
                let e = s + len as usize;
                for &edge in &self.memo_edges[s..e] {
                    self.builder.push_edge(edge);
                }
                true
            }
        }
    }

    fn store_memo_success(&mut self, key: u64, start_mark: u32) {
        let end_mark = self.builder.mark();
        let end_pos = self.pos as u32;
        let slice = self.builder.pending_slice(start_mark, end_mark);
        let res = match slice.len() {
            0 => MemoResult::MatchEmpty { end_pos },
            1 => MemoResult::MatchOne {
                end_pos,
                edge: slice[0],
            },
            n => {
                let start = self.memo_edges.len() as u32;
                self.memo_edges.extend_from_slice(slice);
                MemoResult::MatchMany {
                    end_pos,
                    start,
                    len: n as u32,
                }
            }
        };
        self.memo.insert(key, res);
    }

    fn record_failure(&mut self, expected_kind: u16) {
        if self.pos > self.furthest_pos {
            self.furthest_pos = self.pos;
            self.furthest_expected.clear();
            self.furthest_expected.push(expected_kind);
            self.furthest_rules.clear();
            self.furthest_rules.extend_from_slice(&self.rule_stack);
        } else if self.pos == self.furthest_pos {
            if !self.furthest_expected.contains(&expected_kind) {
                self.furthest_expected.push(expected_kind);
            }
            if self.furthest_rules.is_empty() && !self.rule_stack.is_empty() {
                self.furthest_rules.extend_from_slice(&self.rule_stack);
            }
        }
    }

    fn record_nonassoc(&mut self, pos: usize) {
        let should_update = match &self.furthest_nonassoc {
            Some((prev_pos, _)) => pos >= *prev_pos,
            None => true,
        };
        if should_update {
            self.furthest_nonassoc = Some((pos, self.rule_stack.clone()));
        }
    }

    fn take_furthest_for_iter(&mut self, iter_pos: usize) -> SavedFurthest {
        let saved = SavedFurthest {
            pos: self.furthest_pos,
            expected: std::mem::take(&mut self.furthest_expected),
            rules: std::mem::take(&mut self.furthest_rules),
            nonassoc: self.furthest_nonassoc.take(),
            nonassoc_reported_at: self.nonassoc_reported_at,
        };
        self.furthest_pos = iter_pos;
        self.nonassoc_reported_at = None;
        saved
    }

    fn restore_or_merge_furthest(&mut self, saved: SavedFurthest) {
        if saved.pos > self.furthest_pos {
            self.furthest_pos = saved.pos;
            self.furthest_expected = saved.expected;
            self.furthest_rules = saved.rules;
        } else if saved.pos == self.furthest_pos {
            for k in saved.expected {
                if !self.furthest_expected.contains(&k) {
                    self.furthest_expected.push(k);
                }
            }
            if self.furthest_rules.is_empty() {
                self.furthest_rules = saved.rules;
            }
        }
        if let Some((sna_pos, sna_rules)) = saved.nonassoc {
            let keep_saved = match &self.furthest_nonassoc {
                Some((cur_pos, _)) => sna_pos > *cur_pos,
                None => true,
            };
            if keep_saved {
                self.furthest_nonassoc = Some((sna_pos, sna_rules));
                self.nonassoc_reported_at = saved.nonassoc_reported_at;
            }
        }
    }

    fn reset_furthest(&mut self, pos: usize) {
        self.furthest_pos = pos;
        self.furthest_expected.clear();
        self.furthest_rules.clear();
        self.furthest_nonassoc = None;
        self.nonassoc_reported_at = None;
    }

    fn make_unexpected_error(&self, pos: usize, rules: &[RuleId]) -> ParseError {
        let (start, end, found) =
            current_error_location(self.source, &self.tokens, &self.non_trivia, pos);
        let message = match &found {
            Some(text) => format!("unexpected token `{text}`"),
            None => "unexpected end of input".to_string(),
        };
        let expected = self
            .furthest_expected
            .iter()
            .map(|&k| format_term_kind(self.compiled, k))
            .collect();
        let effective_rules = if rules.is_empty() {
            rule_names_from_ids(self.compiled, &[self.plan.start])
        } else {
            rule_names_from_ids(self.compiled, rules)
        };
        ParseError {
            code: "E_PARSE_UNEXPECTED",
            message,
            start,
            end,
            found,
            expected,
            rules: effective_rules,
        }
    }

    fn make_trailing_error(&self) -> ParseError {
        let (start, end, found) =
            current_error_location(self.source, &self.tokens, &self.non_trivia, self.pos);
        let message = match &found {
            Some(text) => format!("unexpected trailing token `{text}`"),
            None => "unexpected trailing input".to_string(),
        };
        ParseError {
            code: "E_PARSE_TRAILING",
            message,
            start,
            end,
            found,
            expected: vec!["EOF".to_string()],
            rules: rule_names_from_ids(self.compiled, &[self.plan.start]),
        }
    }

    fn make_nonassoc_error(&self, pos: usize, rules: &[RuleId]) -> ParseError {
        let (start, end, found) =
            current_error_location(self.source, &self.tokens, &self.non_trivia, pos);
        let message = match &found {
            Some(text) => format!("non-associative operator `{text}` cannot be chained"),
            None => "non-associative operator cannot be chained".to_string(),
        };
        let effective_rules = if rules.is_empty() {
            rule_names_from_ids(self.compiled, &[self.plan.start])
        } else {
            rule_names_from_ids(self.compiled, rules)
        };
        ParseError {
            code: "E_PARSE_NONASSOC",
            message,
            start,
            end,
            found,
            expected: Vec::new(),
            rules: effective_rules,
        }
    }

    fn build_strict_error(&self, start_ok: bool) -> ParseError {
        if let Some((na_pos, ref na_rules)) = self.furthest_nonassoc
            && na_pos >= self.furthest_pos
            && na_pos >= self.pos
        {
            return self.make_nonassoc_error(na_pos, na_rules);
        }
        if start_ok && self.furthest_pos <= self.pos {
            return self.make_trailing_error();
        }
        self.make_unexpected_error(self.furthest_pos, &self.furthest_rules)
    }

    fn emit_top_level_error(&mut self, start_ok: bool) {
        if let Some((na_pos, ref na_rules)) = self.furthest_nonassoc
            && na_pos >= self.furthest_pos
            && na_pos >= self.pos
        {
            if self.nonassoc_reported_at != Some(na_pos) {
                let err = self.make_nonassoc_error(na_pos, na_rules);
                self.errors.push(err);
                self.nonassoc_reported_at = Some(na_pos);
            }
            return;
        }
        let err = if start_ok && self.furthest_pos <= self.pos {
            self.make_trailing_error()
        } else {
            self.make_unexpected_error(self.furthest_pos, &self.furthest_rules)
        };
        self.errors.push(err);
    }

    fn emit_furthest_error(&mut self) {
        if let Some((na_pos, ref na_rules)) = self.furthest_nonassoc
            && na_pos >= self.furthest_pos
        {
            if self.nonassoc_reported_at != Some(na_pos) {
                let err = self.make_nonassoc_error(na_pos, na_rules);
                self.errors.push(err);
                self.nonassoc_reported_at = Some(na_pos);
            }
            return;
        }
        let err = self.make_unexpected_error(self.furthest_pos, &self.furthest_rules);
        self.errors.push(err);
    }

    fn call_rule(&mut self, rid: RuleId) -> bool {
        let Some(Some(rule_plan)) = self.plan.rules.get(rid) else {
            return false;
        };

        if let [PackratOp::Pratt(op_id)] = rule_plan.body.as_slice() {
            self.rule_stack.push(rid);
            let ok = self.parse_pratt(*op_id, 0);
            self.rule_stack.pop();
            return ok;
        }

        let start_pos = self.pos;
        let start_mark = self.builder.mark();
        let errors_before = self.errors.len();
        let key_opt = memo_rule_key(rid, start_pos);

        if self.can_use_memo(errors_before)
            && let Some(key) = key_opt
            && let Some(hit) = self.memo.get(key)
        {
            return self.apply_memo_hit(hit);
        }

        self.rule_stack.push(rid);
        let ok = self.exec_ops(&rule_plan.body);
        self.rule_stack.pop();

        if !ok {
            self.pos = start_pos;
            self.builder.truncate_pending(start_mark);
        }

        if self.can_use_memo(errors_before)
            && let Some(key) = key_opt
        {
            if ok {
                self.store_memo_success(key, start_mark);
            } else {
                self.memo.insert(key, MemoResult::Fail);
            }
        }

        ok
    }

    fn expect_term(&mut self, tid: TermId) -> bool {
        let expected_kind = tid.0 as u16;
        if self.peek_kind(0) == expected_kind {
            self.builder
                .push_token(self.non_trivia[self.pos], FieldId::NONE);
            self.pos += 1;
            true
        } else {
            self.record_failure(expected_kind);
            false
        }
    }

    fn exec_ops(&mut self, ops: &[PackratOp]) -> bool {
        let mut open_nodes: Vec<(NodeKindId, u32)> = Vec::new();
        for op in ops {
            match op {
                PackratOp::StartNode(nk) => {
                    open_nodes.push((*nk, self.builder.mark()));
                }
                PackratOp::FinishNode => {
                    if let Some((nk, mark)) = open_nodes.pop() {
                        self.builder.wrap(mark, nk);
                    }
                }
                PackratOp::TagField { field, body } => {
                    let mark = self.builder.mark();
                    if !self.exec_ops(body) {
                        return false;
                    }
                    self.builder.tag_range(mark, self.builder.mark(), *field);
                }
                PackratOp::Expect(tid) => {
                    if !self.expect_term(*tid) {
                        return false;
                    }
                }
                PackratOp::Call(rid) => {
                    if !self.call_rule(*rid) {
                        return false;
                    }
                }
                PackratOp::OrderedChoice(arms) => {
                    if !self.exec_choice(arms) {
                        return false;
                    }
                }
                PackratOp::Optional(body) => {
                    let save_pos = self.pos;
                    let save_mark = self.builder.mark();
                    self.speculative_depth += 1;
                    let ok = self.exec_ops(body);
                    self.speculative_depth -= 1;
                    if !ok {
                        self.pos = save_pos;
                        self.builder.truncate_pending(save_mark);
                    }
                }
                PackratOp::Repeat { min, max, body } => {
                    if !self.exec_repeat(*min, *max, body) {
                        return false;
                    }
                }
                PackratOp::Pratt(op_id) => {
                    let pratt_rule = self.plan.pratt.get(*op_id).map(|p| p.rule);
                    let pushed = match pratt_rule {
                        Some(rid) if self.rule_stack.last().copied() != Some(rid) => {
                            self.rule_stack.push(rid);
                            true
                        }
                        _ => false,
                    };
                    let ok = self.parse_pratt(*op_id, 0);
                    if pushed {
                        self.rule_stack.pop();
                    }
                    if !ok {
                        return false;
                    }
                }
                PackratOp::And(body) => {
                    let save_pos = self.pos;
                    let save_mark = self.builder.mark();
                    let saved_furthest = self.take_furthest_for_iter(save_pos);
                    self.speculative_depth += 1;
                    let ok = self.exec_ops(body);
                    self.speculative_depth -= 1;
                    self.pos = save_pos;
                    self.builder.truncate_pending(save_mark);
                    self.restore_or_merge_furthest(saved_furthest);
                    if !ok {
                        return false;
                    }
                }
                PackratOp::Not(body) => {
                    let save_pos = self.pos;
                    let save_mark = self.builder.mark();
                    let saved_furthest = SavedFurthest {
                        pos: self.furthest_pos,
                        expected: std::mem::take(&mut self.furthest_expected),
                        rules: std::mem::take(&mut self.furthest_rules),
                        nonassoc: self.furthest_nonassoc.take(),
                        nonassoc_reported_at: self.nonassoc_reported_at,
                    };
                    self.speculative_depth += 1;
                    let ok = self.exec_ops(body);
                    self.speculative_depth -= 1;
                    self.pos = save_pos;
                    self.builder.truncate_pending(save_mark);
                    self.furthest_pos = saved_furthest.pos;
                    self.furthest_expected = saved_furthest.expected;
                    self.furthest_rules = saved_furthest.rules;
                    self.furthest_nonassoc = saved_furthest.nonassoc;
                    self.nonassoc_reported_at = saved_furthest.nonassoc_reported_at;
                    if ok {
                        return false;
                    }
                }
                PackratOp::Adjacent => {
                    if self.pos == 0 || self.pos >= self.non_trivia.len() {
                        return false;
                    }
                    let prev_tok = self.tokens[self.non_trivia[self.pos - 1] as usize];
                    let cur_tok = self.tokens[self.non_trivia[self.pos] as usize];
                    if prev_tok.end != cur_tok.start {
                        return false;
                    }
                }
            }
        }
        true
    }

    fn exec_choice(&mut self, arms: &[Vec<PackratOp>]) -> bool {
        let save_pos = self.pos;
        let save_mark = self.builder.mark();
        let len = arms.len();
        for (idx, arm) in arms.iter().enumerate() {
            let is_last = idx + 1 == len;
            if !is_last {
                self.speculative_depth += 1;
            }
            let ok = self.exec_ops(arm);
            if !is_last {
                self.speculative_depth -= 1;
            }
            if ok {
                return true;
            }
            self.pos = save_pos;
            self.builder.truncate_pending(save_mark);
        }
        false
    }

    fn exec_repeat(&mut self, min: u32, max: Option<u32>, body: &[PackratOp]) -> bool {
        let mut count = 0u32;
        while count < min {
            if !self.exec_ops(body) {
                return false;
            }
            count += 1;
        }
        while max.is_none_or(|m| count < m) {
            let iter_pos = self.pos;
            let iter_mark = self.builder.mark();
            let saved_furthest = if self.recovering && self.speculative_depth == 0 {
                Some(self.take_furthest_for_iter(iter_pos))
            } else {
                None
            };

            self.speculative_depth += 1;
            let ok = self.exec_ops(body);
            self.speculative_depth -= 1;

            if ok {
                if let Some(sf) = saved_furthest {
                    self.restore_or_merge_furthest(sf);
                }
                if self.pos == iter_pos {
                    break;
                }
                count += 1;
            } else {
                self.pos = iter_pos;
                self.builder.truncate_pending(iter_mark);

                if let Some(sf) = saved_furthest {
                    if iter_pos < self.non_trivia.len()
                        && self.furthest_pos > iter_pos
                        && self.errors.len() < self.max_errors
                    {
                        self.emit_furthest_error();
                        let skip_end = self.furthest_pos.min(self.non_trivia.len() - 1);
                        let err_mark = self.builder.mark();
                        for i in iter_pos..=skip_end {
                            self.builder.push_token(self.non_trivia[i], FieldId::NONE);
                        }
                        self.builder.wrap(err_mark, NodeKindId(0));
                        self.pos = (self.furthest_pos + 1).min(self.non_trivia.len());
                        self.reset_furthest(self.pos);
                        continue;
                    }
                    self.restore_or_merge_furthest(sf);
                }
                break;
            }
        }
        true
    }

    fn parse_pratt(&mut self, op_id: OpRuleId, min_bp: u8) -> bool {
        let Some(pratt) = self.plan.pratt.get(op_id) else {
            return false;
        };

        let start_pos = self.pos;
        let lhs_mark = self.builder.mark();
        let errors_before = self.errors.len();
        let key_opt = memo_pratt_key(op_id, min_bp, start_pos);

        if self.can_use_memo(errors_before)
            && let Some(key) = key_opt
            && let Some(hit) = self.memo.get(key)
        {
            return self.apply_memo_hit(hit);
        }

        // 1. NUD: prefix arms (tightest -> loosest) BEFORE atoms (declaration order).
        let total_nud = pratt.prefix.len() + pratt.atoms.len();
        let mut nud_idx = 0usize;
        let mut nud_matched = false;

        for p in &pratt.prefix {
            let is_last = nud_idx + 1 == total_nud;
            nud_idx += 1;
            if !is_last {
                self.speculative_depth += 1;
            }
            let head_ok = self.exec_ops(&p.head_ops);
            let matched = if head_ok {
                let op_mark = self.builder.mark();
                if self.parse_pratt(op_id, p.bp) {
                    self.builder
                        .tag_range(op_mark, self.builder.mark(), p.operand_field);
                    self.builder.wrap(lhs_mark, p.node_kind);
                    true
                } else {
                    false
                }
            } else {
                false
            };
            if !is_last {
                self.speculative_depth -= 1;
            }
            if matched {
                nud_matched = true;
                break;
            }
            self.pos = start_pos;
            self.builder.truncate_pending(lhs_mark);
        }

        if !nud_matched {
            for a in &pratt.atoms {
                let is_last = nud_idx + 1 == total_nud;
                nud_idx += 1;
                if !is_last {
                    self.speculative_depth += 1;
                }
                let matched = self.exec_ops(&a.ops);
                if !is_last {
                    self.speculative_depth -= 1;
                }
                if matched {
                    if let Some(nk) = a.variant_node {
                        self.builder.wrap(lhs_mark, nk);
                    }
                    nud_matched = true;
                    break;
                }
                self.pos = start_pos;
                self.builder.truncate_pending(lhs_mark);
            }
        }

        if !nud_matched {
            if self.can_use_memo(errors_before)
                && let Some(key) = key_opt
            {
                self.memo.insert(key, MemoResult::Fail);
            }
            return false;
        }

        // 2. LED loop
        let mut locked_nonassoc: Option<u16> = None;
        let mut saw_nonassoc_recovery = false;

        'led_loop: loop {
            let saved_pos = self.pos;
            let lhs_end = self.builder.mark();
            let speculative_depth_before_led = self.speculative_depth;
            let mut matched_led = false;

            for led in &pratt.led {
                if led.lbp < min_bp {
                    continue;
                }
                self.speculative_depth += 1;

                if !self.exec_ops(&led.op_ops) {
                    self.speculative_depth -= 1;
                    self.pos = saved_pos;
                    self.builder.truncate_pending(lhs_end);
                    continue;
                }

                if led.nonassoc && locked_nonassoc == Some(led.tier_id) {
                    self.record_nonassoc(saved_pos);
                    self.pos = saved_pos;
                    self.builder.truncate_pending(lhs_end);
                    self.speculative_depth -= 1;
                    if self.recovering && speculative_depth_before_led == 0 {
                        if self.errors.len() < self.max_errors
                            && self.nonassoc_reported_at != Some(saved_pos)
                        {
                            let err = self.make_nonassoc_error(saved_pos, &self.rule_stack);
                            self.errors.push(err);
                            self.nonassoc_reported_at = Some(saved_pos);
                        }
                        saw_nonassoc_recovery = true;
                    }
                    break 'led_loop;
                }

                let rest_ok = match led.kind {
                    PrattLedKind::Postfix => true,
                    PrattLedKind::Binary => {
                        let rhs_m = self.builder.mark();
                        if self.parse_pratt(op_id, led.rbp) {
                            self.builder
                                .tag_range(rhs_m, self.builder.mark(), led.rhs_field);
                            true
                        } else {
                            false
                        }
                    }
                    PrattLedKind::Ternary => {
                        let mid_m = self.builder.mark();
                        if self.parse_pratt(op_id, 0) {
                            self.builder
                                .tag_range(mid_m, self.builder.mark(), led.mid_field);
                            if self.exec_ops(&led.second_ops) {
                                let rhs_m = self.builder.mark();
                                if self.parse_pratt(op_id, led.rbp) {
                                    self.builder.tag_range(
                                        rhs_m,
                                        self.builder.mark(),
                                        led.rhs_field,
                                    );
                                    true
                                } else {
                                    false
                                }
                            } else {
                                false
                            }
                        } else {
                            false
                        }
                    }
                };

                self.speculative_depth -= 1;

                if !rest_ok {
                    self.pos = saved_pos;
                    self.builder.truncate_pending(lhs_end);
                    continue;
                }

                self.builder.tag_range(lhs_mark, lhs_end, led.lhs_field);
                self.builder.wrap(lhs_mark, led.node_kind);
                locked_nonassoc = if led.nonassoc {
                    Some(led.tier_id)
                } else {
                    None
                };
                matched_led = true;
                break;
            }

            if !matched_led || self.pos == saved_pos {
                break 'led_loop;
            }
        }

        if !saw_nonassoc_recovery
            && self.can_use_memo(errors_before)
            && let Some(key) = key_opt
        {
            self.store_memo_success(key, lhs_mark);
        }

        true
    }
}

#[cfg(test)]
mod tests {
    use std::time::Instant;

    use crate::arena::Idx;
    use crate::cst::format_sexpr;
    use crate::interpret::{RecoveryOptions, parse, parse_recovering};
    use crate::plan::{CompiledGrammar, EngineKind};
    use crate::span::MemorySourceProvider;

    fn compile(src: &str, engine: EngineKind) -> CompiledGrammar {
        crate::compile_source(
            "test",
            "test.ehwaz",
            src,
            engine,
            &MemorySourceProvider::new(),
        )
        .unwrap_or_else(|(sm, d)| {
            panic!("{engine:?} compile failed:\n{}", d.render_human(&sm, false))
        })
    }

    #[test]
    fn ordered_choice_semantics_and_unbounded_lookahead() {
        // Ordered choice: "a" "b" | "a" matches "a b", whereas "a" | "a" "b" rejects "a b" as trailing.
        let longest_first = compile(
            r#"
            use std.ws.WHITESPACE
            skip WHITESPACE
            start entry = "a" "b" | "a" ;
            "#,
            EngineKind::Packrat,
        );
        assert!(parse(&longest_first, "a b").is_ok());
        assert!(parse(&longest_first, "a").is_ok());

        let shortest_first = compile(
            r#"
            use std.ws.WHITESPACE
            skip WHITESPACE
            start entry = "a" | "a" "b" ;
            "#,
            EngineKind::Packrat,
        );
        assert!(parse(&shortest_first, "a").is_ok());
        let err = parse(&shortest_first, "a b").expect_err("ordered choice must commit to first");
        assert_eq!(err.code, "E_PARSE_TRAILING");

        // Unbounded lookahead: TypeScript-style arrow function `(a, b, c) => a` vs parenthesized tuple `(a, b, c)`.
        let arrow_src = r#"
            use std.ascii.IDENT
            use std.ws.WHITESPACE
            skip WHITESPACE

            start expr = "(" (params:IDENT ("," params:IDENT)*)? ")" "=>" body:expr -> Arrow
                       | "(" (items:expr ("," items:expr)*)? ")" -> Tuple
                       | IDENT -> Var ;
        "#;
        let arrow = compile(arrow_src, EngineKind::Packrat);
        let t_arrow = parse(&arrow, "(a, b, c, d, e, f) => a").expect("arrow parses");
        assert_eq!(
            format_sexpr(&t_arrow, &arrow.hir, &arrow.schema),
            "(ExprArrow \"(\" params=\"a\" \",\" params=\"b\" \",\" params=\"c\" \",\" params=\"d\" \",\" params=\"e\" \",\" params=\"f\" \")\" \"=>\" body=(ExprVar \"a\"))"
        );
        let t_tuple = parse(&arrow, "(a, b, c, d, e, f)").expect("tuple parses");
        assert_eq!(
            format_sexpr(&t_tuple, &arrow.hir, &arrow.schema),
            "(ExprTuple \"(\" items=(ExprVar \"a\") \",\" items=(ExprVar \"b\") \",\" items=(ExprVar \"c\") \",\" items=(ExprVar \"d\") \",\" items=(ExprVar \"e\") \",\" items=(ExprVar \"f\") \")\")"
        );
    }

    #[test]
    fn generic_call_vs_less_than_defers_lhs_tagging_in_pratt() {
        // Generic call `f<A, B>(x)` in tightest postfix tier vs `<` in looser nonassoc tier:
        // On `f < A`, postfix fails after `< A` (no `>`), MUST NOT contaminate `f` with `callee` field!
        let generic_src = r#"
            use std.ascii.IDENT
            use std.ws.WHITESPACE
            skip WHITESPACE

            start expr = IDENT -> Var
                       > postfix
                         callee:expr "<" targs:IDENT ("," targs:IDENT)* ">" "(" args:expr? ")" -> GenericCall
                       > nonassoc
                         lhs:expr "<" rhs:expr -> Lt ;
        "#;
        let packrat = compile(generic_src, EngineKind::Packrat);

        let call = parse(&packrat, "f<A, B>(x)").expect("generic call parses");
        assert_eq!(
            format_sexpr(&call, &packrat.hir, &packrat.schema),
            "(ExprGenericCall callee=(ExprVar \"f\") \"<\" targs=\"A\" \",\" targs=\"B\" \">\" \"(\" args=(ExprVar \"x\") \")\")"
        );

        let lt = parse(&packrat, "f < A").expect("less-than parses cleanly after backtracking");
        assert_eq!(
            format_sexpr(&lt, &packrat.hir, &packrat.schema),
            "(ExprLt lhs=(ExprVar \"f\") \"<\" rhs=(ExprVar \"A\"))"
        );
    }

    #[test]
    fn prefix_tried_before_atom_in_pratt_nud() {
        // C-style cast `prefix "(" ty:IDENT ")" operand:expr` vs parenthesized `atom "(" inner:expr ")"`.
        let cast_src = r#"
            use std.ascii.IDENT
            use std.num.UINT
            use std.ws.WHITESPACE
            skip WHITESPACE

            start expr = UINT -> Int
                       | IDENT -> Var
                       | "(" inner:expr ")" -> Paren
                       > prefix "(" ty:IDENT ")" operand:expr -> Cast
                       > left lhs:expr "+" rhs:expr -> Add ;
        "#;
        let packrat = compile(cast_src, EngineKind::Packrat);

        let cast_tree = parse(&packrat, "(T) x + 1").expect("cast parses");
        assert_eq!(
            format_sexpr(&cast_tree, &packrat.hir, &packrat.schema),
            "(ExprAdd lhs=(ExprCast \"(\" ty=\"T\" \")\" operand=(ExprVar \"x\")) \"+\" rhs=(ExprInt \"1\"))"
        );

        let paren_tree =
            parse(&packrat, "(x) + 1").expect("paren falls back when no operand follows");
        assert_eq!(
            format_sexpr(&paren_tree, &packrat.hir, &packrat.schema),
            "(ExprAdd lhs=(ExprParen \"(\" inner=(ExprVar \"x\") \")\") \"+\" rhs=(ExprInt \"1\"))"
        );
    }

    #[test]
    fn pathological_exponential_grammar_completes_in_linear_time() {
        let path_src = r#"
            use std.ws.WHITESPACE
            skip WHITESPACE
            start entry = a ;
            a = "(" a ")" "x" -> X
              | "(" a ")" "y" -> Y
              | "z" -> Z ;
        "#;
        let packrat = compile(path_src, EngineKind::Packrat);
        let depth = 30usize;
        let mut input = "(".repeat(depth);
        input.push('z');
        input.push_str(&")y".repeat(depth));

        let t0 = Instant::now();
        let tree = parse(&packrat, &input).expect("depth-30 pathological grammar parses");
        let elapsed = t0.elapsed();
        assert!(
            elapsed.as_secs_f64() < 1.0,
            "memoized Packrat took too long: {elapsed:?}"
        );
        let sexpr = format_sexpr(&tree, &packrat.hir, &packrat.schema);
        assert!(sexpr.starts_with("(Entry (AY "));

        // Also ensure parse_recovering stays fast at depth 30 (even with trailing error)
        let mut bad_input = "(".repeat(depth);
        bad_input.push('z');
        bad_input.push_str(&")y".repeat(depth - 1));
        bad_input.push_str(")q");
        let t1 = Instant::now();
        let rep = parse_recovering(&packrat, &bad_input, RecoveryOptions::default());
        assert!(!rep.errors.is_empty());
        assert!(t1.elapsed().as_secs_f64() < 1.0);
    }

    #[test]
    fn full_precedence_parity_with_ll_and_lalr_plus_op_struct_and_recovery() {
        let full_prec = r#"
            use std.ascii.IDENT
            use std.num.UINT
            use std.ws.WHITESPACE
            use std.comment.C_BLOCK

            skip WHITESPACE
            trivia C_BLOCK

            start expr = UINT                               -> Int
                       | IDENT                              -> Var
                       | "(" inner:expr ")"                 -> Paren
                       > postfix
                         callee:expr "(" (args:expr ("," args:expr)*)? ")" -> Call
                       | arr:expr "[" idx:expr "]"          -> Index
                       > right
                         lhs:expr "^" rhs:expr              -> Pow
                       > prefix
                         "-" operand:expr                   -> Neg
                       > left
                         lhs:expr "*" rhs:expr              -> Mul
                       | lhs:expr "/" rhs:expr              -> Div
                       > left
                         lhs:expr "+" rhs:expr              -> Add
                       | lhs:expr "-" rhs:expr              -> Sub
                       > nonassoc
                         lhs:expr "<" rhs:expr              -> Lt
                       | lhs:expr "<=" rhs:expr             -> Le
                       > right
                         cond:expr "?" then_val:expr ":" else_val:expr -> Ternary
        "#;
        let ll = compile(full_prec, EngineKind::Ll);
        let lr = compile(full_prec, EngineKind::Lalr);
        let pk = compile(full_prec, EngineKind::Packrat);

        for input in [
            "2+3*4",
            "2*3+4",
            "2-3-4",
            "2^3^4",
            "-2^2",
            "2^-3",
            "-2^-3^4",
            "(a<b)<c",
            "f()()",
            "f(a,b)[i]",
            "a?b:c?d:e",
            "2^-3*4",
            "a<b?c<d:e<f",
            "f(1+2,g(3))[a?0:1]",
        ] {
            let ll_s = format_sexpr(&parse(&ll, input).unwrap(), &ll.hir, &ll.schema);
            let lr_s = format_sexpr(&parse(&lr, input).unwrap(), &lr.hir, &lr.schema);
            let pk_s = format_sexpr(&parse(&pk, input).unwrap(), &pk.hir, &pk.schema);
            assert_eq!(pk_s, ll_s, "Packrat vs LL mismatch on `{input}`");
            assert_eq!(pk_s, lr_s, "Packrat vs LR mismatch on `{input}`");
        }

        let na1 = parse(&pk, "a<b<c").expect_err("nonassoc must fail");
        assert_eq!(na1.code, "E_PARSE_NONASSOC");
        let na2 = parse(&pk, "a<b<=c").expect_err("nonassoc tier must fail");
        assert_eq!(na2.code, "E_PARSE_NONASSOC");
        let unexp = parse(&pk, "1 + * 2").expect_err("syntax error");
        assert_eq!(unexp.code, "E_PARSE_UNEXPECTED");
        assert_eq!(unexp.found.as_deref(), Some("*"));
        assert!(!unexp.rules.is_empty());

        // OpStruct parity
        let op_struct = r#"
            use std.ws.WHITESPACE
            skip WHITESPACE

            start top = expr -> Expr | "noop" -> Noop ;
            expr = val:INT
                 | "(" inner:expr ")"
                 > left lhs:expr "+" rhs:expr ;
            INT = /[0-9]+/ ;
        "#;
        let ll_op = compile(op_struct, EngineKind::Ll);
        let pk_op = compile(op_struct, EngineKind::Packrat);
        let ll_t = format_sexpr(
            &parse(&ll_op, "1 + (2 + 3)").unwrap(),
            &ll_op.hir,
            &ll_op.schema,
        );
        let pk_t = format_sexpr(
            &parse(&pk_op, "1 + (2 + 3)").unwrap(),
            &pk_op.hir,
            &pk_op.schema,
        );
        assert_eq!(pk_t, ll_t);

        // Repeat & statement recovery + trivia preservation
        let stmt_prec = r#"
            use std.ascii.IDENT
            use std.num.UINT
            use std.ws.WHITESPACE
            use std.comment.C_BLOCK

            skip WHITESPACE
            trivia C_BLOCK

            start program = stmts:stmt*

            stmt = "let" name:IDENT "=" value:expr ";" -> Let
                 | value:expr ";"                     -> Expr

            expr = UINT -> Int | IDENT -> Var
                 > nonassoc lhs:expr "<" rhs:expr -> Lt
        "#;
        let pk_stmt = compile(stmt_prec, EngineKind::Packrat);
        let rep = parse_recovering(
            &pk_stmt,
            "/* c1 */ let x = ; let y = 2; /* c2 */",
            RecoveryOptions::default(),
        );
        assert_eq!(rep.errors.len(), 1, "errors: {:?}", rep.errors);
        let s = format_sexpr(&rep.tree, &pk_stmt.hir, &pk_stmt.schema);
        assert!(s.contains("Error"), "got: {s}");
        assert!(s.contains("StmtLet"), "got: {s}");
        assert!(s.contains("\"y\""), "got: {s}");
        assert_eq!(rep.tree.token_text(0), "/* c1 */");
        assert_eq!(rep.tree.trivia_mask.first().copied(), Some(true));
        assert_eq!(rep.tree.trivia_mask.last().copied(), Some(true));

        // Repeat recovery when outer speculative branch previously moved furthest_pos
        let no_false_recovery = compile(
            r#"
            use std.ws.WHITESPACE
            skip WHITESPACE
            start entry = "(" a* ")" "!" | "(" a* ")" ;
            a = "x" ;
            "#,
            EngineKind::Packrat,
        );
        let r_ok = parse_recovering(&no_false_recovery, "(x)", RecoveryOptions::default());
        assert!(
            r_ok.errors.is_empty(),
            "unexpected errors: {:?}",
            r_ok.errors
        );

        // Lex + parse error recovery and max_errors = 0 / bounded counts in interpret::parse_recovering
        let r0 = parse_recovering(&pk, "🚀 @ # $", RecoveryOptions { max_errors: 0 });
        assert!(r0.errors.is_empty());
        let r2 = parse_recovering(&pk, "🚀 @ # $", RecoveryOptions { max_errors: 2 });
        assert_eq!(r2.errors.len(), 2);
        let r1_mix = parse_recovering(&pk, "1 + 🚀", RecoveryOptions { max_errors: 1 });
        assert_eq!(r1_mix.errors.len(), 1);
        assert_eq!(r1_mix.errors[0].code, "E_LEX_UNEXPECTED");

        // Malformed inputs never panic and always produce Error nodes
        for bad in [
            "",
            "1 + * 2",
            "1 + 🚀",
            "🚀",
            "1 2",
            "(1 + 2",
            ") 1 + 2",
            "1 +",
            "a < b < c",
            "a < b <= c",
            "a ? : b",
            "f(a, , b)",
        ] {
            let rep = parse_recovering(&pk, bad, RecoveryOptions::default());
            assert!(!rep.errors.is_empty(), "expected error for `{bad}`");
            let s = format_sexpr(&rep.tree, &pk.hir, &pk.schema);
            assert!(s.contains("Error"), "expected Error node for `{bad}`: {s}");
        }
    }

    #[test]
    fn memo_table_handles_growth_and_collisions() {
        let mut table = super::MemoTable::with_token_hint(0);
        for i in 0..500u32 {
            let key = super::memo_pratt_key(
                crate::arena::OpRuleId::from_index((i % 7) as usize),
                (i % 13) as u8,
                i as usize,
            )
            .unwrap();
            table.insert(key, super::MemoResult::MatchEmpty { end_pos: i + 1 });
        }
        for i in 0..500u32 {
            let key = super::memo_pratt_key(
                crate::arena::OpRuleId::from_index((i % 7) as usize),
                (i % 13) as u8,
                i as usize,
            )
            .unwrap();
            match table.get(key) {
                Some(super::MemoResult::MatchEmpty { end_pos }) => assert_eq!(end_pos, i + 1),
                _ => panic!("missing memo key for {i}"),
            }
        }
    }
}
