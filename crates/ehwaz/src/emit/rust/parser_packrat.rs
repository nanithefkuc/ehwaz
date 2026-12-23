use std::collections::BTreeMap;
use std::fmt::Write;

use fixedbitset::FixedBitSet;

use crate::arena::{FieldId, Idx, NodeKindId, OpRuleId, RuleId, TermId};
use crate::emit::symbols::{Language, string_literal};
use crate::plan::{CompiledGrammar, PackratOp, PackratPlan, PackratPrattPlan, PrattLedKind};

use super::names::RustNames;

struct PackratFirst1 {
    num_terms: usize,
    rule_nullable: Vec<bool>,
    rule_first1: Vec<FixedBitSet>,
    pratt_nullable: Vec<bool>,
    pratt_first1: Vec<FixedBitSet>,
    rule_follow1: Vec<FixedBitSet>,
    pratt_follow1: Vec<FixedBitSet>,
    start_called: bool,
}

fn union_first_into_follow(dst: &mut FixedBitSet, first: &FixedBitSet) -> bool {
    let mut changed = false;
    for t in first.ones() {
        if t < dst.len() && !dst.contains(t) {
            dst.insert(t);
            changed = true;
        }
    }
    changed
}

fn union_follow_into_follow(dst: &mut FixedBitSet, src: &FixedBitSet) -> bool {
    if dst.is_superset(src) {
        return false;
    }
    dst.union_with(src);
    true
}

fn follow_disjoint_from_first(first: &FixedBitSet, follow: &FixedBitSet) -> bool {
    first.ones().all(|t| !follow.contains(t))
}

impl PackratFirst1 {
    fn compute(compiled: &CompiledGrammar, plan: &PackratPlan) -> Self {
        let num_terms = compiled.lex.terminals.len();
        let follow_bits = num_terms + 1;
        let num_rules = plan.rules.len();
        let num_pratt = plan.pratt.len();

        let mut this = Self {
            num_terms,
            rule_nullable: vec![false; num_rules],
            rule_first1: vec![FixedBitSet::with_capacity(num_terms); num_rules],
            pratt_nullable: vec![false; num_pratt],
            pratt_first1: vec![FixedBitSet::with_capacity(num_terms); num_pratt],
            rule_follow1: vec![FixedBitSet::with_capacity(follow_bits); num_rules],
            pratt_follow1: vec![FixedBitSet::with_capacity(follow_bits); num_pratt],
            start_called: is_rule_called(plan, plan.start),
        };

        loop {
            let mut changed = false;

            for (rid, rule_opt) in plan.rules.iter() {
                let Some(rp) = rule_opt else {
                    continue;
                };
                let (n, f) = this.ops_info(&rp.body);
                let i = rid.index();
                if n != this.rule_nullable[i] || !this.rule_first1[i].is_superset(&f) {
                    this.rule_nullable[i] |= n;
                    this.rule_first1[i].union_with(&f);
                    changed = true;
                }
            }

            for (op_id, pratt) in plan.pratt.iter() {
                let i = op_id.index();
                let mut n = false;
                let mut f = FixedBitSet::with_capacity(num_terms);
                for atom in &pratt.atoms {
                    let (an, af) = this.ops_info(&atom.ops);
                    n |= an;
                    f.union_with(&af);
                }
                for pref in &pratt.prefix {
                    let (hn, hf) = this.ops_info(&pref.head_ops);
                    f.union_with(&hf);
                    if hn {
                        f.union_with(&this.pratt_first1[i]);
                        n |= this.pratt_nullable[i];
                    }
                }
                if n != this.pratt_nullable[i] || !this.pratt_first1[i].is_superset(&f) {
                    this.pratt_nullable[i] |= n;
                    this.pratt_first1[i].union_with(&f);
                    changed = true;
                }
            }

            if !changed {
                break;
            }
        }

        if plan.start.index() < num_rules {
            this.rule_follow1[plan.start.index()].insert(num_terms);
        }

        loop {
            let mut changed = false;

            for (rid, rule_opt) in plan.rules.iter() {
                let Some(rp) = rule_opt else {
                    continue;
                };
                let exit_follow = this.rule_follow1[rid.index()].clone();
                changed |= this.propagate_follow_ops(&rp.body, &exit_follow);
            }

            for (op_id, pratt) in plan.pratt.iter() {
                let i = op_id.index();
                let mut pratt_exit = this.pratt_follow1[i].clone();
                for led in &pratt.led {
                    let (_, lf) = this.ops_info(&led.op_ops);
                    union_first_into_follow(&mut pratt_exit, &lf);
                }
                changed |= union_follow_into_follow(&mut this.pratt_follow1[i], &pratt_exit);

                let mut self_start_follow = FixedBitSet::with_capacity(follow_bits);
                union_first_into_follow(&mut self_start_follow, &this.pratt_first1[i]);
                if this.pratt_nullable[i] {
                    self_start_follow.union_with(&pratt_exit);
                }

                for atom in &pratt.atoms {
                    changed |= this.propagate_follow_ops(&atom.ops, &pratt_exit);
                }
                for pref in &pratt.prefix {
                    changed |= this.propagate_follow_ops(&pref.head_ops, &self_start_follow);
                }
                for led in &pratt.led {
                    match led.kind {
                        PrattLedKind::Postfix => {
                            changed |= this.propagate_follow_ops(&led.op_ops, &pratt_exit);
                        }
                        PrattLedKind::Binary => {
                            changed |= this.propagate_follow_ops(&led.op_ops, &self_start_follow);
                        }
                        PrattLedKind::Ternary => {
                            changed |= this.propagate_follow_ops(&led.op_ops, &self_start_follow);
                            let (sn, sf) = this.ops_info(&led.second_ops);
                            let mut mid_follow = FixedBitSet::with_capacity(follow_bits);
                            union_first_into_follow(&mut mid_follow, &sf);
                            if sn {
                                mid_follow.union_with(&self_start_follow);
                            }
                            changed |=
                                union_follow_into_follow(&mut this.pratt_follow1[i], &mid_follow);
                            changed |=
                                this.propagate_follow_ops(&led.second_ops, &self_start_follow);
                        }
                    }
                }
            }

            if !changed {
                break;
            }
        }

        this
    }

    fn propagate_follow_ops(&mut self, ops: &[PackratOp], exit_follow: &FixedBitSet) -> bool {
        let mut changed = false;
        let mut cur_follow = exit_follow.clone();
        for op in ops.iter().rev() {
            match op {
                PackratOp::Call(rid) => {
                    let i = rid.index();
                    if i < self.rule_follow1.len() {
                        changed |= union_follow_into_follow(&mut self.rule_follow1[i], &cur_follow);
                    }
                }
                PackratOp::Pratt(op_id) => {
                    let i = op_id.index();
                    if i < self.pratt_follow1.len() {
                        changed |=
                            union_follow_into_follow(&mut self.pratt_follow1[i], &cur_follow);
                    }
                }
                PackratOp::TagField { body, .. }
                | PackratOp::Optional(body)
                | PackratOp::And(body)
                | PackratOp::Not(body) => {
                    changed |= self.propagate_follow_ops(body, &cur_follow);
                }
                PackratOp::OrderedChoice(arms) => {
                    for arm in arms {
                        changed |= self.propagate_follow_ops(arm, &cur_follow);
                    }
                }
                PackratOp::Repeat { max, body, .. } => {
                    let mut body_follow = cur_follow.clone();
                    if max.is_none_or(|m| m > 1) {
                        let (_, bf) = self.ops_info(body);
                        union_first_into_follow(&mut body_follow, &bf);
                    }
                    changed |= self.propagate_follow_ops(body, &body_follow);
                }
                PackratOp::StartNode(_)
                | PackratOp::FinishNode
                | PackratOp::Expect(_)
                | PackratOp::Adjacent => {}
            }

            let (on, of) = self.op_info(op);
            if on {
                union_first_into_follow(&mut cur_follow, &of);
            } else {
                cur_follow.clear();
                union_first_into_follow(&mut cur_follow, &of);
            }
        }
        changed
    }

    fn ops_info(&self, ops: &[PackratOp]) -> (bool, FixedBitSet) {
        let mut all_null = true;
        let mut first = FixedBitSet::with_capacity(self.num_terms);
        for op in ops {
            let (on, of) = self.op_info(op);
            if all_null {
                first.union_with(&of);
            }
            all_null &= on;
            if !all_null {
                break;
            }
        }
        (all_null, first)
    }

    fn op_info(&self, op: &PackratOp) -> (bool, FixedBitSet) {
        match op {
            PackratOp::StartNode(_)
            | PackratOp::FinishNode
            | PackratOp::And(_)
            | PackratOp::Not(_)
            | PackratOp::Adjacent => (true, FixedBitSet::with_capacity(self.num_terms)),
            PackratOp::TagField { body, .. } => self.ops_info(body),
            PackratOp::Expect(tid) => {
                let mut bs = FixedBitSet::with_capacity(self.num_terms);
                if tid.index() < self.num_terms {
                    bs.insert(tid.index());
                }
                (false, bs)
            }
            PackratOp::Call(rid) => {
                let i = rid.index();
                (
                    self.rule_nullable.get(i).copied().unwrap_or(false),
                    self.rule_first1
                        .get(i)
                        .cloned()
                        .unwrap_or_else(|| FixedBitSet::with_capacity(self.num_terms)),
                )
            }
            PackratOp::OrderedChoice(arms) => {
                let mut any_null = false;
                let mut first = FixedBitSet::with_capacity(self.num_terms);
                for arm in arms {
                    let (an, af) = self.ops_info(arm);
                    any_null |= an;
                    first.union_with(&af);
                }
                (any_null, first)
            }
            PackratOp::Optional(body) => {
                let (_, bf) = self.ops_info(body);
                (true, bf)
            }
            PackratOp::Repeat { min, body, .. } => {
                let (bn, bf) = self.ops_info(body);
                (*min == 0 || bn, bf)
            }
            PackratOp::Pratt(op_id) => {
                let i = op_id.index();
                (
                    self.pratt_nullable.get(i).copied().unwrap_or(false),
                    self.pratt_first1
                        .get(i)
                        .cloned()
                        .unwrap_or_else(|| FixedBitSet::with_capacity(self.num_terms)),
                )
            }
        }
    }
}

struct PackratMemoPlan {
    rule_memo: Vec<bool>,
    pratt_memo: Vec<bool>,
    any_memo: bool,
}

fn single_expect_op(ops: &[PackratOp]) -> Option<(TermId, Option<FieldId>)> {
    match ops {
        [PackratOp::Expect(tid)] => Some((*tid, None)),
        [PackratOp::TagField { field, body }] => match body.as_slice() {
            [PackratOp::Expect(tid)] => Some((*tid, (!field.is_none()).then_some(*field))),
            _ => None,
        },
        _ => None,
    }
}

fn is_single_wrapped_node(body: &[PackratOp]) -> bool {
    if body.len() < 2 || !matches!(body.first(), Some(PackratOp::StartNode(_))) {
        return false;
    }
    let mut depth = 0i32;
    for (i, op) in body.iter().enumerate() {
        match op {
            PackratOp::StartNode(_) => depth += 1,
            PackratOp::FinishNode => {
                depth -= 1;
                if depth == 0 {
                    return i + 1 == body.len();
                }
                if depth < 0 {
                    return false;
                }
            }
            _ => {}
        }
    }
    false
}

fn seed_targets_in_ops(ops: &[PackratOp], rule_seeds: &mut [bool], pratt_seeds: &mut [bool]) {
    for op in ops {
        match op {
            PackratOp::Call(rid) => {
                if let Some(slot) = rule_seeds.get_mut(rid.index()) {
                    *slot = true;
                }
            }
            PackratOp::Pratt(op_id) => {
                if let Some(slot) = pratt_seeds.get_mut(op_id.index()) {
                    *slot = true;
                }
            }
            PackratOp::TagField { body, .. }
            | PackratOp::Optional(body)
            | PackratOp::Repeat { body, .. }
            | PackratOp::And(body)
            | PackratOp::Not(body) => {
                seed_targets_in_ops(body, rule_seeds, pratt_seeds);
            }
            PackratOp::OrderedChoice(arms) => {
                for arm in arms {
                    seed_targets_in_ops(arm, rule_seeds, pratt_seeds);
                }
            }
            PackratOp::StartNode(_)
            | PackratOp::FinishNode
            | PackratOp::Expect(_)
            | PackratOp::Adjacent => {}
        }
    }
}

fn scan_backtrack_sites(
    ops: &[PackratOp],
    exit_follow: &FixedBitSet,
    first1: &PackratFirst1,
    enclosing_rule: Option<RuleId>,
    enclosing_pratt: Option<OpRuleId>,
    rule_seeds: &mut [bool],
    pratt_seeds: &mut [bool],
) {
    let mut after_follows: Vec<FixedBitSet> =
        vec![FixedBitSet::with_capacity(exit_follow.len()); ops.len()];
    let mut cur_follow = exit_follow.clone();
    let mut tail_nullable = true;
    let mut tail_nulls = vec![false; ops.len()];
    for i in (0..ops.len()).rev() {
        after_follows[i] = cur_follow.clone();
        tail_nulls[i] = tail_nullable;
        let (on, of) = first1.op_info(&ops[i]);
        if on {
            union_first_into_follow(&mut cur_follow, &of);
        } else {
            cur_follow.clear();
            union_first_into_follow(&mut cur_follow, &of);
            tail_nullable = false;
        }
    }

    for (i, op) in ops.iter().enumerate() {
        match op {
            PackratOp::TagField { body, .. } => {
                scan_backtrack_sites(
                    body,
                    &after_follows[i],
                    first1,
                    enclosing_rule,
                    enclosing_pratt,
                    rule_seeds,
                    pratt_seeds,
                );
            }
            PackratOp::OrderedChoice(arms) => {
                if arms.len() >= 2 {
                    let arm_infos: Vec<(bool, FixedBitSet)> =
                        arms.iter().map(|arm| first1.ops_info(arm)).collect();
                    let can_dispatch = first1.num_terms > 0
                        && arm_infos
                            .iter()
                            .all(|(null, f)| !null && f.count_ones(..) > 0);
                    if can_dispatch {
                        let firsts: Vec<FixedBitSet> =
                            arm_infos.into_iter().map(|(_, f)| f).collect();
                        let (groups, _) = group_arms_by_first1(&firsts, first1.num_terms);
                        for arm_list in groups.keys() {
                            if arm_list.len() >= 2 {
                                for &ai in arm_list {
                                    seed_targets_in_ops(&arms[ai], rule_seeds, pratt_seeds);
                                }
                            }
                        }
                    } else {
                        for arm in arms {
                            seed_targets_in_ops(arm, rule_seeds, pratt_seeds);
                        }
                    }
                }
                for arm in arms {
                    scan_backtrack_sites(
                        arm,
                        &after_follows[i],
                        first1,
                        enclosing_rule,
                        enclosing_pratt,
                        rule_seeds,
                        pratt_seeds,
                    );
                }
            }
            PackratOp::Optional(body) => {
                let (b_null, b_first) = first1.ops_info(body);
                if b_null || !follow_disjoint_from_first(&b_first, &after_follows[i]) {
                    seed_targets_in_ops(body, rule_seeds, pratt_seeds);
                    seed_targets_in_ops(&ops[i + 1..], rule_seeds, pratt_seeds);
                    if tail_nulls[i] {
                        if let Some(rid) = enclosing_rule {
                            rule_seeds[rid.index()] = true;
                        }
                        if let Some(op_id) = enclosing_pratt {
                            pratt_seeds[op_id.index()] = true;
                        }
                    }
                }
                scan_backtrack_sites(
                    body,
                    &after_follows[i],
                    first1,
                    enclosing_rule,
                    enclosing_pratt,
                    rule_seeds,
                    pratt_seeds,
                );
            }
            PackratOp::Repeat { min, max, body } => {
                if max.is_none_or(|m| m > *min) {
                    let (b_null, b_first) = first1.ops_info(body);
                    if b_null || !follow_disjoint_from_first(&b_first, &after_follows[i]) {
                        seed_targets_in_ops(body, rule_seeds, pratt_seeds);
                        seed_targets_in_ops(&ops[i + 1..], rule_seeds, pratt_seeds);
                        if tail_nulls[i] {
                            if let Some(rid) = enclosing_rule {
                                rule_seeds[rid.index()] = true;
                            }
                            if let Some(op_id) = enclosing_pratt {
                                pratt_seeds[op_id.index()] = true;
                            }
                        }
                    }
                }
                let mut body_follow = after_follows[i].clone();
                if max.is_none_or(|m| m > 1) {
                    let (_, bf) = first1.ops_info(body);
                    union_first_into_follow(&mut body_follow, &bf);
                }
                scan_backtrack_sites(
                    body,
                    &body_follow,
                    first1,
                    enclosing_rule,
                    enclosing_pratt,
                    rule_seeds,
                    pratt_seeds,
                );
            }
            PackratOp::And(body) | PackratOp::Not(body) => {
                seed_targets_in_ops(body, rule_seeds, pratt_seeds);
                seed_targets_in_ops(&ops[i + 1..], rule_seeds, pratt_seeds);
                scan_backtrack_sites(
                    body,
                    &after_follows[i],
                    first1,
                    enclosing_rule,
                    enclosing_pratt,
                    rule_seeds,
                    pratt_seeds,
                );
            }
            PackratOp::StartNode(_)
            | PackratOp::FinishNode
            | PackratOp::Expect(_)
            | PackratOp::Call(_)
            | PackratOp::Pratt(_)
            | PackratOp::Adjacent => {}
        }
    }
}

fn ops_are_fixed_length(ops: &[PackratOp]) -> bool {
    ops.iter().all(|op| match op {
        PackratOp::StartNode(_)
        | PackratOp::FinishNode
        | PackratOp::Expect(_)
        | PackratOp::And(_)
        | PackratOp::Not(_)
        | PackratOp::Adjacent => true,
        PackratOp::TagField { body, .. } => ops_are_fixed_length(body),
        PackratOp::Call(_)
        | PackratOp::OrderedChoice(_)
        | PackratOp::Optional(_)
        | PackratOp::Repeat { .. }
        | PackratOp::Pratt(_) => false,
    })
}

fn collect_rule_call_sites(
    ops: &[PackratOp],
    caller: Option<RuleId>,
    fixed_offset_ok: bool,
    in_repeat: bool,
    call_count: &mut [usize],
    sole_fixed_caller: &mut [Option<RuleId>],
) {
    let mut cur_fixed = fixed_offset_ok;
    for op in ops {
        match op {
            PackratOp::StartNode(_)
            | PackratOp::FinishNode
            | PackratOp::Expect(_)
            | PackratOp::Adjacent => {}
            PackratOp::And(body) | PackratOp::Not(body) => {
                collect_rule_call_sites(
                    body,
                    caller,
                    cur_fixed,
                    in_repeat,
                    call_count,
                    sole_fixed_caller,
                );
            }
            PackratOp::TagField { body, .. } => {
                collect_rule_call_sites(
                    body,
                    caller,
                    cur_fixed,
                    in_repeat,
                    call_count,
                    sole_fixed_caller,
                );
                cur_fixed &= ops_are_fixed_length(body);
            }
            PackratOp::Call(target) => {
                let ti = target.index();
                if ti < call_count.len() {
                    call_count[ti] += 1;
                    if call_count[ti] == 1
                        && cur_fixed
                        && !in_repeat
                        && let Some(c) = caller
                        && c != *target
                    {
                        sole_fixed_caller[ti] = Some(c);
                    } else {
                        sole_fixed_caller[ti] = None;
                    }
                }
                cur_fixed = false;
            }
            PackratOp::OrderedChoice(arms) => {
                for arm in arms {
                    collect_rule_call_sites(
                        arm,
                        caller,
                        cur_fixed,
                        in_repeat,
                        call_count,
                        sole_fixed_caller,
                    );
                }
                cur_fixed = false;
            }
            PackratOp::Optional(body) => {
                collect_rule_call_sites(
                    body,
                    caller,
                    cur_fixed,
                    in_repeat,
                    call_count,
                    sole_fixed_caller,
                );
                cur_fixed = false;
            }
            PackratOp::Repeat { body, .. } => {
                collect_rule_call_sites(body, caller, false, true, call_count, sole_fixed_caller);
                cur_fixed = false;
            }
            PackratOp::Pratt(_) => {
                cur_fixed = false;
            }
        }
    }
}

impl PackratMemoPlan {
    fn compute(plan: &PackratPlan, first1: &PackratFirst1) -> Self {
        let num_rules = plan.rules.len();
        let num_pratt = plan.pratt.len();
        let follow_bits = first1.num_terms + 1;
        let mut rule_memo = vec![false; num_rules];
        let mut pratt_memo = vec![false; num_pratt];

        for (rid, rule_opt) in plan.rules.iter() {
            let Some(rp) = rule_opt else {
                continue;
            };
            scan_backtrack_sites(
                &rp.body,
                &first1.rule_follow1[rid.index()],
                first1,
                Some(rid),
                None,
                &mut rule_memo,
                &mut pratt_memo,
            );
        }

        for (op_id, pratt) in plan.pratt.iter() {
            let i = op_id.index();
            let pratt_exit = &first1.pratt_follow1[i];
            let mut self_start_follow = FixedBitSet::with_capacity(follow_bits);
            union_first_into_follow(&mut self_start_follow, &first1.pratt_first1[i]);
            if first1.pratt_nullable[i] {
                self_start_follow.union_with(pratt_exit);
            }

            // NUD overlap check
            let total_nud = pratt.prefix.len() + pratt.atoms.len();
            if total_nud >= 2 {
                let mut nud_infos = Vec::with_capacity(total_nud);
                for p in &pratt.prefix {
                    nud_infos.push(first1.ops_info(&p.head_ops));
                }
                for a in &pratt.atoms {
                    nud_infos.push(first1.ops_info(&a.ops));
                }
                let can_dispatch_nud = first1.num_terms > 0
                    && nud_infos.iter().all(|(n, f)| !n && f.count_ones(..) > 0);
                let mut seed_nud_arm = |arm_idx: usize| {
                    if arm_idx < pratt.prefix.len() {
                        seed_targets_in_ops(
                            &pratt.prefix[arm_idx].head_ops,
                            &mut rule_memo,
                            &mut pratt_memo,
                        );
                        pratt_memo[i] = true;
                    } else {
                        seed_targets_in_ops(
                            &pratt.atoms[arm_idx - pratt.prefix.len()].ops,
                            &mut rule_memo,
                            &mut pratt_memo,
                        );
                    }
                };
                if can_dispatch_nud {
                    let firsts: Vec<FixedBitSet> = nud_infos.into_iter().map(|(_, f)| f).collect();
                    let (groups, _) = group_arms_by_first1(&firsts, first1.num_terms);
                    for arm_list in groups.keys() {
                        if arm_list.len() >= 2 {
                            for &ai in arm_list {
                                seed_nud_arm(ai);
                            }
                        }
                    }
                } else {
                    for ai in 0..total_nud {
                        seed_nud_arm(ai);
                    }
                }
            }

            // LED backtrack check: any Binary/Ternary led, multi-op Postfix led,
            // overlapping LED FIRST_1, or undispatched LED can roll back and re-enter
            // `parse_pratt_i` on valid or invalid inputs.
            if !pratt.led.is_empty() {
                let led_infos: Vec<(bool, FixedBitSet)> = pratt
                    .led
                    .iter()
                    .map(|l| first1.ops_info(&l.op_ops))
                    .collect();
                let can_dispatch_led = first1.num_terms > 0
                    && led_infos.iter().all(|(n, f)| !n && f.count_ones(..) > 0);
                let led_overlap = if can_dispatch_led {
                    let firsts: Vec<FixedBitSet> = led_infos.into_iter().map(|(_, f)| f).collect();
                    let (groups, _) = group_arms_by_first1(&firsts, first1.num_terms);
                    groups.keys().any(|list| list.len() >= 2)
                } else {
                    true
                };
                let has_backtracking_led = led_overlap
                    || pratt.led.iter().any(|l| {
                        !matches!(l.kind, PrattLedKind::Postfix)
                            || single_expect_op(&l.op_ops).is_none()
                    });
                if has_backtracking_led {
                    pratt_memo[i] = true;
                    for led in &pratt.led {
                        seed_targets_in_ops(&led.op_ops, &mut rule_memo, &mut pratt_memo);
                        seed_targets_in_ops(&led.second_ops, &mut rule_memo, &mut pratt_memo);
                    }
                }
            }

            // Scan nested constructs inside atoms/prefix/led
            for atom in &pratt.atoms {
                scan_backtrack_sites(
                    &atom.ops,
                    pratt_exit,
                    first1,
                    None,
                    Some(op_id),
                    &mut rule_memo,
                    &mut pratt_memo,
                );
            }
            for pref in &pratt.prefix {
                scan_backtrack_sites(
                    &pref.head_ops,
                    &self_start_follow,
                    first1,
                    None,
                    Some(op_id),
                    &mut rule_memo,
                    &mut pratt_memo,
                );
            }
            for led in &pratt.led {
                match led.kind {
                    PrattLedKind::Postfix => {
                        scan_backtrack_sites(
                            &led.op_ops,
                            pratt_exit,
                            first1,
                            None,
                            Some(op_id),
                            &mut rule_memo,
                            &mut pratt_memo,
                        );
                    }
                    PrattLedKind::Binary => {
                        scan_backtrack_sites(
                            &led.op_ops,
                            &self_start_follow,
                            first1,
                            None,
                            Some(op_id),
                            &mut rule_memo,
                            &mut pratt_memo,
                        );
                    }
                    PrattLedKind::Ternary => {
                        scan_backtrack_sites(
                            &led.op_ops,
                            &self_start_follow,
                            first1,
                            None,
                            Some(op_id),
                            &mut rule_memo,
                            &mut pratt_memo,
                        );
                        scan_backtrack_sites(
                            &led.second_ops,
                            &self_start_follow,
                            first1,
                            None,
                            Some(op_id),
                            &mut rule_memo,
                            &mut pratt_memo,
                        );
                    }
                }
            }
        }

        // Transitive closure: any rule or Pratt reachable from a backtrack-reentrant
        // target is itself reachable during backtracking.
        loop {
            let mut changed = false;
            for (rid, rule_opt) in plan.rules.iter() {
                if !rule_memo[rid.index()] {
                    continue;
                }
                let Some(rp) = rule_opt else {
                    continue;
                };
                let mut r_tmp = rule_memo.clone();
                let mut p_tmp = pratt_memo.clone();
                seed_targets_in_ops(&rp.body, &mut r_tmp, &mut p_tmp);
                if r_tmp != rule_memo || p_tmp != pratt_memo {
                    rule_memo = r_tmp;
                    pratt_memo = p_tmp;
                    changed = true;
                }
            }
            for (op_id, pratt) in plan.pratt.iter() {
                if !pratt_memo[op_id.index()] {
                    continue;
                }
                let mut r_tmp = rule_memo.clone();
                let mut p_tmp = pratt_memo.clone();
                for atom in &pratt.atoms {
                    seed_targets_in_ops(&atom.ops, &mut r_tmp, &mut p_tmp);
                }
                for pref in &pratt.prefix {
                    seed_targets_in_ops(&pref.head_ops, &mut r_tmp, &mut p_tmp);
                }
                for led in &pratt.led {
                    seed_targets_in_ops(&led.op_ops, &mut r_tmp, &mut p_tmp);
                    seed_targets_in_ops(&led.second_ops, &mut r_tmp, &mut p_tmp);
                }
                if r_tmp != rule_memo || p_tmp != pratt_memo {
                    rule_memo = r_tmp;
                    pratt_memo = p_tmp;
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }

        // Top-level start rule cannot be re-entered if nothing calls it.
        if !first1.start_called && plan.start.index() < num_rules {
            rule_memo[plan.start.index()] = false;
        }

        // Bare-Pratt wrapper rules (`[PackratOp::Pratt(op_id)]`) delegate straight to
        // `parse_pratt_{op_idx}(0)` which carries its own memoization.
        for (rid, rule_opt) in plan.rules.iter() {
            if let Some(rp) = rule_opt
                && matches!(rp.body.as_slice(), [PackratOp::Pratt(_)])
            {
                rule_memo[rid.index()] = false;
            }
        }

        // Single-caller fixed-offset dominator pruning: if a rule `r` is only ever called
        // from a single static call site at a fixed token offset inside a memoized normal
        // rule `caller` (and not inside a Repeat), `caller`'s memo entry uniquely dominates
        // every invocation of `r`.
        let mut call_count = vec![0usize; num_rules];
        let mut sole_fixed_caller = vec![None; num_rules];
        if plan.start.index() < num_rules {
            call_count[plan.start.index()] += 1;
        }
        for (rid, rule_opt) in plan.rules.iter() {
            if let Some(rp) = rule_opt {
                collect_rule_call_sites(
                    &rp.body,
                    Some(rid),
                    true,
                    false,
                    &mut call_count,
                    &mut sole_fixed_caller,
                );
            }
        }
        for (_, pratt) in plan.pratt.iter() {
            for atom in &pratt.atoms {
                collect_rule_call_sites(
                    &atom.ops,
                    None,
                    false,
                    false,
                    &mut call_count,
                    &mut sole_fixed_caller,
                );
            }
            for pref in &pratt.prefix {
                collect_rule_call_sites(
                    &pref.head_ops,
                    None,
                    false,
                    false,
                    &mut call_count,
                    &mut sole_fixed_caller,
                );
            }
            for led in &pratt.led {
                collect_rule_call_sites(
                    &led.op_ops,
                    None,
                    false,
                    true,
                    &mut call_count,
                    &mut sole_fixed_caller,
                );
                collect_rule_call_sites(
                    &led.second_ops,
                    None,
                    false,
                    true,
                    &mut call_count,
                    &mut sole_fixed_caller,
                );
            }
        }

        let mut pinned = vec![false; num_rules];
        for r in 0..num_rules {
            if rule_memo[r]
                && !pinned[r]
                && call_count[r] == 1
                && let Some(caller) = sole_fixed_caller[r]
                && rule_memo[caller.index()]
            {
                rule_memo[r] = false;
                pinned[caller.index()] = true;
            }
        }

        let any_memo = rule_memo.iter().any(|&b| b) || pratt_memo.iter().any(|&b| b);
        Self {
            rule_memo,
            pratt_memo,
            any_memo,
        }
    }
}

fn ops_call_rule(ops: &[PackratOp], target: RuleId) -> bool {
    ops.iter().any(|op| match op {
        PackratOp::Call(rid) => *rid == target,
        PackratOp::TagField { body, .. }
        | PackratOp::Optional(body)
        | PackratOp::Repeat { body, .. }
        | PackratOp::And(body)
        | PackratOp::Not(body) => ops_call_rule(body, target),
        PackratOp::OrderedChoice(arms) => arms.iter().any(|arm| ops_call_rule(arm, target)),
        PackratOp::StartNode(_)
        | PackratOp::FinishNode
        | PackratOp::Expect(_)
        | PackratOp::Pratt(_)
        | PackratOp::Adjacent => false,
    })
}

fn is_rule_called(plan: &PackratPlan, target: RuleId) -> bool {
    for (_, rp) in plan.rules.iter() {
        if let Some(rp) = rp
            && ops_call_rule(&rp.body, target)
        {
            return true;
        }
    }
    for (_, pratt) in plan.pratt.iter() {
        if pratt.atoms.iter().any(|a| ops_call_rule(&a.ops, target))
            || pratt
                .prefix
                .iter()
                .any(|p| ops_call_rule(&p.head_ops, target))
            || pratt
                .led
                .iter()
                .any(|l| ops_call_rule(&l.op_ops, target) || ops_call_rule(&l.second_ops, target))
        {
            return true;
        }
    }
    false
}

fn group_arms_by_first1(
    arm_firsts: &[FixedBitSet],
    num_terms: usize,
) -> (BTreeMap<Vec<usize>, Vec<u16>>, Vec<u16>) {
    let mut by_tok: Vec<Vec<usize>> = vec![Vec::new(); num_terms];
    let mut all_expected = Vec::new();
    let mut seen_exp = vec![false; num_terms];
    for (idx, first) in arm_firsts.iter().enumerate() {
        for t in first.ones() {
            if t < num_terms {
                by_tok[t].push(idx);
                if !seen_exp[t] {
                    seen_exp[t] = true;
                    all_expected.push(t as u16);
                }
            }
        }
    }
    let mut groups: BTreeMap<Vec<usize>, Vec<u16>> = BTreeMap::new();
    for (t, list) in by_tok.into_iter().enumerate() {
        if !list.is_empty() {
            groups.entry(list).or_default().push(t as u16);
        }
    }
    (groups, all_expected)
}

fn format_tok_pattern(names: &RustNames, toks: &[u16]) -> String {
    let mut out = String::new();
    for (i, &t) in toks.iter().enumerate() {
        if i > 0 {
            out.push_str(" | ");
        }
        let var = &names.token_variants[t as usize];
        let _ = write!(out, "TokenKind::{var}");
    }
    out
}

fn format_u16_slice_literal(toks: &[u16]) -> String {
    let mut out = String::from("&[");
    for (i, &t) in toks.iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        let _ = write!(out, "{t}u16");
    }
    out.push(']');
    out
}

pub(super) fn emit_packrat_parser(
    out: &mut String,
    compiled: &CompiledGrammar,
    plan: &PackratPlan,
    names: &RustNames,
) {
    let first1 = PackratFirst1::compute(compiled, plan);
    let memo_plan = PackratMemoPlan::compute(plan, &first1);
    let any_memo = memo_plan.any_memo;
    let eof_var = &names.eof_variant;
    let err_nk = &names.node_kind_variants[0];
    let none_fld = &names.field_none_variant;
    let has_trivia = !compiled.hir.trivia_terms.is_empty();
    let start_idx = plan.start.index();
    let start_rule_u32 = plan.start.as_u32();

    writeln!(
        out,
        "#[allow(dead_code)]
pub fn parse<'src>(source: &'src str) -> Result<Parsed<'src>, ParseError> {{
    packrat_rt::parse_impl(source)
}}

#[allow(dead_code)]
pub fn parse_recovering<'src>(
    source: &'src str,
    options: RecoveryOptions,
) -> ParseReport<'src> {{
    packrat_rt::parse_recovering_impl(source, options)
}}

#[allow(dead_code, unused_labels)]
mod packrat_rt {{
    use super::*;"
    )
    .ok();

    write!(out, "    const PACKRAT_RULE_NAMES: &[&str] = &[").ok();
    for (i, rule) in compiled.hir.rules.values().iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        out.push_str(&string_literal(Language::Rust, &rule.name));
    }
    writeln!(out, "];").ok();
    writeln!(out, "    const HAS_TRIVIA: bool = {has_trivia};").ok();

    if any_memo {
        writeln!(
            out,
            "    const MEMO_POS_BITS: u32 = 29;
    const MEMO_POS_MASK: u32 = (1 << MEMO_POS_BITS) - 1;
    const TAG_EMPTY: u32 = 0;
    const TAG_FAIL: u32 = 1 << MEMO_POS_BITS;
    const TAG_MATCH_EMPTY: u32 = 2 << MEMO_POS_BITS;
    const TAG_MATCH_ONE_NONE: u32 = 3 << MEMO_POS_BITS;
    const TAG_MATCH_SPAN: u32 = 4 << MEMO_POS_BITS;

    #[derive(Clone, Copy)]
    enum MemoResult {{
        Fail,
        MatchEmpty {{ end_pos: u32 }},
        MatchOneNone {{ end_pos: u32, child: ElementId }},
        MatchSpan {{ end_pos: u32, span_idx: u32 }},
    }}

    #[derive(Clone, Copy)]
    struct MemoSlot {{
        key: u64,
        tag_and_pos: u32,
        data: u32,
    }}

    impl MemoSlot {{
        const EMPTY: Self = Self {{
            key: 0,
            tag_and_pos: TAG_EMPTY,
            data: 0,
        }};

        #[inline]
        fn from_result(key: u64, res: MemoResult) -> Self {{
            match res {{
                MemoResult::Fail => Self {{
                    key,
                    tag_and_pos: TAG_FAIL,
                    data: 0,
                }},
                MemoResult::MatchEmpty {{ end_pos }} => Self {{
                    key,
                    tag_and_pos: TAG_MATCH_EMPTY | (end_pos & MEMO_POS_MASK),
                    data: 0,
                }},
                MemoResult::MatchOneNone {{ end_pos, child }} => Self {{
                    key,
                    tag_and_pos: TAG_MATCH_ONE_NONE | (end_pos & MEMO_POS_MASK),
                    data: child.0,
                }},
                MemoResult::MatchSpan {{ end_pos, span_idx }} => Self {{
                    key,
                    tag_and_pos: TAG_MATCH_SPAN | (end_pos & MEMO_POS_MASK),
                    data: span_idx,
                }},
            }}
        }}

        #[inline]
        fn into_result(self) -> MemoResult {{
            let tag = self.tag_and_pos & !MEMO_POS_MASK;
            let end_pos = self.tag_and_pos & MEMO_POS_MASK;
            match tag {{
                TAG_FAIL => MemoResult::Fail,
                TAG_MATCH_EMPTY => MemoResult::MatchEmpty {{ end_pos }},
                TAG_MATCH_ONE_NONE => MemoResult::MatchOneNone {{
                    end_pos,
                    child: ElementId(self.data),
                }},
                TAG_MATCH_SPAN => MemoResult::MatchSpan {{
                    end_pos,
                    span_idx: self.data,
                }},
                _ => MemoResult::Fail,
            }}
        }}
    }}

    struct MemoTable {{
        slots: Vec<MemoSlot>,
        len: usize,
    }}

    impl MemoTable {{
        #[inline]
        fn empty() -> Self {{
            Self {{
                slots: Vec::new(),
                len: 0,
            }}
        }}

        fn init_with_token_hint(&mut self, token_count: usize) {{
            if self.slots.is_empty() {{
                let cap = token_count.next_power_of_two().clamp(64, 1 << 18);
                self.slots = vec![MemoSlot::EMPTY; cap];
                self.len = 0;
            }}
        }}

        #[inline]
        fn hash_key(key: u64) -> usize {{
            let h = (key ^ (key >> 32)).wrapping_mul(0x517cc1b727220a95);
            (h ^ (h >> 32)) as usize
        }}

        #[inline]
        fn get(&self, key: u64) -> Option<MemoResult> {{
            let mask = self.slots.len() - 1;
            let mut idx = Self::hash_key(key) & mask;
            loop {{
                let slot = self.slots[idx];
                if (slot.tag_and_pos & !MEMO_POS_MASK) == TAG_EMPTY {{
                    return None;
                }}
                if slot.key == key {{
                    return Some(slot.into_result());
                }}
                idx = (idx + 1) & mask;
            }}
        }}

        #[inline]
        fn insert(&mut self, key: u64, res: MemoResult) {{
            if (self.len + 1) * 10 >= self.slots.len() * 7 {{
                self.grow();
            }}
            let mask = self.slots.len() - 1;
            let mut idx = Self::hash_key(key) & mask;
            loop {{
                let slot = &mut self.slots[idx];
                if (slot.tag_and_pos & !MEMO_POS_MASK) == TAG_EMPTY {{
                    *slot = MemoSlot::from_result(key, res);
                    self.len += 1;
                    return;
                }}
                if slot.key == key {{
                    *slot = MemoSlot::from_result(key, res);
                    return;
                }}
                idx = (idx + 1) & mask;
            }}
        }}

        #[cold]
        fn grow(&mut self) {{
            let new_cap = (self.slots.len() * 2).max(64);
            let old_slots = std::mem::replace(&mut self.slots, vec![MemoSlot::EMPTY; new_cap]);
            let mask = new_cap - 1;
            for slot in old_slots {{
                if (slot.tag_and_pos & !MEMO_POS_MASK) == TAG_EMPTY {{
                    continue;
                }}
                let mut idx = Self::hash_key(slot.key) & mask;
                while (self.slots[idx].tag_and_pos & !MEMO_POS_MASK) != TAG_EMPTY {{
                    idx = (idx + 1) & mask;
                }}
                self.slots[idx] = slot;
            }}
        }}
    }}

    #[inline(always)]
    fn memo_rule_key(rule_id: u32, pos: usize) -> Option<u64> {{
        if rule_id >= (1 << 23) || pos > MEMO_POS_MASK as usize {{
            return None;
        }}
        Some(((rule_id as u64) << 40) | (pos as u64))
    }}

    #[inline(always)]
    fn memo_pratt_key(op_id: u32, min_bp: u8, pos: usize) -> Option<u64> {{
        if op_id >= (1 << 23) || pos > MEMO_POS_MASK as usize {{
            return None;
        }}
        Some((1u64 << 63) | ((op_id as u64) << 40) | ((min_bp as u64) << 32) | (pos as u64))
    }}"
        )
        .ok();
    }

    let memo_fields_init = if any_memo {
        "                backtracked: false,
                memo: MemoTable::empty(),
                memo_edges: Vec::new(),
                memo_spans: Vec::new(),"
    } else {
        ""
    };
    let memo_fields_init_12 = if any_memo {
        "            backtracked: false,
            memo: MemoTable::empty(),
            memo_edges: Vec::new(),
            memo_spans: Vec::new(),"
    } else {
        ""
    };
    let memo_fields_decl = if any_memo {
        "        backtracked: bool,
        memo: MemoTable,
        memo_edges: Vec<Edge>,
        memo_spans: Vec<(u32, u32)>,"
    } else {
        ""
    };

    writeln!(
        out,
        "    struct SavedFurthest {{
        pos: usize,
        expected: Vec<u16>,
        rules: Vec<u32>,
        nonassoc: Option<(usize, Vec<u32>)>,
        nonassoc_reported_at: Option<usize>,
    }}

    fn extract_non_trivia(tokens: &[Token], trivia_mask: &[bool]) -> Vec<u32> {{
        let mut non_trivia = Vec::with_capacity(trivia_mask.len() + 1);
        for (i, &is_t) in trivia_mask.iter().enumerate() {{
            if !is_t {{
                non_trivia.push(i as u32);
            }}
        }}
        non_trivia.push((tokens.len() - 1) as u32);
        non_trivia
    }}

    pub(super) fn parse_impl<'src>(source: &'src str) -> Result<Parsed<'src>, ParseError> {{
        let (tokens, trivia_mask) = Lexer::tokenize_with_sentinels::<1>(source)?;
        let non_trivia = if HAS_TRIVIA {{
            extract_non_trivia(&tokens, &trivia_mask)
        }} else {{
            Vec::new()
        }};
        let token_count = if HAS_TRIVIA {{
            non_trivia.len() - 1
        }} else {{
            tokens.len() - 1
        }};
        let init_cur = if HAS_TRIVIA {{
            tokens[non_trivia[0] as usize].kind
        }} else {{
            tokens[0].kind
        }};
        let (tokens, trivia_mask) = {{
            let mut parser = PackratParser::<'src, '_, false, false> {{
                source,
                non_trivia: &non_trivia,
                token_count,
                builder: TreeBuilder::new_with_sentinels(source, tokens, trivia_mask, 1),
                pos: 0,
                cur: init_cur,
                speculative_depth: 0,
                rule_stack: Vec::new(),
{memo_fields_init}
                furthest_pos: 0,
                furthest_expected: Vec::new(),
                furthest_rules: Vec::new(),
                furthest_nonassoc: None,
                nonassoc_reported_at: None,
                max_errors: 0,
                errors: Vec::new(),
            }};
            let start_ok = parser.parse_rule_{start_idx}();
            if start_ok && parser.pos == parser.token_count {{
                let tree = parser.builder.finish_top();
                return Ok(Parsed {{ tree }});
            }}
            parser.builder.into_tokens()
        }};

        let mut parser = PackratParser::<'src, '_, false, true> {{
            source,
            non_trivia: &non_trivia,
            token_count,
            builder: TreeBuilder::new_with_sentinels(source, tokens, trivia_mask, 1),
            pos: 0,
            cur: init_cur,
            speculative_depth: 0,
            rule_stack: Vec::new(),
{memo_fields_init_12}
            furthest_pos: 0,
            furthest_expected: Vec::new(),
            furthest_rules: Vec::new(),
            furthest_nonassoc: None,
            nonassoc_reported_at: None,
            max_errors: 0,
            errors: Vec::new(),
        }};
        let start_ok = parser.parse_rule_{start_idx}();
        Err(parser.build_strict_error(start_ok))
    }}

    pub(super) fn parse_recovering_impl<'src>(
        source: &'src str,
        options: RecoveryOptions,
    ) -> ParseReport<'src> {{
        let (tokens, trivia_mask, errors) =
            Lexer::tokenize_recovering_with_sentinels::<1>(source, options.max_errors);
        let non_trivia = if HAS_TRIVIA {{
            extract_non_trivia(&tokens, &trivia_mask)
        }} else {{
            Vec::new()
        }};
        let token_count = if HAS_TRIVIA {{
            non_trivia.len() - 1
        }} else {{
            tokens.len() - 1
        }};
        let init_cur = if HAS_TRIVIA {{
            tokens[non_trivia[0] as usize].kind
        }} else {{
            tokens[0].kind
        }};
        let mut parser = PackratParser::<'src, '_, true, true> {{
            source,
            non_trivia: &non_trivia,
            token_count,
            builder: TreeBuilder::new_with_sentinels(source, tokens, trivia_mask, 1),
            pos: 0,
            cur: init_cur,
            speculative_depth: 0,
            rule_stack: Vec::new(),
{memo_fields_init_12}
            furthest_pos: 0,
            furthest_expected: Vec::new(),
            furthest_rules: Vec::new(),
            furthest_nonassoc: None,
            nonassoc_reported_at: None,
            max_errors: options.max_errors,
            errors,
        }};
        let start_ok = parser.parse_rule_{start_idx}();
        if !start_ok || parser.pos < parser.token_count {{
            if parser.errors.len() < parser.max_errors {{
                parser.emit_top_level_error(start_ok);
            }}
            parser.wrap_remaining_tokens();
        }}
        if parser.builder.pending_len() != 1 {{
            parser.builder.wrap(0, NodeKind::{err_nk});
        }}
        let tree = parser.builder.finish_top();
        ParseReport {{
            tree,
            errors: parser.errors,
        }}
    }}

    struct PackratParser<'src, 'nt, const RECOVERING: bool, const TRACK_ERRORS: bool> {{
        source: &'src str,
        non_trivia: &'nt [u32],
        token_count: usize,
        builder: TreeBuilder<'src>,
        pos: usize,
        cur: TokenKind,
        speculative_depth: usize,
        rule_stack: Vec<u32>,
{memo_fields_decl}
        furthest_pos: usize,
        furthest_expected: Vec<u16>,
        furthest_rules: Vec<u32>,
        furthest_nonassoc: Option<(usize, Vec<u32>)>,
        nonassoc_reported_at: Option<usize>,
        max_errors: usize,
        errors: Vec<ParseError>,
    }}

    impl<'src, 'nt, const RECOVERING: bool, const TRACK_ERRORS: bool>
        PackratParser<'src, 'nt, RECOVERING, TRACK_ERRORS>
    {{
        #[inline(always)]
        fn tok_idx(&self, pos: usize) -> u32 {{
            if HAS_TRIVIA {{
                self.non_trivia[pos]
            }} else {{
                pos as u32
            }}
        }}

        #[inline(always)]
        fn load_cur(&self, pos: usize) -> TokenKind {{
            self.builder.token(self.tok_idx(pos)).kind
        }}

        #[inline(always)]
        fn set_pos(&mut self, pos: usize) {{
            self.pos = pos;
            self.cur = self.load_cur(pos);
        }}

        #[inline(always)]
        fn bump_known(&mut self, field: FieldId) {{
            let pos = self.pos;
            self.builder.push_token(self.tok_idx(pos), field);
            let next = pos + 1;
            self.pos = next;
            self.cur = self.load_cur(next);
        }}

        #[inline(always)]
        fn rollback(&mut self, saved_pos: usize, saved_mark: u32) {{
            self.set_pos(saved_pos);
            self.builder.truncate_pending(saved_mark);
        }}

        #[allow(dead_code)]
        #[inline(always)]
        fn is_adjacent(&self) -> bool {{
            if self.pos == 0 || self.pos >= self.token_count {{
                return false;
            }}
            let prev = self.builder.token(self.tok_idx(self.pos - 1));
            let cur = self.builder.token(self.tok_idx(self.pos));
            prev.end == cur.start
        }}"
    )
    .ok();

    if any_memo {
        writeln!(
            out,
            "        #[cold]
        #[inline(never)]
        fn activate_memo(&mut self) {{
            self.backtracked = true;
            self.memo.init_with_token_hint(self.token_count);
        }}

        #[inline(always)]
        fn rollback_speculative(&mut self, saved_pos: usize, saved_mark: u32) {{
            self.set_pos(saved_pos);
            self.builder.truncate_pending(saved_mark);
            if !self.backtracked {{
                self.activate_memo();
            }}
        }}

        #[inline(always)]
        fn can_use_memo(&self, errors_before: usize) -> bool {{
            !RECOVERING || self.speculative_depth > 0 || self.errors.len() == errors_before
        }}

        #[inline]
        fn apply_memo_hit(&mut self, hit: MemoResult) -> bool {{
            match hit {{
                MemoResult::Fail => false,
                MemoResult::MatchEmpty {{ end_pos }} => {{
                    self.set_pos(end_pos as usize);
                    true
                }}
                MemoResult::MatchOneNone {{ end_pos, child }} => {{
                    self.set_pos(end_pos as usize);
                    self.builder.push_edge(Edge {{
                        child,
                        field: FieldId::{none_fld},
                    }});
                    true
                }}
                MemoResult::MatchSpan {{ end_pos, span_idx }} => {{
                    self.set_pos(end_pos as usize);
                    let (start, len) = self.memo_spans[span_idx as usize];
                    let s = start as usize;
                    let e = s + len as usize;
                    for &edge in &self.memo_edges[s..e] {{
                        self.builder.push_edge(edge);
                    }}
                    true
                }}
            }}
        }}

        #[inline]
        fn store_memo_success(&mut self, key: u64, start_mark: u32) {{
            if self.pos > MEMO_POS_MASK as usize {{
                return;
            }}
            let end_mark = self.builder.mark();
            let end_pos = self.pos as u32;
            let slice = self.builder.pending_slice(start_mark, end_mark);
            let res = if slice.is_empty() {{
                MemoResult::MatchEmpty {{ end_pos }}
            }} else if slice.len() == 1 && slice[0].field.is_none() {{
                MemoResult::MatchOneNone {{
                    end_pos,
                    child: slice[0].child,
                }}
            }} else {{
                let start = self.memo_edges.len() as u32;
                let len = slice.len() as u32;
                let span_idx = self.memo_spans.len() as u32;
                self.memo_edges.extend_from_slice(slice);
                self.memo_spans.push((start, len));
                MemoResult::MatchSpan {{ end_pos, span_idx }}
            }};
            self.memo.insert(key, res);
        }}"
        )
        .ok();
    } else {
        writeln!(
            out,
            "        #[inline(always)]
        fn rollback_speculative(&mut self, saved_pos: usize, saved_mark: u32) {{
            self.rollback(saved_pos, saved_mark);
        }}"
        )
        .ok();
    }

    writeln!(
        out,
        "        #[inline(always)]
        fn expect(&mut self, kind: TokenKind) -> bool {{
            if self.cur == kind {{
                self.bump_known(FieldId::{none_fld});
                true
            }} else {{
                if TRACK_ERRORS {{
                    self.record_failure(kind.as_u16());
                }}
                false
            }}
        }}

        #[inline(always)]
        fn expect_field(&mut self, kind: TokenKind, field: FieldId) -> bool {{
            if self.cur == kind {{
                self.bump_known(field);
                true
            }} else {{
                if TRACK_ERRORS {{
                    self.record_failure(kind.as_u16());
                }}
                false
            }}
        }}

        #[cold]
        #[inline(never)]
        fn record_failure(&mut self, expected_kind: u16) {{
            if self.pos > self.furthest_pos {{
                self.furthest_pos = self.pos;
                self.furthest_expected.clear();
                self.furthest_expected.push(expected_kind);
                self.furthest_rules.clear();
                self.furthest_rules.extend_from_slice(&self.rule_stack);
            }} else if self.pos == self.furthest_pos {{
                if !self.furthest_expected.contains(&expected_kind) {{
                    self.furthest_expected.push(expected_kind);
                }}
                if self.furthest_rules.is_empty() && !self.rule_stack.is_empty() {{
                    self.furthest_rules.extend_from_slice(&self.rule_stack);
                }}
            }}
        }}

        #[cold]
        #[inline(never)]
        fn record_expected_slice(&mut self, expected: &[u16]) {{
            if expected.is_empty() {{
                return;
            }}
            if self.pos > self.furthest_pos {{
                self.furthest_pos = self.pos;
                self.furthest_expected.clear();
                self.furthest_expected.extend_from_slice(expected);
                self.furthest_rules.clear();
                self.furthest_rules.extend_from_slice(&self.rule_stack);
            }} else if self.pos == self.furthest_pos {{
                for &k in expected {{
                    if !self.furthest_expected.contains(&k) {{
                        self.furthest_expected.push(k);
                    }}
                }}
                if self.furthest_rules.is_empty() && !self.rule_stack.is_empty() {{
                    self.furthest_rules.extend_from_slice(&self.rule_stack);
                }}
            }}
        }}

        #[cold]
        #[inline(never)]
        fn record_nonassoc(&mut self, pos: usize) {{
            let should_update = match &self.furthest_nonassoc {{
                Some((prev_pos, _)) => pos >= *prev_pos,
                None => true,
            }};
            if should_update {{
                self.furthest_nonassoc = Some((pos, self.rule_stack.clone()));
            }}
        }}

        #[cold]
        #[inline(never)]
        fn push_nonassoc_recovery(&mut self, pos: usize) {{
            if self.errors.len() < self.max_errors && self.nonassoc_reported_at != Some(pos) {{
                let rules = self.rule_stack.clone();
                let err = self.make_nonassoc_error(pos, &rules);
                self.errors.push(err);
                self.nonassoc_reported_at = Some(pos);
            }}
        }}

        #[cold]
        #[inline(never)]
        fn take_furthest_for_iter(&mut self, iter_pos: usize) -> SavedFurthest {{
            let saved = SavedFurthest {{
                pos: self.furthest_pos,
                expected: std::mem::take(&mut self.furthest_expected),
                rules: std::mem::take(&mut self.furthest_rules),
                nonassoc: self.furthest_nonassoc.take(),
                nonassoc_reported_at: self.nonassoc_reported_at,
            }};
            self.furthest_pos = iter_pos;
            self.nonassoc_reported_at = None;
            saved
        }}

        #[cold]
        #[inline(never)]
        fn restore_or_merge_furthest(&mut self, saved: SavedFurthest) {{
            if saved.pos > self.furthest_pos {{
                self.furthest_pos = saved.pos;
                self.furthest_expected = saved.expected;
                self.furthest_rules = saved.rules;
            }} else if saved.pos == self.furthest_pos {{
                for k in saved.expected {{
                    if !self.furthest_expected.contains(&k) {{
                        self.furthest_expected.push(k);
                    }}
                }}
                if self.furthest_rules.is_empty() {{
                    self.furthest_rules = saved.rules;
                }}
            }}
            if let Some((sna_pos, sna_rules)) = saved.nonassoc {{
                let keep_saved = match &self.furthest_nonassoc {{
                    Some((cur_pos, _)) => sna_pos > *cur_pos,
                    None => true,
                }};
                if keep_saved {{
                    self.furthest_nonassoc = Some((sna_pos, sna_rules));
                    self.nonassoc_reported_at = saved.nonassoc_reported_at;
                }}
            }}
        }}

        #[cold]
        #[inline(never)]
        fn try_repeat_recovery(&mut self, iter_pos: usize, saved: SavedFurthest) -> bool {{
            if iter_pos < self.token_count
                && self.furthest_pos > iter_pos
                && self.errors.len() < self.max_errors
            {{
                self.emit_furthest_error();
                let skip_end = self.furthest_pos.min(self.token_count - 1);
                let err_mark = self.builder.mark();
                for i in iter_pos..=skip_end {{
                    self.builder
                        .push_token(self.tok_idx(i), FieldId::{none_fld});
                }}
                self.builder.wrap(err_mark, NodeKind::{err_nk});
                self.set_pos((self.furthest_pos + 1).min(self.token_count));
                self.furthest_pos = self.pos;
                self.furthest_expected.clear();
                self.furthest_rules.clear();
                self.furthest_nonassoc = None;
                self.nonassoc_reported_at = None;
                return true;
            }}
            self.restore_or_merge_furthest(saved);
            false
        }}

        #[cold]
        #[inline(never)]
        fn error_location(&self, pos: usize) -> (u32, u32, String) {{
            if pos < self.token_count {{
                let tok = self.builder.token(self.tok_idx(pos));
                (tok.start, tok.end, tok.kind.display().to_string())
            }} else {{
                let eof = self.source.len() as u32;
                (eof, eof, \"<EOF>\".to_string())
            }}
        }}

        #[cold]
        #[inline(never)]
        fn rule_names(&self, rules: &[u32]) -> Vec<String> {{
            let src = if rules.is_empty() {{
                &[{start_rule_u32}u32][..]
            }} else {{
                rules
            }};
            src.iter()
                .filter_map(|&rid| PACKRAT_RULE_NAMES.get(rid as usize).map(|s| (*s).to_string()))
                .collect()
        }}

        #[cold]
        #[inline(never)]
        fn make_unexpected_error(&self, pos: usize, rules: &[u32]) -> ParseError {{
            let (start, end, found) = self.error_location(pos);
            let expected = self
                .furthest_expected
                .iter()
                .map(|&k| TokenKind::from_u16_lossy(k).display().to_string())
                .collect();
            ParseError {{
                code: \"E_PARSE_UNEXPECTED\",
                message: format!(\"unexpected {{found}}\"),
                start,
                end,
                found: Some(found),
                expected,
                rules: self.rule_names(rules),
            }}
        }}

        #[cold]
        #[inline(never)]
        fn make_trailing_error(&self) -> ParseError {{
            let (start, end, found) = self.error_location(self.pos);
            ParseError {{
                code: \"E_PARSE_TRAILING\",
                message: format!(\"unexpected trailing token {{found}}\"),
                start,
                end,
                found: Some(found),
                expected: vec![\"<EOF>\".to_string()],
                rules: self.rule_names(&[]),
            }}
        }}

        #[cold]
        #[inline(never)]
        fn make_nonassoc_error(&self, pos: usize, rules: &[u32]) -> ParseError {{
            let (start, end, found) = self.error_location(pos);
            ParseError {{
                code: \"E_PARSE_NONASSOC\",
                message: format!(\"non-associative operator {{found}} cannot be chained\"),
                start,
                end,
                found: Some(found),
                expected: Vec::new(),
                rules: self.rule_names(rules),
            }}
        }}

        #[cold]
        #[inline(never)]
        fn build_strict_error(&self, start_ok: bool) -> ParseError {{
            if let Some((na_pos, ref na_rules)) = self.furthest_nonassoc {{
                if na_pos >= self.furthest_pos && na_pos >= self.pos {{
                    return self.make_nonassoc_error(na_pos, na_rules);
                }}
            }}
            if start_ok && self.furthest_pos <= self.pos {{
                return self.make_trailing_error();
            }}
            self.make_unexpected_error(self.furthest_pos, &self.furthest_rules)
        }}

        #[cold]
        #[inline(never)]
        fn emit_top_level_error(&mut self, start_ok: bool) {{
            if let Some((na_pos, ref na_rules)) = self.furthest_nonassoc {{
                if na_pos >= self.furthest_pos && na_pos >= self.pos {{
                    if self.nonassoc_reported_at != Some(na_pos) {{
                        let err = self.make_nonassoc_error(na_pos, na_rules);
                        self.errors.push(err);
                        self.nonassoc_reported_at = Some(na_pos);
                    }}
                    return;
                }}
            }}
            let err = if start_ok && self.furthest_pos <= self.pos {{
                self.make_trailing_error()
            }} else {{
                self.make_unexpected_error(self.furthest_pos, &self.furthest_rules)
            }};
            self.errors.push(err);
        }}

        #[cold]
        #[inline(never)]
        fn emit_furthest_error(&mut self) {{
            if let Some((na_pos, ref na_rules)) = self.furthest_nonassoc {{
                if na_pos >= self.furthest_pos {{
                    if self.nonassoc_reported_at != Some(na_pos) {{
                        let err = self.make_nonassoc_error(na_pos, na_rules);
                        self.errors.push(err);
                        self.nonassoc_reported_at = Some(na_pos);
                    }}
                    return;
                }}
            }}
            let err = self.make_unexpected_error(self.furthest_pos, &self.furthest_rules);
            self.errors.push(err);
        }}

        #[cold]
        #[inline(never)]
        fn wrap_remaining_tokens(&mut self) {{
            if self.pos < self.token_count {{
                let err_mark = self.builder.mark();
                while self.pos < self.token_count {{
                    self.builder
                        .push_token(self.tok_idx(self.pos), FieldId::{none_fld});
                    self.pos += 1;
                }}
                self.cur = TokenKind::{eof_var};
                self.builder.wrap(err_mark, NodeKind::{err_nk});
            }}
        }}"
    )
    .ok();

    let mut ctx = EmitPackratCtx {
        plan,
        names,
        first1: &first1,
        any_memo,
        var_counter: 0,
    };

    for (rid, rule_opt) in plan.rules.iter() {
        let Some(rule_plan) = rule_opt else {
            continue;
        };
        let memoize = memo_plan.rule_memo[rid.index()];
        emit_rule_fn(out, rid, &rule_plan.body, memoize, &mut ctx);
    }

    for (op_id, pratt_plan) in plan.pratt.iter() {
        let memoize = memo_plan.pratt_memo[op_id.index()];
        emit_pratt_fn(out, op_id, pratt_plan, memoize, &mut ctx);
    }

    writeln!(out, "    }}\n}}").ok();
}

struct EmitPackratCtx<'a> {
    plan: &'a PackratPlan,
    names: &'a RustNames,
    first1: &'a PackratFirst1,
    any_memo: bool,
    var_counter: usize,
}

impl EmitPackratCtx<'_> {
    fn next_id(&mut self) -> usize {
        let id = self.var_counter;
        self.var_counter += 1;
        id
    }
}

fn emit_rule_fn(
    out: &mut String,
    rid: RuleId,
    body: &[PackratOp],
    memoize: bool,
    ctx: &mut EmitPackratCtx<'_>,
) {
    let idx = rid.index();
    let rid_u32 = rid.as_u32();

    if let [PackratOp::Pratt(op_id)] = body {
        let op_idx = op_id.index();
        writeln!(
            out,
            "        #[inline(always)]
        fn parse_rule_{idx}(&mut self) -> bool {{
            if TRACK_ERRORS {{
                self.rule_stack.push({rid_u32});
            }}
            let ok = self.parse_pratt_{op_idx}(0);
            if TRACK_ERRORS {{
                self.rule_stack.pop();
            }}
            ok
        }}"
        )
        .ok();
        return;
    }

    let lbl = format!("'rule_{idx}");
    if memoize {
        writeln!(
            out,
            "        fn parse_rule_{idx}(&mut self) -> bool {{
            let start_pos = self.pos;
            let start_mark = self.builder.mark();
            let errors_before = if RECOVERING {{ self.errors.len() }} else {{ 0 }};

            if self.backtracked && self.can_use_memo(errors_before) {{
                if let Some(key) = memo_rule_key({rid_u32}, start_pos) {{
                    if let Some(hit) = self.memo.get(key) {{
                        return self.apply_memo_hit(hit);
                    }}
                }}
            }}

            if TRACK_ERRORS {{
                self.rule_stack.push({rid_u32});
            }}
            let ok = {lbl}: {{"
        )
        .ok();

        emit_ops_block(out, body, &lbl, ctx, None, 4);

        writeln!(
            out,
            "            }};
            if TRACK_ERRORS {{
                self.rule_stack.pop();
            }}

            if !ok {{
                self.rollback_speculative(start_pos, start_mark);
            }}

            if self.backtracked && self.can_use_memo(errors_before) {{
                if let Some(key) = memo_rule_key({rid_u32}, start_pos) {{
                    if ok {{
                        self.store_memo_success(key, start_mark);
                    }} else {{
                        self.memo.insert(key, MemoResult::Fail);
                    }}
                }}
            }}

            ok
        }}"
        )
        .ok();
    } else {
        let inline_attr = if !ops_call_rule(body, rid) {
            "        #[inline]\n"
        } else {
            ""
        };
        writeln!(
            out,
            "{inline_attr}        fn parse_rule_{idx}(&mut self) -> bool {{
            let start_pos = self.pos;
            let start_mark = self.builder.mark();
            if TRACK_ERRORS {{
                self.rule_stack.push({rid_u32});
            }}
            let ok = {lbl}: {{"
        )
        .ok();

        emit_ops_block(out, body, &lbl, ctx, None, 4);

        writeln!(
            out,
            "            }};
            if TRACK_ERRORS {{
                self.rule_stack.pop();
            }}
            if !ok {{
                self.rollback(start_pos, start_mark);
            }}
            ok
        }}"
        )
        .ok();
    }
}

fn emit_ops_block(
    out: &mut String,
    ops: &[PackratOp],
    fail_label: &str,
    ctx: &mut EmitPackratCtx<'_>,
    mut known_first: Option<TermId>,
    depth: usize,
) {
    let mut open_nodes = Vec::new();
    let diverged = emit_ops_inner(
        out,
        ops,
        fail_label,
        ctx,
        &mut open_nodes,
        &mut known_first,
        depth,
    );
    if !diverged {
        let pad = "    ".repeat(depth);
        writeln!(out, "{pad}true").ok();
    }
}

fn emit_ops_inner(
    out: &mut String,
    ops: &[PackratOp],
    fail_label: &str,
    ctx: &mut EmitPackratCtx<'_>,
    open_nodes: &mut Vec<(String, NodeKindId, Option<FieldId>)>,
    known_first: &mut Option<TermId>,
    depth: usize,
) -> bool {
    let pad = "    ".repeat(depth);
    let none_fld = &ctx.names.field_none_variant;
    for op in ops {
        match op {
            PackratOp::StartNode(nk) => {
                let id = ctx.next_id();
                let var = format!("node_mark_{id}");
                writeln!(out, "{pad}let {var} = self.builder.mark();").ok();
                open_nodes.push((var, *nk, None));
            }
            PackratOp::FinishNode => {
                *known_first = None;
                let (var, nk, fld_opt) = open_nodes
                    .pop()
                    .expect("balanced StartNode / FinishNode in PackratOp sequence");
                let nk_var = ctx.names.node_kind_variant(nk).expect("valid NodeKindId");
                if let Some(fld) = fld_opt {
                    let fld_var = ctx.names.field_variant(fld);
                    writeln!(
                        out,
                        "{pad}self.builder.wrap_with_field({var}, NodeKind::{nk_var}, FieldId::{fld_var});"
                    )
                    .ok();
                } else {
                    writeln!(out, "{pad}self.builder.wrap({var}, NodeKind::{nk_var});").ok();
                }
            }
            PackratOp::TagField { field, body } => {
                if field.is_none() {
                    if emit_ops_inner(out, body, fail_label, ctx, open_nodes, known_first, depth) {
                        return true;
                    }
                } else if let [PackratOp::Expect(tid)] = body.as_slice() {
                    let fld_var = ctx.names.field_variant(*field);
                    if *known_first == Some(*tid) {
                        *known_first = None;
                        writeln!(out, "{pad}self.bump_known(FieldId::{fld_var});").ok();
                    } else {
                        *known_first = None;
                        let tok_var = ctx.names.token_variant(*tid).expect("valid TermId");
                        writeln!(
                            out,
                            "{pad}if !self.expect_field(TokenKind::{tok_var}, FieldId::{fld_var}) {{
{pad}    break {fail_label} false;
{pad}}}"
                        )
                        .ok();
                    }
                } else if is_single_wrapped_node(body)
                    && let Some(PackratOp::StartNode(nk)) = body.first()
                {
                    let id = ctx.next_id();
                    let var = format!("node_mark_{id}");
                    writeln!(out, "{pad}let {var} = self.builder.mark();").ok();
                    open_nodes.push((var, *nk, Some(*field)));
                    if emit_ops_inner(
                        out,
                        &body[1..],
                        fail_label,
                        ctx,
                        open_nodes,
                        known_first,
                        depth,
                    ) {
                        return true;
                    }
                    *known_first = None;
                } else {
                    let id = ctx.next_id();
                    let fld_var = ctx.names.field_variant(*field);
                    writeln!(out, "{pad}let fld_start_{id} = self.builder.mark();").ok();
                    if emit_ops_inner(out, body, fail_label, ctx, open_nodes, known_first, depth) {
                        return true;
                    }
                    *known_first = None;
                    writeln!(out, "{pad}let fld_end_{id} = self.builder.mark();").ok();
                    writeln!(
                        out,
                        "{pad}self.builder.tag_range(fld_start_{id}, fld_end_{id}, FieldId::{fld_var});"
                    )
                    .ok();
                }
            }
            PackratOp::Expect(tid) => {
                if *known_first == Some(*tid) {
                    *known_first = None;
                    writeln!(out, "{pad}self.bump_known(FieldId::{none_fld});").ok();
                } else {
                    *known_first = None;
                    let tok_var = ctx.names.token_variant(*tid).expect("valid TermId");
                    writeln!(
                        out,
                        "{pad}if !self.expect(TokenKind::{tok_var}) {{
{pad}    break {fail_label} false;
{pad}}}"
                    )
                    .ok();
                }
            }
            PackratOp::Call(rid) => {
                *known_first = None;
                let target_idx = rid.index();
                writeln!(
                    out,
                    "{pad}if !self.parse_rule_{target_idx}() {{
{pad}    break {fail_label} false;
{pad}}}"
                )
                .ok();
            }
            PackratOp::OrderedChoice(arms) => {
                *known_first = None;
                if arms.is_empty() {
                    writeln!(out, "{pad}break {fail_label} false;").ok();
                    return true;
                }
                let arm_infos: Vec<(bool, FixedBitSet)> =
                    arms.iter().map(|arm| ctx.first1.ops_info(arm)).collect();
                let can_dispatch = ctx.first1.num_terms > 0
                    && arm_infos
                        .iter()
                        .all(|(null, f)| !null && f.count_ones(..) > 0);
                if can_dispatch {
                    let firsts: Vec<FixedBitSet> = arm_infos.into_iter().map(|(_, f)| f).collect();
                    let (groups, all_expected) =
                        group_arms_by_first1(&firsts, ctx.first1.num_terms);
                    if !groups.is_empty() {
                        emit_choice_dispatch(
                            out,
                            arms,
                            &groups,
                            &all_expected,
                            fail_label,
                            ctx,
                            depth,
                        );
                        continue;
                    }
                }

                let id = ctx.next_id();
                let choice_lbl = format!("'choice_{id}");
                writeln!(
                    out,
                    "{pad}let choice_pos_{id} = self.pos;
{pad}let choice_mark_{id} = self.builder.mark();
{pad}let choice_ok_{id} = {choice_lbl}: {{"
                )
                .ok();
                let len = arms.len();
                for (ai, arm) in arms.iter().enumerate() {
                    let is_last = ai + 1 == len;
                    let arm_lbl = format!("'arm_{id}_{ai}");
                    if !is_last {
                        writeln!(
                            out,
                            "{pad}    if RECOVERING {{
{pad}        self.speculative_depth += 1;
{pad}    }}"
                        )
                        .ok();
                    }
                    writeln!(out, "{pad}    let arm_ok_{id}_{ai} = {arm_lbl}: {{").ok();
                    emit_ops_block(out, arm, &arm_lbl, ctx, None, depth + 2);
                    writeln!(out, "{pad}    }};").ok();
                    if !is_last {
                        writeln!(
                            out,
                            "{pad}    if RECOVERING {{
{pad}        self.speculative_depth -= 1;
{pad}    }}"
                        )
                        .ok();
                    }
                    writeln!(
                        out,
                        "{pad}    if arm_ok_{id}_{ai} {{
{pad}        break {choice_lbl} true;
{pad}    }}
{pad}    self.rollback_speculative(choice_pos_{id}, choice_mark_{id});"
                    )
                    .ok();
                }
                writeln!(
                    out,
                    "{pad}    false
{pad}}};
{pad}if !choice_ok_{id} {{
{pad}    break {fail_label} false;
{pad}}}"
                )
                .ok();
            }
            PackratOp::Optional(body) => {
                *known_first = None;
                let (b_null, b_first) = ctx.first1.ops_info(body);
                let toks: Vec<u16> = b_first.ones().map(|t| t as u16).collect();
                let guard = (!b_null && !toks.is_empty()).then_some(toks);
                let id = ctx.next_id();
                let opt_lbl = format!("'opt_{id}");
                if let Some(ref toks) = guard {
                    let (cond_expr, kf) = if toks.len() == 1 {
                        let v = &ctx.names.token_variants[toks[0] as usize];
                        (
                            format!("self.cur == TokenKind::{v}"),
                            Some(TermId(toks[0] as u32)),
                        )
                    } else {
                        let pat = format_tok_pattern(ctx.names, toks);
                        (format!("matches!(self.cur, {pat})"), None)
                    };
                    let exp = format_u16_slice_literal(toks);
                    writeln!(
                        out,
                        "{pad}if {cond_expr} {{
{pad}    let opt_pos_{id} = self.pos;
{pad}    let opt_mark_{id} = self.builder.mark();
{pad}    if RECOVERING {{
{pad}        self.speculative_depth += 1;
{pad}    }}
{pad}    let opt_ok_{id} = {opt_lbl}: {{"
                    )
                    .ok();
                    emit_ops_block(out, body, &opt_lbl, ctx, kf, depth + 2);
                    writeln!(
                        out,
                        "{pad}    }};
{pad}    if RECOVERING {{
{pad}        self.speculative_depth -= 1;
{pad}    }}
{pad}    if !opt_ok_{id} {{
{pad}        self.rollback_speculative(opt_pos_{id}, opt_mark_{id});
{pad}    }}
{pad}}} else if TRACK_ERRORS {{
{pad}    self.record_expected_slice({exp});
{pad}}}"
                    )
                    .ok();
                } else {
                    writeln!(
                        out,
                        "{pad}let opt_pos_{id} = self.pos;
{pad}let opt_mark_{id} = self.builder.mark();
{pad}if RECOVERING {{
{pad}    self.speculative_depth += 1;
{pad}}}
{pad}let opt_ok_{id} = {opt_lbl}: {{"
                    )
                    .ok();
                    emit_ops_block(out, body, &opt_lbl, ctx, None, depth + 1);
                    writeln!(
                        out,
                        "{pad}}};
{pad}if RECOVERING {{
{pad}    self.speculative_depth -= 1;
{pad}}}
{pad}if !opt_ok_{id} {{
{pad}    self.rollback_speculative(opt_pos_{id}, opt_mark_{id});
{pad}}}"
                    )
                    .ok();
                }
            }
            PackratOp::Repeat { min, max, body } => {
                *known_first = None;
                if *min == 1 {
                    let mut kf_none = None;
                    if emit_ops_inner(out, body, fail_label, ctx, open_nodes, &mut kf_none, depth) {
                        return true;
                    }
                } else if *min > 1 {
                    writeln!(out, "{pad}for _ in 0..{min}u32 {{").ok();
                    let mut rep_open = Vec::new();
                    let mut kf_none = None;
                    let div = emit_ops_inner(
                        out,
                        body,
                        fail_label,
                        ctx,
                        &mut rep_open,
                        &mut kf_none,
                        depth + 1,
                    );
                    let _ = div;
                    writeln!(out, "{pad}}}").ok();
                }

                if max.is_none_or(|m| m > *min) {
                    let (b_null, b_first) = ctx.first1.ops_info(body);
                    let toks: Vec<u16> = b_first.ones().map(|t| t as u16).collect();
                    let guard = (!b_null && !toks.is_empty()).then_some(toks);
                    let id = ctx.next_id();
                    let rep_lbl = format!("'rep_{id}");
                    if let Some(m) = max {
                        writeln!(out, "{pad}let mut rep_count_{id} = {min}u32;").ok();
                        writeln!(out, "{pad}while rep_count_{id} < {m}u32 {{").ok();
                    } else {
                        writeln!(out, "{pad}loop {{").ok();
                    }

                    let mut iter_kf = None;
                    if let Some(ref toks) = guard {
                        let neg_cond = if toks.len() == 1 {
                            iter_kf = Some(TermId(toks[0] as u32));
                            let v = &ctx.names.token_variants[toks[0] as usize];
                            format!("self.cur != TokenKind::{v}")
                        } else {
                            let pat = format_tok_pattern(ctx.names, toks);
                            format!("!matches!(self.cur, {pat})")
                        };
                        let exp = format_u16_slice_literal(toks);
                        writeln!(
                            out,
                            "{pad}    if {neg_cond} {{
{pad}        if TRACK_ERRORS {{
{pad}            self.record_expected_slice({exp});
{pad}        }}
{pad}        break;
{pad}    }}"
                        )
                        .ok();
                    }

                    writeln!(
                        out,
                        "{pad}    let iter_pos_{id} = self.pos;
{pad}    let iter_mark_{id} = self.builder.mark();
{pad}    let saved_furthest_{id} = if RECOVERING && self.speculative_depth == 0 {{
{pad}        Some(self.take_furthest_for_iter(iter_pos_{id}))
{pad}    }} else {{
{pad}        None
{pad}    }};
{pad}    if RECOVERING {{
{pad}        self.speculative_depth += 1;
{pad}    }}
{pad}    let iter_ok_{id} = {rep_lbl}: {{"
                    )
                    .ok();
                    emit_ops_block(out, body, &rep_lbl, ctx, iter_kf, depth + 2);
                    writeln!(
                        out,
                        "{pad}    }};
{pad}    if RECOVERING {{
{pad}        self.speculative_depth -= 1;
{pad}    }}
{pad}    if iter_ok_{id} {{
{pad}        if let Some(sf) = saved_furthest_{id} {{
{pad}            self.restore_or_merge_furthest(sf);
{pad}        }}
{pad}        if self.pos == iter_pos_{id} {{
{pad}            break;
{pad}        }}"
                    )
                    .ok();
                    if max.is_some() {
                        writeln!(out, "{pad}        rep_count_{id} += 1;").ok();
                    }
                    writeln!(
                        out,
                        "{pad}    }} else {{
{pad}        self.rollback_speculative(iter_pos_{id}, iter_mark_{id});
{pad}        if let Some(sf) = saved_furthest_{id} {{
{pad}            if self.try_repeat_recovery(iter_pos_{id}, sf) {{
{pad}                continue;
{pad}            }}
{pad}        }}
{pad}        break;
{pad}    }}
{pad}}}"
                    )
                    .ok();
                }
            }
            PackratOp::Pratt(op_id) => {
                *known_first = None;
                let op_idx = op_id.index();
                let pratt_rule_u32 = ctx.plan.pratt[*op_id].rule.as_u32();
                let id = ctx.next_id();
                writeln!(
                    out,
                    "{pad}let pratt_pushed_{id} = TRACK_ERRORS && self.rule_stack.last().copied() != Some({pratt_rule_u32});
{pad}if pratt_pushed_{id} {{
{pad}    self.rule_stack.push({pratt_rule_u32});
{pad}}}
{pad}let pratt_ok_{id} = self.parse_pratt_{op_idx}(0);
{pad}if pratt_pushed_{id} {{
{pad}    self.rule_stack.pop();
{pad}}}
{pad}if !pratt_ok_{id} {{
{pad}    break {fail_label} false;
{pad}}}"
                )
                .ok();
            }
            PackratOp::And(body) => {
                *known_first = None;
                let id = ctx.next_id();
                let lbl = format!("'and_{id}");
                writeln!(
                    out,
                    "{pad}let pred_pos_{id} = self.pos;
{pad}let pred_mark_{id} = self.builder.mark();
{pad}let pred_sf_{id} = if TRACK_ERRORS {{
{pad}    Some(self.take_furthest_for_iter(pred_pos_{id}))
{pad}}} else {{
{pad}    None
{pad}}};
{pad}if RECOVERING {{
{pad}    self.speculative_depth += 1;
{pad}}}
{pad}let pred_ok_{id} = {lbl}: {{"
                )
                .ok();
                emit_ops_block(out, body, &lbl, ctx, None, depth + 1);
                writeln!(
                    out,
                    "{pad}}};
{pad}if RECOVERING {{
{pad}    self.speculative_depth -= 1;
{pad}}}
{pad}self.rollback_speculative(pred_pos_{id}, pred_mark_{id});
{pad}if let Some(sf) = pred_sf_{id} {{
{pad}    self.restore_or_merge_furthest(sf);
{pad}}}
{pad}if !pred_ok_{id} {{
{pad}    break {fail_label} false;
{pad}}}"
                )
                .ok();
            }
            PackratOp::Not(body) => {
                *known_first = None;
                let id = ctx.next_id();
                let lbl = format!("'not_{id}");
                writeln!(
                    out,
                    "{pad}let pred_pos_{id} = self.pos;
{pad}let pred_mark_{id} = self.builder.mark();
{pad}let pred_sf_{id} = if TRACK_ERRORS {{
{pad}    Some(self.take_furthest_for_iter(pred_pos_{id}))
{pad}}} else {{
{pad}    None
{pad}}};
{pad}if RECOVERING {{
{pad}    self.speculative_depth += 1;
{pad}}}
{pad}let pred_ok_{id} = {lbl}: {{"
                )
                .ok();
                emit_ops_block(out, body, &lbl, ctx, None, depth + 1);
                writeln!(
                    out,
                    "{pad}}};
{pad}if RECOVERING {{
{pad}    self.speculative_depth -= 1;
{pad}}}
{pad}self.rollback_speculative(pred_pos_{id}, pred_mark_{id});
{pad}if let Some(sf) = pred_sf_{id} {{
{pad}    self.furthest_pos = sf.pos;
{pad}    self.furthest_expected = sf.expected;
{pad}    self.furthest_rules = sf.rules;
{pad}    self.furthest_nonassoc = sf.nonassoc;
{pad}    self.nonassoc_reported_at = sf.nonassoc_reported_at;
{pad}}}
{pad}if pred_ok_{id} {{
{pad}    break {fail_label} false;
{pad}}}"
                )
                .ok();
            }
            PackratOp::Adjacent => {
                *known_first = None;
                writeln!(
                    out,
                    "{pad}if !self.is_adjacent() {{
{pad}    break {fail_label} false;
{pad}}}"
                )
                .ok();
            }
        }
    }
    false
}

fn emit_choice_dispatch(
    out: &mut String,
    arms: &[Vec<PackratOp>],
    groups: &BTreeMap<Vec<usize>, Vec<u16>>,
    all_expected: &[u16],
    fail_label: &str,
    ctx: &mut EmitPackratCtx<'_>,
    depth: usize,
) {
    let pad = "    ".repeat(depth);
    let id = ctx.next_id();
    writeln!(out, "{pad}match self.cur {{").ok();
    for (gi, (arm_list, toks)) in groups.iter().enumerate() {
        let pat = format_tok_pattern(ctx.names, toks);
        let kf = (toks.len() == 1).then(|| TermId(toks[0] as u32));
        if arm_list.len() == 1 {
            let arm_idx = arm_list[0];
            let arm_lbl = format!("'dsp_{id}_{gi}");
            writeln!(
                out,
                "{pad}    {pat} => {{
{pad}        let arm_ok_{id}_{gi} = {arm_lbl}: {{"
            )
            .ok();
            emit_ops_block(out, &arms[arm_idx], &arm_lbl, ctx, kf, depth + 3);
            writeln!(
                out,
                "{pad}        }};
{pad}        if !arm_ok_{id}_{gi} {{
{pad}            break {fail_label} false;
{pad}        }}
{pad}    }}"
            )
            .ok();
        } else {
            let sub_lbl = format!("'dsp_c_{id}_{gi}");
            writeln!(
                out,
                "{pad}    {pat} => {{
{pad}        let choice_pos_{id}_{gi} = self.pos;
{pad}        let choice_mark_{id}_{gi} = self.builder.mark();
{pad}        let choice_ok_{id}_{gi} = {sub_lbl}: {{"
            )
            .ok();
            for (k, &arm_idx) in arm_list.iter().enumerate() {
                let is_last = k + 1 == arm_list.len();
                let arm_lbl = format!("'dsp_a_{id}_{gi}_{k}");
                if !is_last {
                    writeln!(
                        out,
                        "{pad}            if RECOVERING {{
{pad}                self.speculative_depth += 1;
{pad}            }}"
                    )
                    .ok();
                }
                writeln!(
                    out,
                    "{pad}            let arm_ok_{id}_{gi}_{k} = {arm_lbl}: {{"
                )
                .ok();
                emit_ops_block(out, &arms[arm_idx], &arm_lbl, ctx, kf, depth + 4);
                writeln!(out, "{pad}            }};").ok();
                if !is_last {
                    writeln!(
                        out,
                        "{pad}            if RECOVERING {{
{pad}                self.speculative_depth -= 1;
{pad}            }}"
                    )
                    .ok();
                }
                writeln!(
                    out,
                    "{pad}            if arm_ok_{id}_{gi}_{k} {{
{pad}                break {sub_lbl} true;
{pad}            }}
{pad}            self.rollback_speculative(choice_pos_{id}_{gi}, choice_mark_{id}_{gi});"
                )
                .ok();
            }
            writeln!(
                out,
                "{pad}            false
{pad}        }};
{pad}        if !choice_ok_{id}_{gi} {{
{pad}            break {fail_label} false;
{pad}        }}
{pad}    }}"
            )
            .ok();
        }
    }
    let exp = format_u16_slice_literal(all_expected);
    writeln!(
        out,
        "{pad}    _ => {{
{pad}        if TRACK_ERRORS {{
{pad}            self.record_expected_slice({exp});
{pad}        }}
{pad}        break {fail_label} false;
{pad}    }}
{pad}}}"
    )
    .ok();
}

#[allow(clippy::too_many_arguments)]
fn emit_pratt_nud_arm(
    out: &mut String,
    op_idx: usize,
    arm_idx: usize,
    pratt: &PackratPrattPlan,
    lbl: &str,
    ctx: &mut EmitPackratCtx<'_>,
    mut known_first: Option<TermId>,
    depth: usize,
) {
    let inner_pad = "    ".repeat(depth);
    let prefix_len = pratt.prefix.len();
    if arm_idx < prefix_len {
        let p = &pratt.prefix[arm_idx];
        let id = ctx.next_id();
        let mut open_nodes = Vec::new();
        let div = emit_ops_inner(
            out,
            &p.head_ops,
            lbl,
            ctx,
            &mut open_nodes,
            &mut known_first,
            depth,
        );
        if !div {
            if !p.operand_field.is_none() {
                let fld_var = ctx.names.field_variant(p.operand_field);
                writeln!(out, "{inner_pad}let op_mark_{id} = self.builder.mark();").ok();
                writeln!(
                    out,
                    "{inner_pad}if !self.parse_pratt_{op_idx}({}) {{
{inner_pad}    break {lbl} false;
{inner_pad}}}",
                    p.bp
                )
                .ok();
                writeln!(out, "{inner_pad}let op_end_{id} = self.builder.mark();").ok();
                writeln!(
                    out,
                    "{inner_pad}self.builder.tag_range(op_mark_{id}, op_end_{id}, FieldId::{fld_var});"
                )
                .ok();
            } else {
                writeln!(
                    out,
                    "{inner_pad}if !self.parse_pratt_{op_idx}({}) {{
{inner_pad}    break {lbl} false;
{inner_pad}}}",
                    p.bp
                )
                .ok();
            }
            let nk_var = ctx
                .names
                .node_kind_variant(p.node_kind)
                .expect("valid NodeKindId");
            writeln!(
                out,
                "{inner_pad}self.builder.wrap(lhs_mark, NodeKind::{nk_var});
{inner_pad}true"
            )
            .ok();
        }
    } else {
        let a = &pratt.atoms[arm_idx - prefix_len];
        let mut open_nodes = Vec::new();
        let div = emit_ops_inner(
            out,
            &a.ops,
            lbl,
            ctx,
            &mut open_nodes,
            &mut known_first,
            depth,
        );
        if !div {
            if let Some(nk) = a.variant_node {
                let nk_var = ctx.names.node_kind_variant(nk).expect("valid NodeKindId");
                writeln!(
                    out,
                    "{inner_pad}self.builder.wrap(lhs_mark, NodeKind::{nk_var});"
                )
                .ok();
            }
            writeln!(out, "{inner_pad}true").ok();
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn emit_pratt_led_arm(
    out: &mut String,
    op_idx: usize,
    led_idx: usize,
    pratt: &PackratPrattPlan,
    has_nonassoc: bool,
    memoize: bool,
    ctx: &mut EmitPackratCtx<'_>,
    known_first: Option<TermId>,
    depth: usize,
) {
    let pad = "    ".repeat(depth);
    let led = &pratt.led[led_idx];
    let id = ctx.next_id();
    let op_lbl = format!("'led_op_{id}");
    let rest_lbl = format!("'led_rest_{id}");
    let speculative_line = if has_nonassoc {
        "speculative_depth_before_led"
    } else {
        "0"
    };
    let fast_single_op =
        known_first.and_then(|kf| single_expect_op(&led.op_ops).filter(|(tid, _)| *tid == kf));

    if let Some((_, op_fld_opt)) = fast_single_op {
        let op_fld_var = op_fld_opt.map_or(ctx.names.field_none_variant.as_str(), |f| {
            ctx.names.field_variant(f)
        });
        if led.nonassoc {
            let set_saw = if memoize {
                format!("\n{pad}            saw_nonassoc_recovery = true;")
            } else {
                String::new()
            };
            let act_memo = if ctx.any_memo {
                format!("\n{pad}    if !self.backtracked {{ self.activate_memo(); }}")
            } else {
                String::new()
            };
            writeln!(
                out,
                "{pad}if locked_nonassoc == Some({tier_id}) {{
{pad}    if TRACK_ERRORS {{
{pad}        self.record_nonassoc(saved_pos);
{pad}    }}
{pad}    if RECOVERING && {speculative_line} == 0 {{
{pad}        self.push_nonassoc_recovery(saved_pos);{set_saw}
{pad}    }}{act_memo}
{pad}    break 'led_loop;
{pad}}}",
                tier_id = led.tier_id
            )
            .ok();
        }

        if matches!(led.kind, PrattLedKind::Postfix) {
            writeln!(out, "{pad}self.bump_known(FieldId::{op_fld_var});").ok();
            if !led.lhs_field.is_none() {
                let lhs_fld = ctx.names.field_variant(led.lhs_field);
                writeln!(
                    out,
                    "{pad}self.builder.tag_range(lhs_mark, lhs_end, FieldId::{lhs_fld});"
                )
                .ok();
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
            writeln!(out, "{pad}matched_led = true;").ok();
            return;
        }

        writeln!(
            out,
            "{pad}if RECOVERING {{
{pad}    self.speculative_depth += 1;
{pad}}}
{pad}self.bump_known(FieldId::{op_fld_var});"
        )
        .ok();

        emit_pratt_led_rest(out, op_idx, led, id, &rest_lbl, ctx, depth);

        writeln!(
            out,
            "{pad}if RECOVERING {{
{pad}    self.speculative_depth -= 1;
{pad}}}
{pad}if !rest_ok_{id} {{
{pad}    self.rollback_speculative(saved_pos, lhs_end);
{pad}}} else {{"
        )
        .ok();
        if !led.lhs_field.is_none() {
            let lhs_fld = ctx.names.field_variant(led.lhs_field);
            writeln!(
                out,
                "{pad}    self.builder.tag_range(lhs_mark, lhs_end, FieldId::{lhs_fld});"
            )
            .ok();
        }
        let nk_var = ctx
            .names
            .node_kind_variant(led.node_kind)
            .expect("valid NodeKindId");
        writeln!(
            out,
            "{pad}    self.builder.wrap(lhs_mark, NodeKind::{nk_var});"
        )
        .ok();
        if has_nonassoc {
            if led.nonassoc {
                writeln!(out, "{pad}    locked_nonassoc = Some({});", led.tier_id).ok();
            } else {
                writeln!(out, "{pad}    locked_nonassoc = None;").ok();
            }
        }
        writeln!(
            out,
            "{pad}    matched_led = true;
{pad}}}"
        )
        .ok();
        return;
    }

    writeln!(
        out,
        "{pad}if RECOVERING {{
{pad}    self.speculative_depth += 1;
{pad}}}
{pad}let op_ok_{id} = {op_lbl}: {{"
    )
    .ok();
    emit_ops_block(out, &led.op_ops, &op_lbl, ctx, known_first, depth + 1);
    writeln!(
        out,
        "{pad}}};
{pad}if !op_ok_{id} {{
{pad}    if RECOVERING {{
{pad}        self.speculative_depth -= 1;
{pad}    }}
{pad}    self.rollback_speculative(saved_pos, lhs_end);
{pad}}} else {{"
    )
    .ok();

    if led.nonassoc {
        let set_saw = if memoize {
            format!("\n{pad}                saw_nonassoc_recovery = true;")
        } else {
            String::new()
        };
        writeln!(
            out,
            "{pad}    if locked_nonassoc == Some({tier_id}) {{
{pad}        if TRACK_ERRORS {{
{pad}            self.record_nonassoc(saved_pos);
{pad}        }}
{pad}        self.rollback_speculative(saved_pos, lhs_end);
{pad}        if RECOVERING {{
{pad}            self.speculative_depth -= 1;
{pad}            if {speculative_line} == 0 {{
{pad}                self.push_nonassoc_recovery(saved_pos);{set_saw}
{pad}            }}
{pad}        }}
{pad}        break 'led_loop;
{pad}    }}",
            tier_id = led.tier_id
        )
        .ok();
    }

    emit_pratt_led_rest(out, op_idx, led, id, &rest_lbl, ctx, depth + 1);

    writeln!(
        out,
        "{pad}    if RECOVERING {{
{pad}        self.speculative_depth -= 1;
{pad}    }}
{pad}    if !rest_ok_{id} {{
{pad}        self.rollback_speculative(saved_pos, lhs_end);
{pad}    }} else {{"
    )
    .ok();
    if !led.lhs_field.is_none() {
        let lhs_fld = ctx.names.field_variant(led.lhs_field);
        writeln!(
            out,
            "{pad}        self.builder.tag_range(lhs_mark, lhs_end, FieldId::{lhs_fld});"
        )
        .ok();
    }
    let nk_var = ctx
        .names
        .node_kind_variant(led.node_kind)
        .expect("valid NodeKindId");
    writeln!(
        out,
        "{pad}        self.builder.wrap(lhs_mark, NodeKind::{nk_var});"
    )
    .ok();
    if has_nonassoc {
        if led.nonassoc {
            writeln!(out, "{pad}        locked_nonassoc = Some({});", led.tier_id).ok();
        } else {
            writeln!(out, "{pad}        locked_nonassoc = None;").ok();
        }
    }
    writeln!(
        out,
        "{pad}        matched_led = true;
{pad}    }}
{pad}}}"
    )
    .ok();
}

fn emit_pratt_led_rest(
    out: &mut String,
    op_idx: usize,
    led: &crate::plan::PackratPrattLed,
    id: usize,
    rest_lbl: &str,
    ctx: &mut EmitPackratCtx<'_>,
    depth: usize,
) {
    let pad = "    ".repeat(depth);
    match led.kind {
        PrattLedKind::Postfix => {
            writeln!(out, "{pad}let rest_ok_{id} = true;").ok();
        }
        PrattLedKind::Binary => {
            writeln!(out, "{pad}let rest_ok_{id} = {rest_lbl}: {{").ok();
            if !led.rhs_field.is_none() {
                let rhs_fld = ctx.names.field_variant(led.rhs_field);
                writeln!(
                    out,
                    "{pad}    let rhs_m_{id} = self.builder.mark();
{pad}    if !self.parse_pratt_{op_idx}({rbp}) {{
{pad}        break {rest_lbl} false;
{pad}    }}
{pad}    let rhs_end_{id} = self.builder.mark();
{pad}    self.builder.tag_range(rhs_m_{id}, rhs_end_{id}, FieldId::{rhs_fld});
{pad}    true",
                    rbp = led.rbp
                )
                .ok();
            } else {
                writeln!(
                    out,
                    "{pad}    if !self.parse_pratt_{op_idx}({rbp}) {{
{pad}        break {rest_lbl} false;
{pad}    }}
{pad}    true",
                    rbp = led.rbp
                )
                .ok();
            }
            writeln!(out, "{pad}}};").ok();
        }
        PrattLedKind::Ternary => {
            writeln!(out, "{pad}let rest_ok_{id} = {rest_lbl}: {{").ok();
            if !led.mid_field.is_none() {
                let mid_fld = ctx.names.field_variant(led.mid_field);
                writeln!(
                    out,
                    "{pad}    let mid_m_{id} = self.builder.mark();
{pad}    if !self.parse_pratt_{op_idx}(0) {{
{pad}        break {rest_lbl} false;
{pad}    }}
{pad}    let mid_end_{id} = self.builder.mark();
{pad}    self.builder.tag_range(mid_m_{id}, mid_end_{id}, FieldId::{mid_fld});"
                )
                .ok();
            } else {
                writeln!(
                    out,
                    "{pad}    if !self.parse_pratt_{op_idx}(0) {{
{pad}        break {rest_lbl} false;
{pad}    }}"
                )
                .ok();
            }
            let mut open_nodes = Vec::new();
            let mut kf_none = None;
            let div = emit_ops_inner(
                out,
                &led.second_ops,
                rest_lbl,
                ctx,
                &mut open_nodes,
                &mut kf_none,
                depth + 1,
            );
            if !div {
                if !led.rhs_field.is_none() {
                    let rhs_fld = ctx.names.field_variant(led.rhs_field);
                    writeln!(
                        out,
                        "{pad}    let rhs_m_{id} = self.builder.mark();
{pad}    if !self.parse_pratt_{op_idx}({rbp}) {{
{pad}        break {rest_lbl} false;
{pad}    }}
{pad}    let rhs_end_{id} = self.builder.mark();
{pad}    self.builder.tag_range(rhs_m_{id}, rhs_end_{id}, FieldId::{rhs_fld});
{pad}    true",
                        rbp = led.rbp
                    )
                    .ok();
                } else {
                    writeln!(
                        out,
                        "{pad}    if !self.parse_pratt_{op_idx}({rbp}) {{
{pad}        break {rest_lbl} false;
{pad}    }}
{pad}    true",
                        rbp = led.rbp
                    )
                    .ok();
                }
            }
            writeln!(out, "{pad}}};").ok();
        }
    }
}

fn emit_pratt_fn(
    out: &mut String,
    op_id: OpRuleId,
    pratt: &PackratPrattPlan,
    memoize: bool,
    ctx: &mut EmitPackratCtx<'_>,
) {
    let idx = op_id.index();
    let op_u32 = op_id.as_u32();
    let min_bp_param = if pratt.led.is_empty() {
        "_min_bp: u8"
    } else {
        "min_bp: u8"
    };
    let bp_arg = if pratt.led.is_empty() { "0" } else { "min_bp" };

    if memoize {
        writeln!(
            out,
            "        fn parse_pratt_{idx}(&mut self, {min_bp_param}) -> bool {{
            let start_pos = self.pos;
            let lhs_mark = self.builder.mark();
            let errors_before = if RECOVERING {{ self.errors.len() }} else {{ 0 }};

            if self.backtracked && self.can_use_memo(errors_before) {{
                if let Some(key) = memo_pratt_key({op_u32}, {bp_arg}, start_pos) {{
                    if let Some(hit) = self.memo.get(key) {{
                        return self.apply_memo_hit(hit);
                    }}
                }}
            }}"
        )
        .ok();
    } else {
        writeln!(
            out,
            "        fn parse_pratt_{idx}(&mut self, {min_bp_param}) -> bool {{
            let start_pos = self.pos;
            let lhs_mark = self.builder.mark();"
        )
        .ok();
    }

    let total_nud = pratt.prefix.len() + pratt.atoms.len();
    if total_nud == 0 {
        if memoize {
            writeln!(
                out,
                "            let _ = lhs_mark;
            if !self.backtracked {{
                self.activate_memo();
            }}
            if self.can_use_memo(errors_before) {{
                if let Some(key) = memo_pratt_key({op_u32}, {bp_arg}, start_pos) {{
                    self.memo.insert(key, MemoResult::Fail);
                }}
            }}
            false
        }}"
            )
            .ok();
        } else {
            writeln!(
                out,
                "            let _ = (start_pos, lhs_mark);
            false
        }}"
            )
            .ok();
        }
        return;
    }

    let mut nud_infos: Vec<(bool, FixedBitSet)> = Vec::with_capacity(total_nud);
    for p in &pratt.prefix {
        nud_infos.push(ctx.first1.ops_info(&p.head_ops));
    }
    for a in &pratt.atoms {
        nud_infos.push(ctx.first1.ops_info(&a.ops));
    }
    let can_dispatch_nud =
        ctx.first1.num_terms > 0 && nud_infos.iter().all(|(n, f)| !n && f.count_ones(..) > 0);

    if can_dispatch_nud {
        let firsts: Vec<FixedBitSet> = nud_infos.into_iter().map(|(_, f)| f).collect();
        let (groups, all_expected) = group_arms_by_first1(&firsts, ctx.first1.num_terms);
        if !groups.is_empty() {
            writeln!(out, "            let nud_matched = match self.cur {{").ok();
            for (gi, (arm_list, toks)) in groups.iter().enumerate() {
                let pat = format_tok_pattern(ctx.names, toks);
                let kf = (toks.len() == 1).then(|| TermId(toks[0] as u32));
                if arm_list.len() == 1 {
                    let arm_idx = arm_list[0];
                    let id = ctx.next_id();
                    let lbl = format!("'nud_{id}");
                    writeln!(
                        out,
                        "                {pat} => {{
                    let ok = {lbl}: {{"
                    )
                    .ok();
                    emit_pratt_nud_arm(out, idx, arm_idx, pratt, &lbl, ctx, kf, 6);
                    writeln!(
                        out,
                        "                    }};
                    if !ok {{
                        self.rollback(start_pos, lhs_mark);
                    }}
                    ok
                }}"
                    )
                    .ok();
                } else {
                    writeln!(
                        out,
                        "                {pat} => {{
                    let mut sub_ok = false;"
                    )
                    .ok();
                    for (k, &arm_idx) in arm_list.iter().enumerate() {
                        let is_last = k + 1 == arm_list.len();
                        let id = ctx.next_id();
                        let lbl = format!("'nud_{id}");
                        let cond_open = if k > 0 {
                            "                    if !sub_ok {\n"
                        } else {
                            ""
                        };
                        let pad = if k > 0 {
                            "                        "
                        } else {
                            "                    "
                        };
                        let depth = if k > 0 { 6 } else { 5 };
                        if !cond_open.is_empty() {
                            out.push_str(cond_open);
                        }
                        if !is_last {
                            writeln!(
                                out,
                                "{pad}if RECOVERING {{
{pad}    self.speculative_depth += 1;
{pad}}}"
                            )
                            .ok();
                        }
                        writeln!(out, "{pad}let nud_ok_{gi}_{k} = {lbl}: {{").ok();
                        emit_pratt_nud_arm(out, idx, arm_idx, pratt, &lbl, ctx, kf, depth + 1);
                        writeln!(out, "{pad}}};").ok();
                        if !is_last {
                            writeln!(
                                out,
                                "{pad}if RECOVERING {{
{pad}    self.speculative_depth -= 1;
{pad}}}"
                            )
                            .ok();
                        }
                        writeln!(
                            out,
                            "{pad}if nud_ok_{gi}_{k} {{
{pad}    sub_ok = true;
{pad}}} else {{
{pad}    self.rollback_speculative(start_pos, lhs_mark);
{pad}}}"
                        )
                        .ok();
                        if k > 0 {
                            writeln!(out, "                    }}").ok();
                        }
                    }
                    writeln!(out, "                    sub_ok\n                }}").ok();
                }
            }
            let exp = format_u16_slice_literal(&all_expected);
            writeln!(
                out,
                "                _ => {{
                    if TRACK_ERRORS {{
                        self.record_expected_slice({exp});
                    }}
                    false
                }}
            }};"
            )
            .ok();
        } else {
            emit_pratt_nud_linear(out, idx, pratt, ctx);
        }
    } else {
        emit_pratt_nud_linear(out, idx, pratt, ctx);
    }

    if memoize {
        writeln!(
            out,
            "            if !nud_matched {{
                if !self.backtracked {{
                    self.activate_memo();
                }}
                if self.can_use_memo(errors_before) {{
                    if let Some(key) = memo_pratt_key({op_u32}, {bp_arg}, start_pos) {{
                        self.memo.insert(key, MemoResult::Fail);
                    }}
                }}
                return false;
            }}"
        )
        .ok();
    } else {
        writeln!(
            out,
            "            if !nud_matched {{
                return false;
            }}"
        )
        .ok();
    }

    if !pratt.led.is_empty() {
        let has_nonassoc = pratt.led.iter().any(|l| l.nonassoc);
        if has_nonassoc {
            writeln!(
                out,
                "            let mut locked_nonassoc: Option<u16> = None;"
            )
            .ok();
            if memoize {
                writeln!(out, "            let mut saw_nonassoc_recovery = false;").ok();
            }
        }
        writeln!(out, "            'led_loop: loop {{").ok();
        writeln!(
            out,
            "                let saved_pos = self.pos;
                let lhs_end = self.builder.mark();
                let mut matched_led = false;"
        )
        .ok();
        if has_nonassoc {
            writeln!(
                out,
                "                let speculative_depth_before_led = self.speculative_depth;"
            )
            .ok();
        }

        let led_infos: Vec<(bool, FixedBitSet)> = pratt
            .led
            .iter()
            .map(|l| ctx.first1.ops_info(&l.op_ops))
            .collect();
        let can_dispatch_led =
            ctx.first1.num_terms > 0 && led_infos.iter().all(|(n, f)| !n && f.count_ones(..) > 0);

        let mut used_led_dispatch = false;
        let firsts: Vec<FixedBitSet> = led_infos.into_iter().map(|(_, f)| f).collect();
        if can_dispatch_led {
            let (groups, _) = group_arms_by_first1(&firsts, ctx.first1.num_terms);
            if !groups.is_empty() {
                used_led_dispatch = true;
                writeln!(out, "                match self.cur {{").ok();
                for (arm_list, toks) in &groups {
                    let pat = format_tok_pattern(ctx.names, toks);
                    let kf = (toks.len() == 1).then(|| TermId(toks[0] as u32));
                    writeln!(out, "                    {pat} => {{").ok();
                    for (k, &led_idx) in arm_list.iter().enumerate() {
                        let lbp = pratt.led[led_idx].lbp;
                        let cond = if k == 0 {
                            format!("{lbp} >= min_bp")
                        } else {
                            format!("!matched_led && {lbp} >= min_bp")
                        };
                        writeln!(out, "                        if {cond} {{").ok();
                        emit_pratt_led_arm(
                            out,
                            idx,
                            led_idx,
                            pratt,
                            has_nonassoc,
                            memoize,
                            ctx,
                            kf,
                            7,
                        );
                        writeln!(out, "                        }}").ok();
                    }
                    writeln!(out, "                    }}").ok();
                }
                writeln!(
                    out,
                    "                    _ => {{}}
                }}"
                )
                .ok();
            } else {
                emit_pratt_led_linear(out, idx, pratt, has_nonassoc, memoize, ctx);
            }
        } else {
            emit_pratt_led_linear(out, idx, pratt, has_nonassoc, memoize, ctx);
        }

        if used_led_dispatch {
            writeln!(out, "                if !matched_led {{").ok();
            writeln!(out, "                    if TRACK_ERRORS {{").ok();
            for (led_idx, led) in pratt.led.iter().enumerate() {
                let ltoks: Vec<u16> = firsts[led_idx].ones().map(|t| t as u16).collect();
                if !ltoks.is_empty() {
                    let lexp = format_u16_slice_literal(&ltoks);
                    writeln!(
                        out,
                        "                        if {} >= min_bp {{ self.record_expected_slice({lexp}); }}",
                        led.lbp
                    )
                    .ok();
                }
            }
            writeln!(
                out,
                "                    }}
                    break 'led_loop;
                }}
                if self.pos == saved_pos {{
                    break 'led_loop;
                }}
            }}"
            )
            .ok();
        } else {
            writeln!(
                out,
                "                if !matched_led || self.pos == saved_pos {{
                    break 'led_loop;
                }}
            }}"
            )
            .ok();
        }

        if memoize {
            if has_nonassoc {
                writeln!(
                    out,
                    "            if self.backtracked && !saw_nonassoc_recovery && self.can_use_memo(errors_before) {{
                if let Some(key) = memo_pratt_key({op_u32}, {bp_arg}, start_pos) {{
                    self.store_memo_success(key, lhs_mark);
                }}
            }}
            true
        }}"
                )
                .ok();
            } else {
                writeln!(
                    out,
                    "            if self.backtracked && self.can_use_memo(errors_before) {{
                if let Some(key) = memo_pratt_key({op_u32}, {bp_arg}, start_pos) {{
                    self.store_memo_success(key, lhs_mark);
                }}
            }}
            true
        }}"
                )
                .ok();
            }
        } else {
            writeln!(
                out,
                "            true
        }}"
            )
            .ok();
        }
    } else if memoize {
        writeln!(
            out,
            "            if self.backtracked && self.can_use_memo(errors_before) {{
                if let Some(key) = memo_pratt_key({op_u32}, {bp_arg}, start_pos) {{
                    self.store_memo_success(key, lhs_mark);
                }}
            }}
            true
        }}"
        )
        .ok();
    } else {
        writeln!(
            out,
            "            true
        }}"
        )
        .ok();
    }
}

fn emit_pratt_nud_linear(
    out: &mut String,
    op_idx: usize,
    pratt: &PackratPrattPlan,
    ctx: &mut EmitPackratCtx<'_>,
) {
    let total_nud = pratt.prefix.len() + pratt.atoms.len();
    writeln!(out, "            let mut nud_matched = false;").ok();
    for nud_idx in 0..total_nud {
        let is_last = nud_idx + 1 == total_nud;
        let id = ctx.next_id();
        let lbl = format!("'nud_{id}");
        if nud_idx > 0 {
            writeln!(out, "            if !nud_matched {{").ok();
        }
        let pad = if nud_idx > 0 {
            "                "
        } else {
            "            "
        };
        let depth = if nud_idx > 0 { 4 } else { 3 };
        if !is_last {
            writeln!(
                out,
                "{pad}if RECOVERING {{
{pad}    self.speculative_depth += 1;
{pad}}}"
            )
            .ok();
        }
        writeln!(out, "{pad}let nud_ok_{id} = {lbl}: {{").ok();
        emit_pratt_nud_arm(out, op_idx, nud_idx, pratt, &lbl, ctx, None, depth + 1);
        writeln!(out, "{pad}}};").ok();
        if !is_last {
            writeln!(
                out,
                "{pad}if RECOVERING {{
{pad}    self.speculative_depth -= 1;
{pad}}}"
            )
            .ok();
        }
        writeln!(
            out,
            "{pad}if nud_ok_{id} {{
{pad}    nud_matched = true;
{pad}}} else {{
{pad}    self.rollback_speculative(start_pos, lhs_mark);
{pad}}}"
        )
        .ok();
        if nud_idx > 0 {
            writeln!(out, "            }}").ok();
        }
    }
}

fn emit_pratt_led_linear(
    out: &mut String,
    op_idx: usize,
    pratt: &PackratPrattPlan,
    has_nonassoc: bool,
    memoize: bool,
    ctx: &mut EmitPackratCtx<'_>,
) {
    for (li, led) in pratt.led.iter().enumerate() {
        let cond = if li == 0 {
            format!("{} >= min_bp", led.lbp)
        } else {
            format!("!matched_led && {} >= min_bp", led.lbp)
        };
        writeln!(out, "                if {cond} {{").ok();
        emit_pratt_led_arm(out, op_idx, li, pratt, has_nonassoc, memoize, ctx, None, 5);
        writeln!(out, "                }}").ok();
    }
}

#[cfg(test)]
mod tests {
    use std::path::Path;
    use std::process::Command;

    use crate::cst::format_sexpr;
    use crate::emit::rust::emit_rust;
    use crate::interpret::parse;
    use crate::plan::{CompiledGrammar, EngineKind};
    use crate::span::MemorySourceProvider;

    fn compile_grammar(src: &str, engine: EngineKind) -> CompiledGrammar {
        crate::compile_source(
            "test",
            "test.ehwaz",
            src,
            engine,
            &MemorySourceProvider::new(),
        )
        .unwrap_or_else(|(files, diags)| {
            panic!(
                "grammar compile failed for {engine:?}:\n{}",
                diags.render_human(&files, false)
            )
        })
    }

    fn rustc_check_lib_and_empty_bin(dir: &Path, parser_src: &str, tag: &str) {
        let lib_rs = dir.join(format!("{tag}_lib.rs"));
        std::fs::write(&lib_rs, parser_src).expect("write parser lib");
        let lib_out = dir.join(format!("lib{tag}.rlib"));
        let status = Command::new("rustc")
            .args(["--edition", "2024", "--crate-type", "lib", "-D", "warnings"])
            .arg(&lib_rs)
            .arg("-o")
            .arg(&lib_out)
            .output()
            .expect("invoke rustc lib");
        assert!(
            status.status.success(),
            "rustc --crate-type lib failed for {tag}:\n{}",
            String::from_utf8_lossy(&status.stderr)
        );

        let bin_rs = dir.join(format!("{tag}_empty_bin.rs"));
        std::fs::write(&bin_rs, format!("{parser_src}\nfn main() {{}}\n")).expect("write bin");
        let bin_out = dir.join(format!("{tag}_empty_bin"));
        let status_bin = Command::new("rustc")
            .args(["--edition", "2024", "--crate-type", "bin", "-D", "warnings"])
            .arg(&bin_rs)
            .arg("-o")
            .arg(&bin_out)
            .output()
            .expect("invoke rustc empty bin");
        assert!(
            status_bin.status.success(),
            "rustc --crate-type bin failed for {tag}:\n{}",
            String::from_utf8_lossy(&status_bin.stderr)
        );
    }

    fn run_driver(dir: &Path, parser_src: &str, driver_body: &str, tag: &str) -> String {
        let driver_rs = dir.join(format!("{tag}_driver.rs"));
        std::fs::write(&driver_rs, format!("{parser_src}\n{driver_body}")).expect("write driver");
        let exe = dir.path_join_exe(dir, tag);
        let compile_out = Command::new("rustc")
            .args(["--edition", "2024", "--crate-type", "bin", "-D", "warnings"])
            .arg(&driver_rs)
            .arg("-o")
            .arg(&exe)
            .output()
            .expect("invoke rustc driver");
        assert!(
            compile_out.status.success(),
            "rustc driver failed for {tag}:\n{}",
            String::from_utf8_lossy(&compile_out.stderr)
        );

        let run_out = Command::new(&exe).output().expect("run driver");
        assert!(
            run_out.status.success(),
            "driver failed for {tag}:\nstdout: {}\nstderr: {}",
            String::from_utf8_lossy(&run_out.stdout),
            String::from_utf8_lossy(&run_out.stderr)
        );
        String::from_utf8(run_out.stdout).expect("utf-8 stdout")
    }

    trait DirExt {
        fn path_join_exe(&self, dir: &Path, tag: &str) -> std::path::PathBuf;
    }
    impl DirExt for Path {
        fn path_join_exe(&self, dir: &Path, tag: &str) -> std::path::PathBuf {
            dir.join(format!("{tag}_driver"))
        }
    }

    #[test]
    fn emits_self_contained_packrat_with_pratt_parity_and_zero_deps() {
        let grammar = r#"
            use std.ascii.IDENT
            use std.num.UINT
            use std.ws.WHITESPACE
            use std.comment.C_LINE

            skip WHITESPACE
            trivia C_LINE

            start program = stmts:stmt* ;

            stmt = "let" name:IDENT "=" value:expr ";" -> Let
                 | value:expr ";" -> Expr ;

            expr = UINT -> Int
                 | IDENT -> Var
                 | "(" inner:expr ")" -> Paren
                 > postfix
                   callee:expr "(" (args:expr ("," args:expr)*)? ")" -> Call
                 | arr:expr "[" idx:expr "]" -> Index
                 > right
                   lhs:expr "^" rhs:expr -> Pow
                 > prefix
                   "-" operand:expr -> Neg
                 > left
                   lhs:expr "*" rhs:expr -> Mul
                 | lhs:expr "/" rhs:expr -> Div
                 > left
                   lhs:expr "+" rhs:expr -> Add
                 | lhs:expr "-" rhs:expr -> Sub
                 > nonassoc
                   lhs:expr "<" rhs:expr -> Lt
                 | lhs:expr "<=" rhs:expr -> Le
                 > right
                   cond:expr "?" then_val:expr ":" else_val:expr -> Ternary ;
        "#;

        let pk = compile_grammar(grammar, EngineKind::Packrat);
        let ll = compile_grammar(grammar, EngineKind::Ll);
        let lr = compile_grammar(grammar, EngineKind::Lalr);

        let emitted = emit_rust(&pk).expect("emit_rust succeeds for Packrat");
        assert!(
            !emitted.contains("rustc_hash"),
            "generated code must have zero external dependencies"
        );
        assert!(
            emitted.contains("mod packrat_rt"),
            "runtime structs must live inside private mod packrat_rt"
        );

        let dir = tempfile::tempdir().expect("tempdir");
        rustc_check_lib_and_empty_bin(dir.path(), &emitted, "pk_pratt");

        let sample = "// header\nlet x = -2^2 + 3 * 4; -2^-3^4; a < b ? f(1, 2)[0] : 2^-3;";
        let interp_pk = format_sexpr(&parse(&pk, sample).unwrap(), &pk.hir, &pk.schema);
        let interp_ll = format_sexpr(&parse(&ll, sample).unwrap(), &ll.hir, &ll.schema);
        let interp_lr = format_sexpr(&parse(&lr, sample).unwrap(), &lr.hir, &lr.schema);
        assert_eq!(interp_pk, interp_ll);
        assert_eq!(interp_pk, interp_lr);

        let driver = format!(
            r#"
fn main() {{
    let input = {sample:?};
    let parsed = parse(input).expect("parses cleanly");
    assert_eq!(parsed.tree().format_sexpr(), {interp_pk:?});

    // Nonassoc rejection
    let na = parse("a < b < c;").expect_err("nonassoc must fail");
    assert_eq!(na.code, "E_PARSE_NONASSOC");

    // Recovery with max_errors = 0 literally respected
    let r0 = parse_recovering("let x = ; let y = 🚀;", RecoveryOptions {{ max_errors: 0 }});
    assert!(!r0.has_errors(), "max_errors = 0 must emit 0 errors");

    // Recovery on malformed statements
    let rep = parse_recovering("let x = ; let y = 2; a < b < c;", RecoveryOptions::default());
    assert!(rep.has_errors());
    let s = rep.tree().format_sexpr();
    assert!(s.contains("Error"));
    assert!(s.contains("StmtLet"));
}}
"#
        );
        run_driver(dir.path(), &emitted, &driver, "pk_pratt");
    }

    #[test]
    fn emits_backtracking_cast_generic_and_depth30_pathological() {
        let dir = tempfile::tempdir().expect("tempdir");

        // 1. Backtracking Pratt (prefix cast vs atom paren, generic call vs less-than) + OpStruct
        let bt_grammar = r#"
            use std.ascii.IDENT
            use std.num.UINT
            use std.ws.WHITESPACE
            skip WHITESPACE

            start top = expr -> Expr | "noop" -> Noop ;
            expr = val:UINT
                 | name:IDENT
                 | "(" inner:expr ")"
                 > postfix
                   callee:expr "<" targs:IDENT ("," targs:IDENT)* ">" "(" args:expr? ")"
                 > prefix
                   "(" ty:IDENT ")" operand:expr
                 > nonassoc
                   lhs:expr "<" rhs:expr ;
        "#;
        let bt_pk = compile_grammar(bt_grammar, EngineKind::Packrat);
        let bt_emitted = emit_rust(&bt_pk).expect("emit_rust succeeds");
        rustc_check_lib_and_empty_bin(dir.path(), &bt_emitted, "pk_bt");

        let s_gen = format_sexpr(
            &parse(&bt_pk, "f<A, B>(1)").unwrap(),
            &bt_pk.hir,
            &bt_pk.schema,
        );
        let s_lt = format_sexpr(&parse(&bt_pk, "f < A").unwrap(), &bt_pk.hir, &bt_pk.schema);
        let s_cast = format_sexpr(
            &parse(&bt_pk, "(T) x < y").unwrap(),
            &bt_pk.hir,
            &bt_pk.schema,
        );
        let s_par = format_sexpr(
            &parse(&bt_pk, "(x) < y").unwrap(),
            &bt_pk.hir,
            &bt_pk.schema,
        );

        let bt_driver = format!(
            r#"
fn main() {{
    assert_eq!(parse("f<A, B>(1)").unwrap().tree().format_sexpr(), {s_gen:?});
    assert_eq!(parse("f < A").unwrap().tree().format_sexpr(), {s_lt:?});
    assert_eq!(parse("(T) x < y").unwrap().tree().format_sexpr(), {s_cast:?});
    assert_eq!(parse("(x) < y").unwrap().tree().format_sexpr(), {s_par:?});
}}
"#
        );
        run_driver(dir.path(), &bt_emitted, &bt_driver, "pk_bt");

        // 2. Pathological exponential-backtracking grammar at depth 30 + minimal empty grammar
        let path_grammar = r#"
            start entry = a ;
            a = "(" a ")" "x" -> X
              | "(" a ")" "y" -> Y
              | "z" -> Z ;
        "#;
        let path_pk = compile_grammar(path_grammar, EngineKind::Packrat);
        let path_emitted = emit_rust(&path_pk).expect("emit_rust succeeds");
        rustc_check_lib_and_empty_bin(dir.path(), &path_emitted, "pk_path");

        let depth = 30usize;
        let mut input = "(".repeat(depth);
        input.push('z');
        input.push_str(&")y".repeat(depth));
        let path_expected = format_sexpr(
            &parse(&path_pk, &input).unwrap(),
            &path_pk.hir,
            &path_pk.schema,
        );
        let path_driver = format!(
            r#"
fn main() {{
    let t0 = std::time::Instant::now();
    let parsed = parse({input:?}).expect("depth-30 parses");
    assert!(t0.elapsed().as_secs_f64() < 1.0);
    assert_eq!(parsed.tree().format_sexpr(), {path_expected:?});
}}
"#
        );
        run_driver(dir.path(), &path_emitted, &path_driver, "pk_path");

        // 3. Minimal empty grammar (no trivia, no terminals, no fields, no pratt)
        let empty_pk = compile_grammar("start empty = ;", EngineKind::Packrat);
        let empty_emitted = emit_rust(&empty_pk).expect("emit_rust empty");
        rustc_check_lib_and_empty_bin(dir.path(), &empty_emitted, "pk_empty");
        run_driver(
            dir.path(),
            &empty_emitted,
            r#"
fn main() {
    let parsed = parse("").expect("empty parses");
    assert_eq!(parsed.tree().format_sexpr(), "(Empty)");
    assert!(parse("x").is_err());
}
"#,
            "pk_empty",
        );

        // 4. Rust keywords escaped in AST but raw in format_sexpr, plus non-trivia recovery
        let kw_grammar = r#"
            use std.ws.WHITESPACE
            skip WHITESPACE

            start match = items:fn* ;
            fn = "fn" type:IDENT in:IDENT self:self node:IDENT ";" -> Self
               | type -> Type ;
            type = "type" match:IDENT ";" ;
            self = "self" | "other" ;
            IDENT = /[a-z]+/ ;
        "#;
        let kw_pk = compile_grammar(kw_grammar, EngineKind::Packrat);
        let kw_emitted = emit_rust(&kw_pk).expect("emit_rust keywords");
        rustc_check_lib_and_empty_bin(dir.path(), &kw_emitted, "pk_kw");
        run_driver(
            dir.path(),
            &kw_emitted,
            r#"
fn main() {
    let parsed = parse("fn alpha beta self gamma; type delta;").expect("kw parses");
    assert_eq!(
        parsed.tree().format_sexpr(),
        "(Match items=(FnSelf \"fn\" type=\"alpha\" in=\"beta\" self=(Self \"self\") node=\"gamma\" \";\") items=(Type \"type\" match=\"delta\" \";\"))"
    );
    let r0 = parse_recovering("fn 🚀;", RecoveryOptions { max_errors: 0 });
    assert!(!r0.has_errors());
    let r_bad = parse_recovering("fn alpha; type delta;", RecoveryOptions::default());
    assert!(r_bad.has_errors());
    let s = r_bad.tree().format_sexpr();
    assert!(s.contains("Error"));
    assert!(s.contains("Type"));
}
"#,
            "pk_kw",
        );
    }

    #[test]
    fn emits_strict_parse_error_and_recovery_parity() {
        let dir = tempfile::tempdir().expect("tempdir");
        let grammar = r#"
            use std.ws.WHITESPACE
            use std.num.UINT
            skip WHITESPACE

            start stmt = val:expr ";" -> Stmt ;
            expr = "(" inner:expr ")"            -> Paren
                 | val:UINT                      -> Int
                 > right lhs:expr "^" rhs:expr   -> Pow
                 > left lhs:expr "*" rhs:expr    -> Mul
                 > nonassoc lhs:expr "<" rhs:expr -> Lt
                 > left lhs:expr "+" rhs:expr    -> Add ;
        "#;
        let compiled = compile_grammar(grammar, EngineKind::Packrat);
        let emitted = emit_rust(&compiled).expect("emit_rust succeeds");
        rustc_check_lib_and_empty_bin(dir.path(), &emitted, "pk_err_parity");

        // Compare strict error metadata (`code`, `start`, `end`, `expected`, `rules`) and
        // recovering error counts (`max_errors: 0` & default) with the reference interpreter.
        let e_unexp_nud = parse(&compiled, "1 * + 2 ;").unwrap_err();
        let e_unexp_led = parse(&compiled, "1 )").unwrap_err();
        let e_nonassoc = parse(&compiled, "1 < 2 < 3 ;").unwrap_err();
        let e_trailing = parse(&compiled, "1 ; 2").unwrap_err();
        assert_eq!(e_unexp_nud.code, "E_PARSE_UNEXPECTED");
        assert_eq!(e_unexp_led.code, "E_PARSE_UNEXPECTED");
        assert_eq!(e_nonassoc.code, "E_PARSE_NONASSOC");
        assert_eq!(e_trailing.code, "E_PARSE_TRAILING");

        let rec_zero = crate::interpret::parse_recovering(
            &compiled,
            "1 * + 2 < 3 < 4",
            crate::interpret::RecoveryOptions { max_errors: 0 },
        );
        let rec_def = crate::interpret::parse_recovering(
            &compiled,
            "1 < 2 < 3 ; 4 5",
            crate::interpret::RecoveryOptions::default(),
        );
        assert!(rec_zero.errors.is_empty());

        let driver = format!(
            r#"
fn main() {{
    let e_nud = parse("1 * + 2 ;").unwrap_err();
    assert_eq!(e_nud.code, {c_nud:?});
    assert_eq!((e_nud.start, e_nud.end), ({s_nud}, {e_nud_end}));
    assert_eq!(e_nud.expected.iter().map(String::as_str).collect::<Vec<_>>(), {exp_nud:?});
    assert_eq!(e_nud.rules.iter().map(String::as_str).collect::<Vec<_>>(), {r_nud:?});

    let e_led = parse("1 )").unwrap_err();
    assert_eq!(e_led.code, {c_led:?});
    assert_eq!((e_led.start, e_led.end), ({s_led}, {e_led_end}));
    assert_eq!(e_led.expected.iter().map(String::as_str).collect::<Vec<_>>(), {exp_led:?});
    assert_eq!(e_led.rules.iter().map(String::as_str).collect::<Vec<_>>(), {r_led:?});

    let e_na = parse("1 < 2 < 3 ;").unwrap_err();
    assert_eq!(e_na.code, {c_na:?});
    assert_eq!((e_na.start, e_na.end), ({s_na}, {e_na_end}));
    assert!(e_na.expected.is_empty());
    assert_eq!(e_na.rules.iter().map(String::as_str).collect::<Vec<_>>(), {r_na:?});

    let e_tr = parse("1 ; 2").unwrap_err();
    assert_eq!(e_tr.code, {c_tr:?});
    assert_eq!((e_tr.start, e_tr.end), ({s_tr}, {e_tr_end}));
    assert_eq!(e_tr.expected, vec!["<EOF>"]);
    assert_eq!(e_tr.rules.iter().map(String::as_str).collect::<Vec<_>>(), {r_tr:?});

    let r0 = parse_recovering("1 * + 2 < 3 < 4", RecoveryOptions {{ max_errors: 0 }});
    assert!(!r0.has_errors());
    assert!(r0.errors().is_empty());

    let r_def = parse_recovering("1 < 2 < 3 ; 4 5", RecoveryOptions::default());
    assert_eq!(r_def.errors().len(), {rec_def_len});
    assert_eq!(r_def.errors()[0].code, {rec_def_code0:?});
}}
"#,
            c_nud = e_unexp_nud.code,
            s_nud = e_unexp_nud.start,
            e_nud_end = e_unexp_nud.end,
            exp_nud = e_unexp_nud.expected,
            r_nud = e_unexp_nud.rules,
            c_led = e_unexp_led.code,
            s_led = e_unexp_led.start,
            e_led_end = e_unexp_led.end,
            exp_led = e_unexp_led.expected,
            r_led = e_unexp_led.rules,
            c_na = e_nonassoc.code,
            s_na = e_nonassoc.start,
            e_na_end = e_nonassoc.end,
            r_na = e_nonassoc.rules,
            c_tr = e_trailing.code,
            s_tr = e_trailing.start,
            e_tr_end = e_trailing.end,
            r_tr = e_trailing.rules,
            rec_def_len = rec_def.errors.len(),
            rec_def_code0 = rec_def.errors[0].code,
        );
        run_driver(dir.path(), &emitted, &driver, "pk_err_parity");
    }

    #[test]
    fn selective_memo_pruning_and_adversarial_right_assoc_pratt_invalid_input() {
        let dir = tempfile::tempdir().expect("tempdir");

        // 1. Disjoint LL(1) JSON grammar emits zero MemoTable.
        let json_grammar = r#"
            use std.json.{NUMBER, STRING, WHITESPACE}
            skip WHITESPACE
            start value = object -> Obj | array -> Arr | raw:STRING -> Str | raw:NUMBER -> Num | "true" -> True | "false" -> False | "null" -> Null ;
            object = "{" (pairs:pair ("," pairs:pair)*)? "}" ;
            pair = key:STRING ":" val:value ;
            array = "[" (items:value ("," items:value)*)? "]" ;
        "#;
        let json_pk = compile_grammar(json_grammar, EngineKind::Packrat);
        let json_emitted = emit_rust(&json_pk).expect("emit json");
        assert!(
            !json_emitted.contains("struct MemoTable"),
            "disjoint LL(1) JSON grammar should omit MemoTable entirely"
        );
        rustc_check_lib_and_empty_bin(dir.path(), &json_emitted, "pk_json_nomemo");

        // 2. TS-arrow grammar memoizes ONLY `expr` (dominator-pruning `params` & `group`).
        let arrow_grammar = r#"
            use std.ascii.IDENT
            use std.ws.WHITESPACE
            skip WHITESPACE
            start program = items:stmt* ;
            stmt = value:expr ";" ;
            expr = "(" params ")" "=>" body:expr -> Arrow
                 | "(" group ")"                 -> Paren
                 | IDENT                         -> Var ;
            params = args:IDENT ("," args:IDENT)* ;
            group = items:expr ("," items:expr)* ;
        "#;
        let arrow_pk = compile_grammar(arrow_grammar, EngineKind::Packrat);
        let arrow_emitted = emit_rust(&arrow_pk).expect("emit arrow");
        assert!(arrow_emitted.contains("struct MemoTable"));
        let memo_rule_calls = arrow_emitted.matches("= memo_rule_key(").count();
        assert_eq!(
            memo_rule_calls, 2,
            "only `expr` should emit memo_rule_key (1 entry + 1 exit), got {memo_rule_calls}"
        );
        rustc_check_lib_and_empty_bin(dir.path(), &arrow_emitted, "pk_arrow_dom");

        // 3. Adversarial invalid right-associative Pratt input (`a = a = ... = (a + a` at depth 40)
        // must fail fast in O(N) time without exponential re-parsing.
        let pratt_grammar = r#"
            use std.ascii.IDENT
            use std.ws.WHITESPACE
            skip WHITESPACE
            start stmt = val:expr ";" ;
            expr = IDENT -> Var
                 | "(" inner:expr ")" -> Group
                 > left lhs:expr "+" rhs:expr -> Add
                 > right lhs:expr "=" rhs:expr -> Assign ;
        "#;
        let pratt_pk = compile_grammar(pratt_grammar, EngineKind::Packrat);
        let pratt_emitted = emit_rust(&pratt_pk).expect("emit pratt");
        assert!(pratt_emitted.contains("struct MemoTable"));
        assert_eq!(
            pratt_emitted.matches("= memo_rule_key(").count(),
            0,
            "statement wrapper rule should not be memoized"
        );
        rustc_check_lib_and_empty_bin(dir.path(), &pratt_emitted, "pk_adv_pratt");

        let mut adv_input = String::new();
        for _ in 0..40 {
            adv_input.push_str("a = ");
        }
        adv_input.push_str("(a + (a + (a + a");

        let driver = format!(
            r#"
fn main() {{
    let ok = parse("a = b = (c + d);").expect("valid parses");
    assert!(ok.tree().format_sexpr().contains("Assign"));

    let t0 = std::time::Instant::now();
    let err = parse({adv_input:?}).expect_err("invalid input must fail");
    assert!(t0.elapsed().as_secs_f64() < 1.0, "adversarial right-assoc input took too long");
    assert_eq!(err.code, "E_PARSE_UNEXPECTED");
}}
"#
        );
        run_driver(dir.path(), &pratt_emitted, &driver, "pk_adv_pratt");
    }
}
