use std::collections::VecDeque;

use fixedbitset::FixedBitSet;

use crate::analysis::GrammarFacts;
use crate::arena::{ExprId, Idx, OpRuleId, RuleId};
use crate::hir::{Associativity, ExprKind, Hir, OpForm, RuleBody, TierKind};

/// Compute grammar-wide dataflow facts (`nullable`, `productive`, `reachable`,
/// `first1`, `follow1`, and `left_recursive_cycles`) over `hir`.
pub fn compute_facts(hir: &Hir) -> GrammarFacts {
    let num_rules = hir.rules.len();
    let eof_bit = hir.terminals.len();
    let term_bits = eof_bit + 1;

    let nullable = compute_nullable(hir, num_rules);
    let productive = compute_productive(hir, num_rules);
    let reachable = compute_reachable(hir, num_rules);
    let first1 = compute_first1(hir, num_rules, term_bits, &nullable);
    let follow1 = compute_follow1(hir, num_rules, term_bits, eof_bit, &nullable, &first1);
    let left_recursive_cycles = compute_left_recursive_cycles(hir, num_rules, &nullable);

    GrammarFacts {
        nullable,
        productive,
        reachable,
        first1,
        follow1,
        eof_bit,
        left_recursive_cycles,
    }
}

fn compute_nullable(hir: &Hir, num_rules: usize) -> FixedBitSet {
    let mut nullable = FixedBitSet::with_capacity(num_rules);
    loop {
        let mut changed = false;
        for (rid, rule) in hir.rules.iter() {
            if nullable.contains(rid.index()) {
                continue;
            }
            let is_null = match rule.body {
                RuleBody::Ebnf(expr) => expr_nullable(hir, expr, &nullable),
                RuleBody::Operators(op_id) => op_rule_nullable(hir, op_id, &nullable),
            };
            if is_null {
                nullable.insert(rid.index());
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    nullable
}

fn op_rule_nullable(hir: &Hir, op_id: OpRuleId, nullable: &FixedBitSet) -> bool {
    let op_rule = &hir.op_rules[op_id];
    if op_rule
        .atoms
        .iter()
        .any(|atom| expr_nullable(hir, atom.expr, nullable))
    {
        return true;
    }
    let self_null = nullable.contains(op_rule.rule.index());
    if !self_null {
        return false;
    }
    op_rule.tiers.iter().any(|tier| {
        tier.arms.iter().any(|arm| match arm.form {
            OpForm::Prefix { head, .. } => expr_nullable(hir, head, nullable),
            OpForm::Postfix { suffix, .. } => expr_nullable(hir, suffix, nullable),
            OpForm::Binary { op, .. } => expr_nullable(hir, op, nullable),
            OpForm::Ternary { first, second, .. } => {
                expr_nullable(hir, first, nullable) && expr_nullable(hir, second, nullable)
            }
        })
    })
}

pub(crate) fn expr_nullable(hir: &Hir, expr: ExprId, nullable: &FixedBitSet) -> bool {
    match &hir.exprs[expr].kind {
        ExprKind::Empty | ExprKind::And(_) | ExprKind::Not(_) | ExprKind::Adjacent => true,
        ExprKind::Term(_) => false,
        ExprKind::Rule(r) => nullable.contains(r.index()),
        ExprKind::Seq(items) => items.iter().all(|&e| expr_nullable(hir, e, nullable)),
        ExprKind::Alt(arms) => arms.iter().any(|a| expr_nullable(hir, a.expr, nullable)),
        ExprKind::Repeat { body, min, .. } => *min == 0 || expr_nullable(hir, *body, nullable),
        ExprKind::Label { body, .. } => expr_nullable(hir, *body, nullable),
    }
}

fn compute_productive(hir: &Hir, num_rules: usize) -> FixedBitSet {
    let mut productive = FixedBitSet::with_capacity(num_rules);
    loop {
        let mut changed = false;
        for (rid, rule) in hir.rules.iter() {
            if productive.contains(rid.index()) {
                continue;
            }
            let is_prod = match rule.body {
                RuleBody::Ebnf(expr) => expr_productive(hir, expr, &productive),
                RuleBody::Operators(op_id) => {
                    let op_rule = &hir.op_rules[op_id];
                    op_rule
                        .atoms
                        .iter()
                        .any(|atom| expr_productive(hir, atom.expr, &productive))
                }
            };
            if is_prod {
                productive.insert(rid.index());
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    productive
}

fn expr_productive(hir: &Hir, expr: ExprId, productive: &FixedBitSet) -> bool {
    match &hir.exprs[expr].kind {
        ExprKind::Empty | ExprKind::Term(_) | ExprKind::Adjacent => true,
        ExprKind::And(body) | ExprKind::Not(body) => expr_productive(hir, *body, productive),
        ExprKind::Rule(r) => productive.contains(r.index()),
        ExprKind::Seq(items) => items.iter().all(|&e| expr_productive(hir, e, productive)),
        ExprKind::Alt(arms) => arms
            .iter()
            .any(|a| expr_productive(hir, a.expr, productive)),
        ExprKind::Repeat { body, min, .. } => *min == 0 || expr_productive(hir, *body, productive),
        ExprKind::Label { body, .. } => expr_productive(hir, *body, productive),
    }
}

fn compute_reachable(hir: &Hir, num_rules: usize) -> FixedBitSet {
    let mut reachable = FixedBitSet::with_capacity(num_rules);
    if !hir.start_rule.is_valid() || hir.start_rule.index() >= num_rules {
        return reachable;
    }

    let mut queue = VecDeque::new();
    reachable.insert(hir.start_rule.index());
    queue.push_back(hir.start_rule);

    while let Some(rid) = queue.pop_front() {
        let mut enqueue = |target: RuleId| {
            if target.is_valid()
                && target.index() < num_rules
                && !reachable.contains(target.index())
            {
                reachable.insert(target.index());
                queue.push_back(target);
            }
        };

        match hir.rules[rid].body {
            RuleBody::Ebnf(expr) => collect_expr_rules(hir, expr, &mut enqueue),
            RuleBody::Operators(op_id) => {
                let op_rule = &hir.op_rules[op_id];
                for atom in &op_rule.atoms {
                    collect_expr_rules(hir, atom.expr, &mut enqueue);
                }
                for tier in &op_rule.tiers {
                    for arm in &tier.arms {
                        match arm.form {
                            OpForm::Prefix { head, .. } => {
                                collect_expr_rules(hir, head, &mut enqueue);
                            }
                            OpForm::Postfix { suffix, .. } => {
                                collect_expr_rules(hir, suffix, &mut enqueue);
                            }
                            OpForm::Binary { op, .. } => {
                                collect_expr_rules(hir, op, &mut enqueue);
                            }
                            OpForm::Ternary { first, second, .. } => {
                                collect_expr_rules(hir, first, &mut enqueue);
                                collect_expr_rules(hir, second, &mut enqueue);
                            }
                        }
                    }
                }
            }
        }
    }

    reachable
}

fn collect_expr_rules(hir: &Hir, expr: ExprId, out: &mut impl FnMut(RuleId)) {
    match &hir.exprs[expr].kind {
        ExprKind::Empty | ExprKind::Term(_) | ExprKind::Adjacent => {}
        ExprKind::And(body) | ExprKind::Not(body) => collect_expr_rules(hir, *body, out),
        ExprKind::Rule(r) => out(*r),
        ExprKind::Seq(items) => {
            for &item in items {
                collect_expr_rules(hir, item, out);
            }
        }
        ExprKind::Alt(arms) => {
            for arm in arms {
                collect_expr_rules(hir, arm.expr, out);
            }
        }
        ExprKind::Repeat { body, .. } | ExprKind::Label { body, .. } => {
            collect_expr_rules(hir, *body, out);
        }
    }
}

fn compute_first1(
    hir: &Hir,
    num_rules: usize,
    term_bits: usize,
    nullable: &FixedBitSet,
) -> Vec<FixedBitSet> {
    let mut first1 = vec![FixedBitSet::with_capacity(term_bits); num_rules];
    let mut scratch = FixedBitSet::with_capacity(term_bits);

    loop {
        let mut changed = false;
        for (rid, rule) in hir.rules.iter() {
            scratch.clear();
            match rule.body {
                RuleBody::Ebnf(expr) => {
                    collect_expr_first1(hir, expr, nullable, &first1, &mut scratch);
                }
                RuleBody::Operators(op_id) => {
                    let op_rule = &hir.op_rules[op_id];
                    for atom in &op_rule.atoms {
                        collect_expr_first1(hir, atom.expr, nullable, &first1, &mut scratch);
                    }
                    let self_null = nullable.contains(op_rule.rule.index());
                    for tier in &op_rule.tiers {
                        for arm in &tier.arms {
                            match arm.form {
                                OpForm::Prefix { head, .. } => {
                                    collect_expr_first1(hir, head, nullable, &first1, &mut scratch);
                                    if expr_nullable(hir, head, nullable) {
                                        scratch.union_with(&first1[op_rule.rule.index()]);
                                    }
                                }
                                OpForm::Postfix { suffix, .. } => {
                                    if self_null {
                                        collect_expr_first1(
                                            hir,
                                            suffix,
                                            nullable,
                                            &first1,
                                            &mut scratch,
                                        );
                                    }
                                }
                                OpForm::Binary { op, .. } => {
                                    if self_null {
                                        collect_expr_first1(
                                            hir,
                                            op,
                                            nullable,
                                            &first1,
                                            &mut scratch,
                                        );
                                    }
                                }
                                OpForm::Ternary { first, second, .. } => {
                                    if self_null {
                                        collect_expr_first1(
                                            hir,
                                            first,
                                            nullable,
                                            &first1,
                                            &mut scratch,
                                        );
                                        if expr_nullable(hir, first, nullable) {
                                            collect_expr_first1(
                                                hir,
                                                second,
                                                nullable,
                                                &first1,
                                                &mut scratch,
                                            );
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
            if union_changed(&mut first1[rid.index()], &scratch) {
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }

    first1
}

pub(crate) fn collect_expr_first1(
    hir: &Hir,
    expr: ExprId,
    nullable: &FixedBitSet,
    rule_first1: &[FixedBitSet],
    out: &mut FixedBitSet,
) {
    match &hir.exprs[expr].kind {
        ExprKind::Empty | ExprKind::And(_) | ExprKind::Not(_) | ExprKind::Adjacent => {}
        ExprKind::Term(tid) => out.insert(tid.index()),
        ExprKind::Rule(r) => out.union_with(&rule_first1[r.index()]),
        ExprKind::Seq(items) => {
            for &item in items {
                collect_expr_first1(hir, item, nullable, rule_first1, out);
                if !expr_nullable(hir, item, nullable) {
                    break;
                }
            }
        }
        ExprKind::Alt(arms) => {
            for arm in arms {
                collect_expr_first1(hir, arm.expr, nullable, rule_first1, out);
            }
        }
        ExprKind::Repeat { body, .. } | ExprKind::Label { body, .. } => {
            collect_expr_first1(hir, *body, nullable, rule_first1, out);
        }
    }
}

fn compute_follow1(
    hir: &Hir,
    num_rules: usize,
    term_bits: usize,
    eof_bit: usize,
    nullable: &FixedBitSet,
    first1: &[FixedBitSet],
) -> Vec<FixedBitSet> {
    let mut follow1 = vec![FixedBitSet::with_capacity(term_bits); num_rules];
    if hir.start_rule.is_valid() && hir.start_rule.index() < num_rules {
        follow1[hir.start_rule.index()].insert(eof_bit);
    }

    loop {
        let mut changed = false;
        for (rid, rule) in hir.rules.iter() {
            let rule_follow = follow1[rid.index()].clone();
            match rule.body {
                RuleBody::Ebnf(expr) => {
                    if propagate_follow1_expr(
                        hir,
                        expr,
                        &rule_follow,
                        term_bits,
                        nullable,
                        first1,
                        &mut follow1,
                    ) {
                        changed = true;
                    }
                }
                RuleBody::Operators(op_id) => {
                    if propagate_follow1_op_rule(
                        hir,
                        op_id,
                        &rule_follow,
                        term_bits,
                        nullable,
                        first1,
                        &mut follow1,
                    ) {
                        changed = true;
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }

    follow1
}

fn propagate_follow1_op_rule(
    hir: &Hir,
    op_id: OpRuleId,
    rule_follow: &FixedBitSet,
    term_bits: usize,
    nullable: &FixedBitSet,
    first1: &[FixedBitSet],
    follow1: &mut [FixedBitSet],
) -> bool {
    let op_rule = &hir.op_rules[op_id];
    let self_idx = op_rule.rule.index();
    let self_null = nullable.contains(self_idx);
    let mut changed = false;

    for atom in &op_rule.atoms {
        if propagate_follow1_expr(
            hir,
            atom.expr,
            rule_follow,
            term_bits,
            nullable,
            first1,
            follow1,
        ) {
            changed = true;
        }
    }

    let mut after_self = first1[self_idx].clone();
    if self_null {
        after_self.union_with(rule_follow);
    }

    for tier in &op_rule.tiers {
        for arm in &tier.arms {
            match arm.form {
                OpForm::Prefix { head, .. } => {
                    if propagate_follow1_expr(
                        hir,
                        head,
                        &after_self,
                        term_bits,
                        nullable,
                        first1,
                        follow1,
                    ) {
                        changed = true;
                    }
                }
                OpForm::Postfix { suffix, .. } => {
                    let mut after_lhs = FixedBitSet::with_capacity(term_bits);
                    collect_expr_first1(hir, suffix, nullable, first1, &mut after_lhs);
                    if expr_nullable(hir, suffix, nullable) {
                        after_lhs.union_with(rule_follow);
                    }
                    if union_changed(&mut follow1[self_idx], &after_lhs) {
                        changed = true;
                    }
                    if propagate_follow1_expr(
                        hir,
                        suffix,
                        rule_follow,
                        term_bits,
                        nullable,
                        first1,
                        follow1,
                    ) {
                        changed = true;
                    }
                }
                OpForm::Binary { op, .. } => {
                    let mut after_lhs = FixedBitSet::with_capacity(term_bits);
                    collect_expr_first1(hir, op, nullable, first1, &mut after_lhs);
                    if expr_nullable(hir, op, nullable) {
                        after_lhs.union_with(&after_self);
                    }
                    if union_changed(&mut follow1[self_idx], &after_lhs) {
                        changed = true;
                    }
                    if propagate_follow1_expr(
                        hir,
                        op,
                        &after_self,
                        term_bits,
                        nullable,
                        first1,
                        follow1,
                    ) {
                        changed = true;
                    }
                }
                OpForm::Ternary { first, second, .. } => {
                    let mut after_mid = FixedBitSet::with_capacity(term_bits);
                    collect_expr_first1(hir, second, nullable, first1, &mut after_mid);
                    if expr_nullable(hir, second, nullable) {
                        after_mid.union_with(&after_self);
                    }

                    let mut after_first = first1[self_idx].clone();
                    if self_null {
                        after_first.union_with(&after_mid);
                    }

                    let mut after_test = FixedBitSet::with_capacity(term_bits);
                    collect_expr_first1(hir, first, nullable, first1, &mut after_test);
                    if expr_nullable(hir, first, nullable) {
                        after_test.union_with(&after_first);
                    }

                    if union_changed(&mut follow1[self_idx], &after_test) {
                        changed = true;
                    }
                    if union_changed(&mut follow1[self_idx], &after_mid) {
                        changed = true;
                    }
                    if propagate_follow1_expr(
                        hir,
                        first,
                        &after_first,
                        term_bits,
                        nullable,
                        first1,
                        follow1,
                    ) {
                        changed = true;
                    }
                    if propagate_follow1_expr(
                        hir,
                        second,
                        &after_self,
                        term_bits,
                        nullable,
                        first1,
                        follow1,
                    ) {
                        changed = true;
                    }
                }
            }
        }
    }

    changed
}

pub(crate) fn propagate_follow1_expr(
    hir: &Hir,
    expr: ExprId,
    after: &FixedBitSet,
    term_bits: usize,
    nullable: &FixedBitSet,
    first1: &[FixedBitSet],
    follow1: &mut [FixedBitSet],
) -> bool {
    match &hir.exprs[expr].kind {
        ExprKind::Empty | ExprKind::Term(_) | ExprKind::Adjacent => false,
        ExprKind::And(body) | ExprKind::Not(body) => {
            propagate_follow1_expr(hir, *body, after, term_bits, nullable, first1, follow1)
        }
        ExprKind::Rule(callee) => union_changed(&mut follow1[callee.index()], after),
        ExprKind::Label { body, .. } => {
            propagate_follow1_expr(hir, *body, after, term_bits, nullable, first1, follow1)
        }
        ExprKind::Alt(arms) => {
            let mut changed = false;
            for arm in arms {
                if propagate_follow1_expr(
                    hir, arm.expr, after, term_bits, nullable, first1, follow1,
                ) {
                    changed = true;
                }
            }
            changed
        }
        ExprKind::Repeat { body, max, .. } => {
            if *max == Some(1) {
                propagate_follow1_expr(hir, *body, after, term_bits, nullable, first1, follow1)
            } else {
                let mut inner_after = after.clone();
                collect_expr_first1(hir, *body, nullable, first1, &mut inner_after);
                propagate_follow1_expr(
                    hir,
                    *body,
                    &inner_after,
                    term_bits,
                    nullable,
                    first1,
                    follow1,
                )
            }
        }
        ExprKind::Seq(items) => {
            let mut changed = false;
            let mut cur_after = after.clone();
            for &item in items.iter().rev() {
                if propagate_follow1_expr(
                    hir, item, &cur_after, term_bits, nullable, first1, follow1,
                ) {
                    changed = true;
                }
                let mut item_first = FixedBitSet::with_capacity(term_bits);
                collect_expr_first1(hir, item, nullable, first1, &mut item_first);
                if expr_nullable(hir, item, nullable) {
                    cur_after.union_with(&item_first);
                } else {
                    cur_after = item_first;
                }
            }
            changed
        }
    }
}

#[inline]
pub(crate) fn union_changed(dst: &mut FixedBitSet, src: &FixedBitSet) -> bool {
    if src.is_subset(dst) {
        false
    } else {
        dst.union_with(src);
        true
    }
}

fn compute_left_recursive_cycles(
    hir: &Hir,
    num_rules: usize,
    nullable: &FixedBitSet,
) -> Vec<Vec<RuleId>> {
    let mut adj: Vec<Vec<RuleId>> = vec![Vec::new(); num_rules];
    for (rid, rule) in hir.rules.iter() {
        let edges = &mut adj[rid.index()];
        match rule.body {
            RuleBody::Ebnf(expr) => collect_left_corners(hir, expr, nullable, edges),
            RuleBody::Operators(op_id) => {
                let op_rule = &hir.op_rules[op_id];
                let self_nullable = nullable.contains(rid.index());
                for atom in &op_rule.atoms {
                    collect_left_corners(hir, atom.expr, nullable, edges);
                }
                for tier in &op_rule.tiers {
                    for arm in &tier.arms {
                        match arm.form {
                            OpForm::Prefix { head, .. } => {
                                collect_left_corners(hir, head, nullable, edges);
                                if expr_nullable(hir, head, nullable) {
                                    edges.push(op_rule.rule);
                                }
                            }
                            OpForm::Postfix { suffix, .. } if self_nullable => {
                                collect_left_corners(hir, suffix, nullable, edges);
                            }
                            OpForm::Binary { op, .. } if self_nullable => {
                                collect_left_corners(hir, op, nullable, edges);
                                if matches!(tier.kind, TierKind::Infix(Associativity::Right))
                                    && expr_nullable(hir, op, nullable)
                                {
                                    edges.push(op_rule.rule);
                                }
                            }
                            OpForm::Ternary { first, second, .. } if self_nullable => {
                                collect_left_corners(hir, first, nullable, edges);
                                if expr_nullable(hir, first, nullable) {
                                    edges.push(op_rule.rule);
                                    collect_left_corners(hir, second, nullable, edges);
                                }
                            }
                            _ => {}
                        }
                    }
                }
            }
        }
        edges.sort_unstable();
        edges.dedup();
    }

    tarjan_cycles(&adj)
}

fn collect_left_corners(hir: &Hir, expr: ExprId, nullable: &FixedBitSet, out: &mut Vec<RuleId>) {
    match &hir.exprs[expr].kind {
        ExprKind::Empty | ExprKind::Term(_) | ExprKind::Adjacent => {}
        ExprKind::And(body) | ExprKind::Not(body) => {
            collect_left_corners(hir, *body, nullable, out);
        }
        ExprKind::Rule(callee) => out.push(*callee),
        ExprKind::Seq(items) => {
            for &item in items {
                collect_left_corners(hir, item, nullable, out);
                if !expr_nullable(hir, item, nullable) {
                    break;
                }
            }
        }
        ExprKind::Alt(arms) => {
            for arm in arms {
                collect_left_corners(hir, arm.expr, nullable, out);
            }
        }
        ExprKind::Repeat { body, .. } | ExprKind::Label { body, .. } => {
            collect_left_corners(hir, *body, nullable, out);
        }
    }
}

fn tarjan_cycles(adj: &[Vec<RuleId>]) -> Vec<Vec<RuleId>> {
    struct Tarjan<'a> {
        adj: &'a [Vec<RuleId>],
        index: usize,
        indices: Vec<Option<usize>>,
        lowlink: Vec<usize>,
        on_stack: Vec<bool>,
        stack: Vec<usize>,
        cycles: Vec<Vec<RuleId>>,
    }

    impl Tarjan<'_> {
        fn strongconnect(&mut self, v: usize) {
            self.indices[v] = Some(self.index);
            self.lowlink[v] = self.index;
            self.index += 1;
            self.stack.push(v);
            self.on_stack[v] = true;

            for &w_id in &self.adj[v] {
                let w = w_id.index();
                if self.indices[w].is_none() {
                    self.strongconnect(w);
                    self.lowlink[v] = self.lowlink[v].min(self.lowlink[w]);
                } else if self.on_stack[w] {
                    self.lowlink[v] = self.lowlink[v].min(self.indices[w].expect("visited"));
                }
            }

            if self.lowlink[v] == self.indices[v].expect("visited") {
                let mut scc = Vec::new();
                while let Some(w) = self.stack.pop() {
                    self.on_stack[w] = false;
                    scc.push(RuleId::from_index(w));
                    if w == v {
                        break;
                    }
                }
                if scc.len() > 1 || (scc.len() == 1 && self.adj[v].contains(&RuleId::from_index(v)))
                {
                    scc.sort_unstable();
                    self.cycles.push(scc);
                }
            }
        }
    }

    let n = adj.len();
    let mut state = Tarjan {
        adj,
        index: 0,
        indices: vec![None; n],
        lowlink: vec![0; n],
        on_stack: vec![false; n],
        stack: Vec::new(),
        cycles: Vec::new(),
    };

    for v in 0..n {
        if state.indices[v].is_none() {
            state.strongconnect(v);
        }
    }

    state.cycles.sort_by_key(|c| c[0]);
    state.cycles
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::hir::lower_grammar;
    use crate::span::MemorySourceProvider;

    fn lower_src(src: &str) -> Hir {
        lower_grammar("test", "test.ehwaz", src, &MemorySourceProvider::new())
            .expect("grammar should lower cleanly")
    }

    fn rule_id(hir: &Hir, name: &str) -> RuleId {
        hir.rules
            .iter()
            .find(|(_, r)| r.name == name)
            .map(|(id, _)| id)
            .unwrap_or_else(|| panic!("missing rule `{name}`"))
    }

    fn term_id(hir: &Hir, display: &str) -> usize {
        hir.terminals
            .iter()
            .find(|(_, t)| t.display == display || t.name == display)
            .map(|(id, _)| id.index())
            .unwrap_or_else(|| panic!("missing terminal `{display}`"))
    }

    #[test]
    fn nullable_productive_reachable_first1_and_follow1() {
        let src = r#"
            IDENT = /[a-z]+/
            start entry = prefix? body ";"
            prefix = "let" | ()
            body = IDENT | "(" entry ")"
            unused = "dead"
        "#;
        let hir = lower_src(src);
        let facts = compute_facts(&hir);

        let entry = rule_id(&hir, "entry");
        let prefix = rule_id(&hir, "prefix");
        let body = rule_id(&hir, "body");
        let unused = rule_id(&hir, "unused");

        assert!(!facts.is_nullable(entry));
        assert!(facts.is_nullable(prefix));
        assert!(!facts.is_nullable(body));

        assert!(facts.is_productive(entry));
        assert!(facts.is_productive(prefix));
        assert!(facts.is_productive(body));
        assert!(facts.is_productive(unused));

        assert!(facts.is_reachable(entry));
        assert!(facts.is_reachable(prefix));
        assert!(facts.is_reachable(body));
        assert!(!facts.is_reachable(unused));

        let t_let = term_id(&hir, "\"let\"");
        let t_ident = term_id(&hir, "IDENT");
        let t_lparen = term_id(&hir, "\"(\"");
        let t_rparen = term_id(&hir, "\")\"");
        let t_semi = term_id(&hir, "\";\"");

        // `entry` starts with `prefix` ("let") or `body` (IDENT, "(")
        assert!(facts.first1_of_rule(entry).contains(t_let));
        assert!(facts.first1_of_rule(entry).contains(t_ident));
        assert!(facts.first1_of_rule(entry).contains(t_lparen));
        assert!(!facts.first1_of_rule(entry).contains(t_semi));

        // `follow1(prefix)` = { IDENT, "(" }
        assert!(facts.follow1_of_rule(prefix).contains(t_ident));
        assert!(facts.follow1_of_rule(prefix).contains(t_lparen));

        // `follow1(entry)` = { EOF, ")" }
        assert!(facts.follow1_of_rule(entry).contains(facts.eof_bit));
        assert!(facts.follow1_of_rule(entry).contains(t_rparen));

        // `follow1(body)` = { ";" }
        assert!(facts.follow1_of_rule(body).contains(t_semi));
        assert!(facts.left_recursive_cycles.is_empty());
    }

    #[test]
    fn unproductive_rule_detected() {
        let src = r#"
            start entry = good | bad
            good = "ok"
            bad = "(" bad ")"
        "#;
        let hir = lower_src(src);
        let facts = compute_facts(&hir);

        let entry = rule_id(&hir, "entry");
        let good = rule_id(&hir, "good");
        let bad = rule_id(&hir, "bad");

        assert!(facts.is_productive(entry));
        assert!(facts.is_productive(good));
        assert!(!facts.is_productive(bad));
        assert!(facts.is_reachable(bad));
    }

    #[test]
    fn detects_direct_and_mutual_left_recursion_but_skips_op_tiers() {
        let src = r#"
            INT = /[0-9]+/
            start expr = INT | "(" expr ")"
              > prefix "-" expr
              > left expr "+" expr
            direct = direct "a" | "b"
            mut_a = opt? mut_b "x" | "y"
            mut_b = mut_a "z"
            opt = "k"
        "#;
        let hir = lower_src(src);
        let facts = compute_facts(&hir);

        let expr = rule_id(&hir, "expr");
        let direct = rule_id(&hir, "direct");
        let mut_a = rule_id(&hir, "mut_a");
        let mut_b = rule_id(&hir, "mut_b");

        assert!(
            facts
                .left_recursive_cycles
                .iter()
                .all(|c| !c.contains(&expr))
        );
        assert!(facts.left_recursive_cycles.contains(&vec![direct]));
        let mut expected_mutual = vec![mut_a, mut_b];
        expected_mutual.sort_unstable();
        assert!(facts.left_recursive_cycles.contains(&expected_mutual));
        assert_eq!(facts.left_recursive_cycles.len(), 2);
    }

    #[test]
    fn catches_unguarded_cycle_through_op_rule_atoms() {
        let src = r#"
            INT = /[0-9]+/
            start expr = helper | INT
              > left expr "+" expr
            helper = expr ";"
        "#;
        let hir = lower_src(src);
        let facts = compute_facts(&hir);

        let expr = rule_id(&hir, "expr");
        let helper = rule_id(&hir, "helper");
        let mut expected = vec![expr, helper];
        expected.sort_unstable();
        assert_eq!(facts.left_recursive_cycles, vec![expected]);
    }

    #[test]
    fn catches_nullable_op_rule_zero_progress_ternary_and_binary_cycles() {
        let ternary_src = r#"
            start s = expr "!" | ":" "!"
            expr = "x"?
                 > right lhs:expr "?"? mid:expr ":" rhs:expr
        "#;
        let t_hir = lower_src(ternary_src);
        let t_facts = compute_facts(&t_hir);
        let t_expr = rule_id(&t_hir, "expr");
        assert!(
            t_facts.left_recursive_cycles.contains(&vec![t_expr]),
            "nullable atom + nullable ternary first op must report zero-progress cycle"
        );

        let binary_src = r#"
            start s = expr "!"
            expr = "x"?
                 > right lhs:expr "+"? rhs:expr
        "#;
        let b_hir = lower_src(binary_src);
        let b_facts = compute_facts(&b_hir);
        let b_expr = rule_id(&b_hir, "expr");
        assert!(
            b_facts.left_recursive_cycles.contains(&vec![b_expr]),
            "nullable atom + nullable binary op must report zero-progress cycle"
        );

        let postfix_ok = r#"
            start s = "p" expr "!" | "p" "q"
            expr = "x"?
                 > postfix lhs:expr "+"
        "#;
        let p_hir = lower_src(postfix_ok);
        let p_facts = compute_facts(&p_hir);
        assert!(
            p_facts.left_recursive_cycles.is_empty(),
            "nullable atom + non-nullable postfix op is well-founded"
        );

        let left_ok = r#"
            start s = expr "!"
            expr = "x"?
                 > left lhs:expr "+"? rhs:expr
        "#;
        let l_hir = lower_src(left_ok);
        let l_facts = compute_facts(&l_hir);
        assert!(
            l_facts.left_recursive_cycles.is_empty(),
            "nullable atom + left-associative binary op strictly increases min_bp and is well-founded"
        );

        let nonassoc_ok = r#"
            start s = expr "!"
            expr = "x"?
                 > nonassoc lhs:expr "+"? rhs:expr
        "#;
        let na_hir = lower_src(nonassoc_ok);
        let na_facts = compute_facts(&na_hir);
        assert!(
            na_facts.left_recursive_cycles.is_empty(),
            "nullable atom + nonassoc binary op strictly increases min_bp and is well-founded"
        );

        let juxt_ok = r#"
            start s = expr "!"
            expr = "x"?
                 > left lhs:expr &"x" rhs:expr
        "#;
        let j_hir = lower_src(juxt_ok);
        let j_facts = compute_facts(&j_hir);
        assert!(
            j_facts.left_recursive_cycles.is_empty(),
            "nullable atom + left-associative juxtaposition predicate op is well-founded"
        );
    }
}
