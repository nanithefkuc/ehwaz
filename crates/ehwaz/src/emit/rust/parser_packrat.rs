use std::collections::BTreeMap;
use std::fmt::Write;

use fixedbitset::FixedBitSet;
use rustc_hash::{FxHashMap, FxHashSet};

use crate::arena::{FieldId, Idx, NodeKindId, OpRuleId, RuleId, TermId};
use crate::emit::symbols::{Language, string_literal};
use crate::plan::{CompiledGrammar, PackratOp, PackratPlan, PackratPrattPlan, PrattLedKind};

use super::names::RustNames;

const PACKRAT_MAX_LOOKAHEAD_K: usize = 4;
const PACKRAT_MAX_EVAL_STEPS: usize = 2048;
const PACKRAT_MAX_SWITCH_BRANCHES: usize = 24;
const PACKRAT_MAX_PER_TOKEN_SPLIT: usize = 8;
const PACKRAT_MAX_SINGLE_GUARD_TOKS: usize = 16;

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
                if n || this.pratt_nullable[i] {
                    for led in &pratt.led {
                        let (on, of) = this.ops_info(&led.op_ops);
                        f.union_with(&of);
                        if on {
                            match led.kind {
                                PrattLedKind::Postfix => {}
                                PrattLedKind::Binary => {
                                    f.union_with(&this.pratt_first1[i]);
                                }
                                PrattLedKind::Ternary => {
                                    f.union_with(&this.pratt_first1[i]);
                                    let (sn, sf) = this.ops_info(&led.second_ops);
                                    f.union_with(&sf);
                                    if sn {
                                        f.union_with(&this.pratt_first1[i]);
                                    }
                                }
                            }
                        }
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
                    let (on, lf) = this.ops_info(&led.op_ops);
                    union_first_into_follow(&mut pratt_exit, &lf);
                    if on {
                        match led.kind {
                            PrattLedKind::Postfix => {}
                            PrattLedKind::Binary => {
                                union_first_into_follow(&mut pratt_exit, &this.pratt_first1[i]);
                            }
                            PrattLedKind::Ternary => {
                                union_first_into_follow(&mut pratt_exit, &this.pratt_first1[i]);
                                if this.pratt_nullable[i] {
                                    let (_, sf) = this.ops_info(&led.second_ops);
                                    union_first_into_follow(&mut pratt_exit, &sf);
                                }
                            }
                        }
                    }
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

#[derive(Clone, Copy)]
enum PrefixSlot<'a> {
    Single(u16),
    Set(&'a FixedBitSet),
}

impl PrefixSlot<'_> {
    #[inline]
    fn contains_term(self, term_idx: usize) -> bool {
        match self {
            PrefixSlot::Single(t) => term_idx == t as usize,
            PrefixSlot::Set(bs) => term_idx < bs.len() && bs.contains(term_idx),
        }
    }

    #[inline]
    fn intersects_bitset(self, bs: &FixedBitSet) -> bool {
        match self {
            PrefixSlot::Single(t) => (t as usize) < bs.len() && bs.contains(t as usize),
            PrefixSlot::Set(other) => !other.is_disjoint(bs),
        }
    }
}

#[derive(Clone)]
struct PrefixRes {
    /// Bit `m` (`start <= m <= prefix.len()`) is set iff the expression can completely
    /// match `prefix[start..m]` (at length `m - start`).
    complete_lens: u8,
    /// Possible tokens at offset `prefix.len()` after matching all of `prefix[start..]`.
    next_first: FixedBitSet,
    /// True if cycle or step budget was hit; must conservatively treat as matching anything.
    overflow: bool,
}

impl PrefixRes {
    fn empty(num_terms: usize) -> Self {
        Self {
            complete_lens: 0,
            next_first: FixedBitSet::with_capacity(num_terms),
            overflow: false,
        }
    }

    fn overflow(num_terms: usize) -> Self {
        Self {
            complete_lens: 0,
            next_first: FixedBitSet::with_capacity(num_terms),
            overflow: true,
        }
    }

    fn union_with(&mut self, other: &Self) {
        if other.overflow {
            self.overflow = true;
            return;
        }
        if self.overflow {
            return;
        }
        self.complete_lens |= other.complete_lens;
        self.next_first.union_with(&other.next_first);
    }
}

struct PrefixEvalCtx<'a> {
    plan: &'a PackratPlan,
    first1: &'a PackratFirst1,
    prefix: &'a [PrefixSlot<'a>],
    steps: usize,
    rule_memo: FxHashMap<(usize, u8), PrefixRes>,
    pratt_memo: FxHashMap<(usize, u8), PrefixRes>,
    rule_visiting: FxHashSet<(usize, u8)>,
    pratt_visiting: FxHashSet<(usize, u8)>,
}

impl<'a> PrefixEvalCtx<'a> {
    fn new(plan: &'a PackratPlan, first1: &'a PackratFirst1, prefix: &'a [PrefixSlot<'a>]) -> Self {
        debug_assert!(prefix.len() < PACKRAT_MAX_LOOKAHEAD_K);
        Self {
            plan,
            first1,
            prefix,
            steps: 0,
            rule_memo: FxHashMap::default(),
            pratt_memo: FxHashMap::default(),
            rule_visiting: FxHashSet::default(),
            pratt_visiting: FxHashSet::default(),
        }
    }

    #[inline]
    fn tick(&mut self) -> bool {
        self.steps += 1;
        self.steps <= PACKRAT_MAX_EVAL_STEPS
    }

    fn eval_ops(&mut self, ops: &[PackratOp], start: u8) -> PrefixRes {
        let d = self.prefix.len() as u8;
        if !self.tick() {
            return PrefixRes::overflow(self.first1.num_terms);
        }
        if start == d {
            let (n, f) = self.first1.ops_info(ops);
            return PrefixRes {
                complete_lens: if n { 1u8 << d } else { 0 },
                next_first: f,
                overflow: false,
            };
        }
        let mut active = 1u8 << start;
        let mut total_next = FixedBitSet::with_capacity(self.first1.num_terms);
        for op in ops {
            if active == 0 {
                break;
            }
            let mut next_active = 0u8;
            for m in start..=d {
                if (active & (1u8 << m)) == 0 {
                    continue;
                }
                if m == d {
                    let (on, of) = self.first1.op_info(op);
                    total_next.union_with(&of);
                    if on {
                        next_active |= 1u8 << d;
                    }
                } else {
                    let r = self.eval_op(op, m);
                    if r.overflow {
                        return r;
                    }
                    next_active |= r.complete_lens;
                    total_next.union_with(&r.next_first);
                }
            }
            active = next_active;
        }
        PrefixRes {
            complete_lens: active,
            next_first: total_next,
            overflow: false,
        }
    }

    fn eval_op(&mut self, op: &PackratOp, start: u8) -> PrefixRes {
        let d = self.prefix.len() as u8;
        if !self.tick() {
            return PrefixRes::overflow(self.first1.num_terms);
        }
        if start == d {
            let (on, of) = self.first1.op_info(op);
            return PrefixRes {
                complete_lens: if on { 1u8 << d } else { 0 },
                next_first: of,
                overflow: false,
            };
        }
        match op {
            PackratOp::StartNode(_)
            | PackratOp::FinishNode
            | PackratOp::And(_)
            | PackratOp::Not(_)
            | PackratOp::Adjacent => PrefixRes {
                complete_lens: 1u8 << start,
                next_first: FixedBitSet::with_capacity(self.first1.num_terms),
                overflow: false,
            },
            PackratOp::TagField { body, .. } => self.eval_ops(body, start),
            PackratOp::Expect(tid) => {
                if self.prefix[start as usize].contains_term(tid.index()) {
                    PrefixRes {
                        complete_lens: 1u8 << (start + 1),
                        next_first: FixedBitSet::with_capacity(self.first1.num_terms),
                        overflow: false,
                    }
                } else {
                    PrefixRes::empty(self.first1.num_terms)
                }
            }
            PackratOp::Call(rid) => self.eval_call(*rid, start),
            PackratOp::OrderedChoice(arms) => {
                let mut acc = PrefixRes::empty(self.first1.num_terms);
                for arm in arms {
                    let r = self.eval_ops(arm, start);
                    acc.union_with(&r);
                    if acc.overflow {
                        return acc;
                    }
                }
                acc
            }
            PackratOp::Optional(body) => {
                let mut r = self.eval_ops(body, start);
                if !r.overflow {
                    r.complete_lens |= 1u8 << start;
                }
                r
            }
            PackratOp::Repeat { min, max, body } => {
                let mut active = 1u8 << start;
                let mut total_next = FixedBitSet::with_capacity(self.first1.num_terms);
                let mut completed_mandatory = 0u32;
                while completed_mandatory < *min && active != 0 {
                    let mut next_active = 0u8;
                    for m in start..=d {
                        if (active & (1u8 << m)) == 0 {
                            continue;
                        }
                        let r = self.eval_ops(body, m);
                        if r.overflow {
                            return r;
                        }
                        next_active |= r.complete_lens;
                        total_next.union_with(&r.next_first);
                    }
                    completed_mandatory += 1;
                    if next_active == active {
                        // Fixed point reached on `active` (can only happen when `body` is nullable).
                        break;
                    }
                    active = next_active;
                }
                if active == 0 {
                    return PrefixRes {
                        complete_lens: 0,
                        next_first: total_next,
                        overflow: false,
                    };
                }
                // Optional remaining iterations beyond `min`.
                let extra_limit = match max {
                    Some(m) => m.saturating_sub(*min) as usize,
                    None => usize::MAX,
                };
                let mut seen_active = active;
                let mut frontier = active;
                let mut iters = 0usize;
                while iters < extra_limit && frontier != 0 {
                    let mut added = 0u8;
                    for m in start..=d {
                        if (frontier & (1u8 << m)) == 0 {
                            continue;
                        }
                        let r = self.eval_ops(body, m);
                        if r.overflow {
                            return r;
                        }
                        added |= r.complete_lens;
                        total_next.union_with(&r.next_first);
                    }
                    let newly = added & !seen_active;
                    seen_active |= newly;
                    frontier = newly;
                    iters += 1;
                }
                PrefixRes {
                    complete_lens: seen_active,
                    next_first: total_next,
                    overflow: false,
                }
            }
            PackratOp::Pratt(op_id) => self.eval_pratt(*op_id, start),
        }
    }

    fn eval_call(&mut self, rid: RuleId, start: u8) -> PrefixRes {
        let d = self.prefix.len() as u8;
        let idx = rid.index();
        if start == d {
            return PrefixRes {
                complete_lens: if self.first1.rule_nullable.get(idx).copied().unwrap_or(false) {
                    1u8 << d
                } else {
                    0
                },
                next_first: self
                    .first1
                    .rule_first1
                    .get(idx)
                    .cloned()
                    .unwrap_or_else(|| FixedBitSet::with_capacity(self.first1.num_terms)),
                overflow: false,
            };
        }
        let nullable = self.first1.rule_nullable.get(idx).copied().unwrap_or(false);
        if !nullable
            && let Some(f1) = self.first1.rule_first1.get(idx)
            && !self.prefix[start as usize].intersects_bitset(f1)
        {
            return PrefixRes::empty(self.first1.num_terms);
        }
        if let Some(cached) = self.rule_memo.get(&(idx, start)) {
            return cached.clone();
        }
        if !self.rule_visiting.insert((idx, start)) {
            return PrefixRes::overflow(self.first1.num_terms);
        }
        let res = if let Some(Some(rp)) = self.plan.rules.get(rid) {
            self.eval_ops(&rp.body, start)
        } else {
            PrefixRes::empty(self.first1.num_terms)
        };
        self.rule_visiting.remove(&(idx, start));
        self.rule_memo.insert((idx, start), res.clone());
        res
    }

    fn eval_pratt(&mut self, op_id: OpRuleId, start: u8) -> PrefixRes {
        let d = self.prefix.len() as u8;
        let idx = op_id.index();
        if start == d {
            return PrefixRes {
                complete_lens: if self
                    .first1
                    .pratt_nullable
                    .get(idx)
                    .copied()
                    .unwrap_or(false)
                {
                    1u8 << d
                } else {
                    0
                },
                next_first: self
                    .first1
                    .pratt_first1
                    .get(idx)
                    .cloned()
                    .unwrap_or_else(|| FixedBitSet::with_capacity(self.first1.num_terms)),
                overflow: false,
            };
        }
        let nullable = self
            .first1
            .pratt_nullable
            .get(idx)
            .copied()
            .unwrap_or(false);
        if !nullable
            && let Some(f1) = self.first1.pratt_first1.get(idx)
            && !self.prefix[start as usize].intersects_bitset(f1)
        {
            return PrefixRes::empty(self.first1.num_terms);
        }
        if let Some(cached) = self.pratt_memo.get(&(idx, start)) {
            return cached.clone();
        }
        if !self.pratt_visiting.insert((idx, start)) {
            return PrefixRes::overflow(self.first1.num_terms);
        }

        let res = if let Some(pratt) = self.plan.pratt.get(op_id) {
            let mut nud = PrefixRes::empty(self.first1.num_terms);
            for atom in &pratt.atoms {
                let r = self.eval_ops(&atom.ops, start);
                nud.union_with(&r);
                if nud.overflow {
                    break;
                }
            }
            if !nud.overflow {
                for pref in &pratt.prefix {
                    let r = self.eval_seq_ops_then_pratt(&pref.head_ops, op_id, start);
                    nud.union_with(&r);
                    if nud.overflow {
                        break;
                    }
                }
            }

            if nud.overflow || pratt.led.is_empty() {
                nud
            } else {
                let mut seen_active = nud.complete_lens;
                let mut frontier = nud.complete_lens;
                let mut total_next = nud.next_first;
                let mut overflowed = false;

                while frontier != 0 && !overflowed {
                    let mut added = 0u8;
                    for m in start..=d {
                        if (frontier & (1u8 << m)) == 0 {
                            continue;
                        }
                        for led in &pratt.led {
                            let r = self.eval_pratt_led(op_id, led, true, m);
                            if r.overflow {
                                overflowed = true;
                                break;
                            }
                            added |= r.complete_lens;
                            total_next.union_with(&r.next_first);
                        }
                        if overflowed {
                            break;
                        }
                    }
                    let newly = added & !seen_active;
                    seen_active |= newly;
                    frontier = newly;
                }

                if overflowed {
                    PrefixRes::overflow(self.first1.num_terms)
                } else {
                    PrefixRes {
                        complete_lens: seen_active,
                        next_first: total_next,
                        overflow: false,
                    }
                }
            }
        } else {
            PrefixRes::empty(self.first1.num_terms)
        };

        self.pratt_visiting.remove(&(idx, start));
        self.pratt_memo.insert((idx, start), res.clone());
        res
    }

    fn eval_seq_ops_then_pratt(
        &mut self,
        head_ops: &[PackratOp],
        op_id: OpRuleId,
        start: u8,
    ) -> PrefixRes {
        let d = self.prefix.len() as u8;
        let h = self.eval_ops(head_ops, start);
        if h.overflow || h.complete_lens == 0 {
            return h;
        }
        let mut total_next = h.next_first;
        let mut out_active = 0u8;
        for m in start..=d {
            if (h.complete_lens & (1u8 << m)) == 0 {
                continue;
            }
            let r = self.eval_pratt(op_id, m);
            if r.overflow {
                return r;
            }
            out_active |= r.complete_lens;
            total_next.union_with(&r.next_first);
        }
        PrefixRes {
            complete_lens: out_active,
            next_first: total_next,
            overflow: false,
        }
    }

    fn eval_pratt_led(
        &mut self,
        op_id: OpRuleId,
        led: &crate::plan::PackratPrattLed,
        include_rhs: bool,
        start: u8,
    ) -> PrefixRes {
        if !include_rhs {
            return self.eval_ops(&led.op_ops, start);
        }
        match led.kind {
            PrattLedKind::Postfix => self.eval_ops(&led.op_ops, start),
            PrattLedKind::Binary => self.eval_seq_ops_then_pratt(&led.op_ops, op_id, start),
            PrattLedKind::Ternary => {
                let d = self.prefix.len() as u8;
                let step1 = self.eval_seq_ops_then_pratt(&led.op_ops, op_id, start);
                if step1.overflow || step1.complete_lens == 0 {
                    return step1;
                }
                let mut total_next = step1.next_first;
                let mut out_active = 0u8;
                for m in start..=d {
                    if (step1.complete_lens & (1u8 << m)) == 0 {
                        continue;
                    }
                    let step2 = self.eval_seq_ops_then_pratt(&led.second_ops, op_id, m);
                    if step2.overflow {
                        return step2;
                    }
                    out_active |= step2.complete_lens;
                    total_next.union_with(&step2.next_first);
                }
                PrefixRes {
                    complete_lens: out_active,
                    next_first: total_next,
                    overflow: false,
                }
            }
        }
    }

    fn eval_arm(&mut self, arm: &LookaheadArm<'a>) -> PrefixRes {
        match *arm {
            LookaheadArm::Ops(ops) => self.eval_ops(ops, 0),
            LookaheadArm::PrattPrefix { op_id, head_ops } => {
                self.eval_seq_ops_then_pratt(head_ops, op_id, 0)
            }
            LookaheadArm::PrattLed {
                op_id,
                led,
                include_rhs,
            } => self.eval_pratt_led(op_id, led, include_rhs, 0),
        }
    }

    fn eval_tails(&mut self, tails: &[&[PackratOp]], start: u8) -> PrefixRes {
        let d = self.prefix.len() as u8;
        let mut active = 1u8 << start;
        let mut total_next = FixedBitSet::with_capacity(self.first1.num_terms);
        for &slice in tails {
            if active == 0 {
                break;
            }
            let mut next_active = 0u8;
            for m in start..=d {
                if (active & (1u8 << m)) == 0 {
                    continue;
                }
                let r = self.eval_ops(slice, m);
                if r.overflow {
                    return r;
                }
                next_active |= r.complete_lens;
                total_next.union_with(&r.next_first);
            }
            active = next_active;
        }
        PrefixRes {
            complete_lens: active,
            next_first: total_next,
            overflow: false,
        }
    }
}

#[derive(Clone, Copy)]
enum LookaheadArm<'a> {
    Ops(&'a [PackratOp]),
    PrattPrefix {
        op_id: OpRuleId,
        head_ops: &'a [PackratOp],
    },
    PrattLed {
        op_id: OpRuleId,
        led: &'a crate::plan::PackratPrattLed,
        include_rhs: bool,
    },
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
enum LookaheadNode {
    /// Bitmask over `0..arm_list.len()` of candidate arms.
    Mask(u64),
    /// Branch on `self.peek(offset)` (`1 <= offset < PACKRAT_MAX_LOOKAHEAD_K`).
    Switch {
        offset: usize,
        branches: Vec<(Vec<u16>, LookaheadNode)>,
        default: Box<LookaheadNode>,
    },
}

impl LookaheadNode {
    fn max_k(&self) -> usize {
        match self {
            LookaheadNode::Mask(_) => 1,
            LookaheadNode::Switch {
                offset,
                branches,
                default,
            } => {
                let mut m = offset + 1;
                for (_, sub) in branches {
                    m = m.max(sub.max_k());
                }
                m.max(default.max_k())
            }
        }
    }

    fn overlapping_arm_bits(&self) -> u64 {
        match self {
            LookaheadNode::Mask(mask) => {
                if mask.count_ones() >= 2 {
                    *mask
                } else {
                    0
                }
            }
            LookaheadNode::Switch {
                branches, default, ..
            } => {
                let mut bits = default.overlapping_arm_bits();
                for (_, sub) in branches {
                    bits |= sub.overlapping_arm_bits();
                }
                bits
            }
        }
    }

    fn is_constant(&self) -> Option<u64> {
        match self {
            LookaheadNode::Mask(m) => Some(*m),
            LookaheadNode::Switch { .. } => None,
        }
    }
}

fn full_arm_mask(len: usize) -> u64 {
    if len >= 64 {
        u64::MAX
    } else {
        (1u64 << len) - 1
    }
}

fn bitset_from_toks(toks: &[u16], num_terms: usize) -> FixedBitSet {
    let mut bs = FixedBitSet::with_capacity(num_terms);
    for &t in toks {
        if (t as usize) < num_terms {
            bs.insert(t as usize);
        }
    }
    bs
}

fn build_lookahead_trie_for_prefix(
    plan: &PackratPlan,
    first1: &PackratFirst1,
    arms: &[LookaheadArm<'_>],
    arm_list: &[usize],
    active_mask: u64,
    prefix: &[PrefixSlot<'_>],
) -> LookaheadNode {
    let offset = prefix.len();
    let num_terms = first1.num_terms;
    if offset >= PACKRAT_MAX_LOOKAHEAD_K || active_mask == 0 {
        return LookaheadNode::Mask(active_mask);
    }

    let mut eval = PrefixEvalCtx::new(plan, first1, prefix);
    let mut wildcard_mask = 0u64;
    let mut per_arm_next: Vec<(usize, FixedBitSet)> = Vec::new();
    let mut union_next = FixedBitSet::with_capacity(num_terms);

    for (k, &arm_idx) in arm_list.iter().enumerate() {
        let bit = 1u64 << k;
        if (active_mask & bit) == 0 {
            continue;
        }
        let r = eval.eval_arm(&arms[arm_idx]);
        if r.overflow || r.complete_lens != 0 {
            wildcard_mask |= bit;
        } else {
            union_next.union_with(&r.next_first);
            per_arm_next.push((k, r.next_first));
        }
    }

    if wildcard_mask == active_mask {
        return LookaheadNode::Mask(active_mask);
    }

    let mut mask_to_toks: BTreeMap<u64, Vec<u16>> = BTreeMap::new();
    for t in union_next.ones() {
        if t >= num_terms {
            continue;
        }
        let mut m = wildcard_mask;
        for (k, next_set) in &per_arm_next {
            if next_set.contains(t) {
                m |= 1u64 << *k;
            }
        }
        if m != wildcard_mask {
            mask_to_toks.entry(m).or_default().push(t as u16);
        }
    }

    if mask_to_toks.is_empty() {
        return LookaheadNode::Mask(wildcard_mask);
    }

    if mask_to_toks.len() > PACKRAT_MAX_SWITCH_BRANCHES {
        return LookaheadNode::Mask(active_mask);
    }

    if arm_list.len() == 1 {
        let total_toks: usize = mask_to_toks.values().map(Vec::len).sum();
        if total_toks > PACKRAT_MAX_SINGLE_GUARD_TOKS {
            return LookaheadNode::Mask(active_mask);
        }
    }

    let mut sub_entries: Vec<(Vec<u16>, LookaheadNode)> = Vec::with_capacity(mask_to_toks.len());
    let mut any_differs_from_default = false;
    for (sub_mask, sub_toks) in mask_to_toks {
        let sub_node = if offset + 1 < PACKRAT_MAX_LOOKAHEAD_K
            && (sub_mask.count_ones() >= 2
                || (arm_list.len() == 1
                    && sub_mask == 1
                    && sub_toks.len() <= PACKRAT_MAX_PER_TOKEN_SPLIT))
        {
            if sub_toks.len() == 1 {
                let mut next_prefix = prefix.to_vec();
                next_prefix.push(PrefixSlot::Single(sub_toks[0]));
                build_lookahead_trie_for_prefix(
                    plan,
                    first1,
                    arms,
                    arm_list,
                    sub_mask,
                    &next_prefix,
                )
            } else {
                let bs = bitset_from_toks(&sub_toks, num_terms);
                let mut next_prefix = prefix.to_vec();
                next_prefix.push(PrefixSlot::Set(&bs));
                build_lookahead_trie_for_prefix(
                    plan,
                    first1,
                    arms,
                    arm_list,
                    sub_mask,
                    &next_prefix,
                )
            }
        } else {
            LookaheadNode::Mask(sub_mask)
        };
        if sub_node != LookaheadNode::Mask(wildcard_mask) {
            any_differs_from_default = true;
            sub_entries.push((sub_toks, sub_node));
        }
    }

    if !any_differs_from_default {
        return LookaheadNode::Mask(wildcard_mask);
    }

    // Merge branches that simplified to identical subtrees.
    let mut merged: BTreeMap<LookaheadNode, Vec<u16>> = BTreeMap::new();
    for (toks, node) in sub_entries {
        merged.entry(node).or_default().extend(toks);
    }
    let mut branches: Vec<(Vec<u16>, LookaheadNode)> = merged
        .into_iter()
        .map(|(node, mut toks)| {
            toks.sort_unstable();
            toks.dedup();
            (toks, node)
        })
        .collect();
    branches.sort_by_key(|(toks, _)| toks.first().copied().unwrap_or(u16::MAX));

    LookaheadNode::Switch {
        offset,
        branches,
        default: Box::new(LookaheadNode::Mask(wildcard_mask)),
    }
}

/// Refine a colliding `FIRST_1` arm group (`arm_list.len() >= 2`, `<= 64`) using `LL(2..=4)`.
///
/// Returns one or more `(toks, Option<LookaheadNode>)` entries partitioning `toks`.
/// When `Option<LookaheadNode>` is `None`, no `k >= 2` narrowing was possible for those tokens.
fn refine_arm_group(
    plan: &PackratPlan,
    first1: &PackratFirst1,
    arms: &[LookaheadArm<'_>],
    arm_list: &[usize],
    toks: &[u16],
) -> Vec<(Vec<u16>, Option<LookaheadNode>)> {
    if arm_list.len() < 2 || arm_list.len() > 64 || toks.is_empty() {
        return vec![(toks.to_vec(), None)];
    }
    let all_mask = full_arm_mask(arm_list.len());

    if toks.len() == 1 {
        let prefix = [PrefixSlot::Single(toks[0])];
        let node = build_lookahead_trie_for_prefix(plan, first1, arms, arm_list, all_mask, &prefix);
        let opt = if node.is_constant() == Some(all_mask) {
            None
        } else {
            Some(node)
        };
        return vec![(toks.to_vec(), opt)];
    }

    let bs = bitset_from_toks(toks, first1.num_terms);
    let set_prefix = [PrefixSlot::Set(&bs)];
    let combined =
        build_lookahead_trie_for_prefix(plan, first1, arms, arm_list, all_mask, &set_prefix);
    let combined_overlap = combined.overlapping_arm_bits();

    // If the combined token set already resolves all overlap, or the token set is large,
    // keep the compact combined trie without splitting per token.
    if combined_overlap == 0 || toks.len() > PACKRAT_MAX_PER_TOKEN_SPLIT {
        let opt = if combined.is_constant() == Some(all_mask) {
            None
        } else {
            Some(combined)
        };
        return vec![(toks.to_vec(), opt)];
    }

    // Small token group with remaining overlap: check whether per-token dispatch narrows better.
    let mut per_tok: BTreeMap<Option<LookaheadNode>, Vec<u16>> = BTreeMap::new();
    let mut split_overlap_union = 0u64;
    let mut any_better = false;
    for &t in toks {
        let prefix = [PrefixSlot::Single(t)];
        let node = build_lookahead_trie_for_prefix(plan, first1, arms, arm_list, all_mask, &prefix);
        let ov = node.overlapping_arm_bits();
        split_overlap_union |= ov;
        if ov.count_ones() < combined_overlap.count_ones()
            || (node != combined && combined.is_constant() == Some(all_mask))
        {
            any_better = true;
        }
        let opt = if node.is_constant() == Some(all_mask) {
            None
        } else {
            Some(node)
        };
        per_tok.entry(opt).or_default().push(t);
    }

    if any_better && split_overlap_union.count_ones() <= combined_overlap.count_ones() {
        let mut out: Vec<(Vec<u16>, Option<LookaheadNode>)> = per_tok
            .into_iter()
            .map(|(node, mut ts)| {
                ts.sort_unstable();
                (ts, node)
            })
            .collect();
        out.sort_by_key(|(ts, _)| ts.first().copied().unwrap_or(u16::MAX));
        out
    } else {
        let opt = if combined.is_constant() == Some(all_mask) {
            None
        } else {
            Some(combined)
        };
        vec![(toks.to_vec(), opt)]
    }
}

/// Build an `LL(2..=4)` boolean lookahead guard for a single non-nullable body (`Optional`/`Repeat`)
/// given `self.cur` is already known to be in `toks` (`FIRST_1(body)`).
///
/// Returns `None` if `body` can complete in 1 token for all tokens in `toks` (no `k >= 2` filter).
fn build_body_llk_guard(
    plan: &PackratPlan,
    first1: &PackratFirst1,
    body: &[PackratOp],
    toks: &[u16],
) -> Option<Vec<(Vec<u16>, Option<LookaheadNode>)>> {
    if toks.is_empty() {
        return None;
    }
    let arms = [LookaheadArm::Ops(body)];
    let arm_list = [0usize];

    if toks.len() == 1 {
        let prefix = [PrefixSlot::Single(toks[0])];
        let node = build_lookahead_trie_for_prefix(plan, first1, &arms, &arm_list, 1u64, &prefix);
        if node.is_constant() == Some(1u64) {
            return None;
        }
        return Some(vec![(toks.to_vec(), Some(node))]);
    }

    let bs = bitset_from_toks(toks, first1.num_terms);
    let set_prefix = [PrefixSlot::Set(&bs)];
    let combined =
        build_lookahead_trie_for_prefix(plan, first1, &arms, &arm_list, 1u64, &set_prefix);
    if combined.is_constant() != Some(1u64) {
        return Some(vec![(toks.to_vec(), Some(combined))]);
    }

    if toks.len() > PACKRAT_MAX_PER_TOKEN_SPLIT {
        return None;
    }

    let mut per_tok: BTreeMap<Option<LookaheadNode>, Vec<u16>> = BTreeMap::new();
    let mut any_narrowed = false;
    for &t in toks {
        let prefix = [PrefixSlot::Single(t)];
        let node = build_lookahead_trie_for_prefix(plan, first1, &arms, &arm_list, 1u64, &prefix);
        let opt = if node.is_constant() == Some(1u64) {
            None
        } else {
            any_narrowed = true;
            Some(node)
        };
        per_tok.entry(opt).or_default().push(t);
    }
    if !any_narrowed {
        return None;
    }
    let mut out: Vec<(Vec<u16>, Option<LookaheadNode>)> = per_tok
        .into_iter()
        .map(|(node, mut ts)| {
            ts.sort_unstable();
            (ts, node)
        })
        .collect();
    out.sort_by_key(|(ts, _)| ts.first().copied().unwrap_or(u16::MAX));
    Some(out)
}

fn lookahead_node_matches_prefix(node: &LookaheadNode, extra_tokens: &[u16]) -> bool {
    match node {
        LookaheadNode::Mask(m) => (*m & 1u64) != 0,
        LookaheadNode::Switch {
            offset,
            branches,
            default,
        } => {
            let Some(&tok) = extra_tokens.get(offset - 1) else {
                return true;
            };
            for (toks, sub) in branches {
                if toks.binary_search(&tok).is_ok() {
                    return lookahead_node_matches_prefix(sub, extra_tokens);
                }
            }
            lookahead_node_matches_prefix(default, extra_tokens)
        }
    }
}

fn body_and_tail_disjoint_at_prefix(
    plan: &PackratPlan,
    first1: &PackratFirst1,
    body: &[PackratOp],
    body_guard: &LookaheadNode,
    tails: &[&[PackratOp]],
    exit_follow: &FixedBitSet,
    prefix: &[u16],
) -> bool {
    let d = prefix.len();
    if d >= PACKRAT_MAX_LOOKAHEAD_K {
        return false;
    }
    let slots: Vec<PrefixSlot<'_>> = prefix.iter().copied().map(PrefixSlot::Single).collect();
    let mut eval = PrefixEvalCtx::new(plan, first1, &slots);

    let r_body = eval.eval_ops(body, 0);
    if r_body.overflow || r_body.complete_lens != 0 {
        return false;
    }
    let r_tail = eval.eval_tails(tails, 0);
    if r_tail.overflow {
        return false;
    }
    // If the tail can complete strictly BEFORE offset `d`, we only have FOLLOW_1
    // (not FOLLOW_k) beyond exit, so conservatively report overlap.
    let earlier_mask = (1u8 << d) - 1;
    if (r_tail.complete_lens & earlier_mask) != 0 {
        return false;
    }
    let tail_completed_at_d = (r_tail.complete_lens & (1u8 << d)) != 0;
    let mut tail_next = r_tail.next_first;
    if tail_completed_at_d {
        if exit_follow.contains(first1.num_terms) {
            let mut extra_eof = prefix[1..].to_vec();
            extra_eof.push(u16::MAX);
            if lookahead_node_matches_prefix(body_guard, &extra_eof) {
                return false;
            }
        }
        for t in exit_follow.ones() {
            if t < first1.num_terms {
                tail_next.insert(t);
            }
        }
    }

    // Filter `body_next` by tokens that the actual emitted `body_guard` allows at `prefix[1..] ++ [t]`.
    let mut overlap: Vec<u16> = Vec::new();
    for t in tail_next.ones() {
        if t >= first1.num_terms {
            continue;
        }
        let mut extra = prefix[1..].to_vec();
        extra.push(t as u16);
        if r_body.next_first.contains(t) || lookahead_node_matches_prefix(body_guard, &extra) {
            if r_body.next_first.contains(t) {
                overlap.push(t as u16);
            } else {
                // `body_guard` didn't prune `t` (e.g. truncated at shallower depth or budget),
                // so the runtime guard would still enter `body` on `t`.
                return false;
            }
        }
    }

    if overlap.is_empty() {
        return true;
    }
    if d + 1 >= PACKRAT_MAX_LOOKAHEAD_K
        || tail_completed_at_d
        || overlap.len() > PACKRAT_MAX_PER_TOKEN_SPLIT
    {
        return false;
    }

    for t in overlap {
        let mut next_prefix = prefix.to_vec();
        next_prefix.push(t);
        if !body_and_tail_disjoint_at_prefix(
            plan,
            first1,
            body,
            body_guard,
            tails,
            exit_follow,
            &next_prefix,
        ) {
            return false;
        }
    }
    true
}

fn ops_reach_pred_inner(
    plan: &PackratPlan,
    ops: &[PackratOp],
    include_not: bool,
    visited_rules: &mut [bool],
    visited_pratt: &mut [bool],
) -> bool {
    for op in ops {
        match op {
            PackratOp::And(_) => return true,
            PackratOp::Not(_) => {
                if include_not {
                    return true;
                }
            }
            PackratOp::TagField { body, .. }
            | PackratOp::Optional(body)
            | PackratOp::Repeat { body, .. } => {
                if ops_reach_pred_inner(plan, body, include_not, visited_rules, visited_pratt) {
                    return true;
                }
            }
            PackratOp::OrderedChoice(arms) => {
                for arm in arms {
                    if ops_reach_pred_inner(plan, arm, include_not, visited_rules, visited_pratt) {
                        return true;
                    }
                }
            }
            PackratOp::Call(rid) => {
                let idx = rid.index();
                if idx < visited_rules.len() && !visited_rules[idx] {
                    visited_rules[idx] = true;
                    if let Some(Some(rp)) = plan.rules.get(*rid)
                        && ops_reach_pred_inner(
                            plan,
                            &rp.body,
                            include_not,
                            visited_rules,
                            visited_pratt,
                        )
                    {
                        return true;
                    }
                }
            }
            PackratOp::Pratt(op_id) => {
                let idx = op_id.index();
                if idx < visited_pratt.len() && !visited_pratt[idx] {
                    visited_pratt[idx] = true;
                    if let Some(pratt) = plan.pratt.get(*op_id) {
                        for a in &pratt.atoms {
                            if ops_reach_pred_inner(
                                plan,
                                &a.ops,
                                include_not,
                                visited_rules,
                                visited_pratt,
                            ) {
                                return true;
                            }
                        }
                        for p in &pratt.prefix {
                            if ops_reach_pred_inner(
                                plan,
                                &p.head_ops,
                                include_not,
                                visited_rules,
                                visited_pratt,
                            ) {
                                return true;
                            }
                        }
                        for l in &pratt.led {
                            if ops_reach_pred_inner(
                                plan,
                                &l.op_ops,
                                include_not,
                                visited_rules,
                                visited_pratt,
                            ) || ops_reach_pred_inner(
                                plan,
                                &l.second_ops,
                                include_not,
                                visited_rules,
                                visited_pratt,
                            ) {
                                return true;
                            }
                        }
                    }
                }
            }
            PackratOp::StartNode(_)
            | PackratOp::FinishNode
            | PackratOp::Expect(_)
            | PackratOp::Adjacent => {}
        }
    }
    false
}

fn ops_reach_predicate(plan: &PackratPlan, ops: &[PackratOp]) -> bool {
    let mut vr = vec![false; plan.rules.len()];
    let mut vp = vec![false; plan.pratt.len()];
    ops_reach_pred_inner(plan, ops, true, &mut vr, &mut vp)
}

fn ops_have_leading_zero_width_effect_inner(
    plan: &PackratPlan,
    first1: &PackratFirst1,
    ops: &[PackratOp],
    visited_rules: &mut [bool],
    visited_pratt: &mut [bool],
) -> bool {
    for op in ops {
        match op {
            PackratOp::StartNode(_) | PackratOp::FinishNode => continue,
            PackratOp::Expect(_) => break,
            PackratOp::And(_) | PackratOp::Not(_) | PackratOp::Adjacent => return true,
            PackratOp::TagField { body, .. } => {
                if ops_have_leading_zero_width_effect_inner(
                    plan,
                    first1,
                    body,
                    visited_rules,
                    visited_pratt,
                ) {
                    return true;
                }
                if !first1.ops_info(body).0 {
                    break;
                }
            }
            PackratOp::OrderedChoice(arms) => {
                if arms.is_empty() {
                    return true;
                }
                for arm in arms {
                    if ops_have_leading_zero_width_effect_inner(
                        plan,
                        first1,
                        arm,
                        visited_rules,
                        visited_pratt,
                    ) {
                        return true;
                    }
                }
                if !first1.op_info(op).0 {
                    break;
                }
            }
            PackratOp::Optional(body) => {
                if ops_have_leading_zero_width_effect_inner(
                    plan,
                    first1,
                    body,
                    visited_rules,
                    visited_pratt,
                ) {
                    return true;
                }
            }
            PackratOp::Repeat { min, max, body } => {
                if *max != Some(0)
                    && ops_have_leading_zero_width_effect_inner(
                        plan,
                        first1,
                        body,
                        visited_rules,
                        visited_pratt,
                    )
                {
                    return true;
                }
                if *min > 0 && !first1.ops_info(body).0 {
                    break;
                }
            }
            PackratOp::Call(rid) => {
                let idx = rid.index();
                if first1.rule_nullable.get(idx).copied().unwrap_or(false) {
                    return true;
                }
                if idx < visited_rules.len() && !visited_rules[idx] {
                    visited_rules[idx] = true;
                    if let Some(Some(rp)) = plan.rules.get(*rid)
                        && ops_have_leading_zero_width_effect_inner(
                            plan,
                            first1,
                            &rp.body,
                            visited_rules,
                            visited_pratt,
                        )
                    {
                        return true;
                    }
                }
                break;
            }
            PackratOp::Pratt(op_id) => {
                let idx = op_id.index();
                if first1.pratt_nullable.get(idx).copied().unwrap_or(false) {
                    return true;
                }
                if idx < visited_pratt.len() && !visited_pratt[idx] {
                    visited_pratt[idx] = true;
                    if let Some(pratt) = plan.pratt.get(*op_id) {
                        for a in &pratt.atoms {
                            if ops_have_leading_zero_width_effect_inner(
                                plan,
                                first1,
                                &a.ops,
                                visited_rules,
                                visited_pratt,
                            ) {
                                return true;
                            }
                        }
                        for p in &pratt.prefix {
                            if ops_have_leading_zero_width_effect_inner(
                                plan,
                                first1,
                                &p.head_ops,
                                visited_rules,
                                visited_pratt,
                            ) {
                                return true;
                            }
                        }
                    }
                }
                break;
            }
        }
    }
    false
}

fn ops_have_leading_zero_width_effect(
    plan: &PackratPlan,
    first1: &PackratFirst1,
    ops: &[PackratOp],
) -> bool {
    let mut vr = vec![false; plan.rules.len()];
    let mut vp = vec![false; plan.pratt.len()];
    ops_have_leading_zero_width_effect_inner(plan, first1, ops, &mut vr, &mut vp)
}

fn optional_disjoint_from_continuation(
    plan: &PackratPlan,
    first1: &PackratFirst1,
    body: &[PackratOp],
    b_first: &FixedBitSet,
    tails: &[&[PackratOp]],
    after_follow: &FixedBitSet,
    exit_follow: &FixedBitSet,
) -> bool {
    if follow_disjoint_from_first(b_first, after_follow) {
        return true;
    }
    if ops_reach_predicate(plan, body) {
        return false;
    }
    let toks: Vec<u16> = b_first.ones().map(|t| t as u16).collect();
    let Some(guard_entries) = build_body_llk_guard(plan, first1, body, &toks) else {
        return false;
    };
    let overlap_toks: Vec<u16> = b_first
        .ones()
        .filter(|&t| after_follow.contains(t))
        .map(|t| t as u16)
        .collect();
    if overlap_toks.len() > 16 {
        return false;
    }
    for t0 in overlap_toks {
        let guard_for_t0 = guard_entries
            .iter()
            .find(|(ts, _)| ts.binary_search(&t0).is_ok())
            .and_then(|(_, g)| g.as_ref());
        let Some(guard_node) = guard_for_t0 else {
            return false;
        };
        if !body_and_tail_disjoint_at_prefix(
            plan,
            first1,
            body,
            guard_node,
            tails,
            exit_follow,
            &[t0],
        ) {
            return false;
        }
    }
    true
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

#[allow(clippy::too_many_arguments)]
fn scan_backtrack_sites(
    plan: &PackratPlan,
    ops: &[PackratOp],
    outer_tails: &[&[PackratOp]],
    slice_follow: &FixedBitSet,
    tails_exit_follow: &FixedBitSet,
    first1: &PackratFirst1,
    use_llk: bool,
    enclosing_rule: Option<RuleId>,
    enclosing_pratt: Option<OpRuleId>,
    rule_seeds: &mut [bool],
    pratt_seeds: &mut [bool],
) {
    let mut after_follows: Vec<FixedBitSet> =
        vec![FixedBitSet::with_capacity(slice_follow.len()); ops.len()];
    let mut cur_follow = slice_follow.clone();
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
        let mut cur_tails: Vec<&[PackratOp]> = Vec::with_capacity(outer_tails.len() + 1);
        if i + 1 < ops.len() {
            cur_tails.push(&ops[i + 1..]);
        }
        cur_tails.extend_from_slice(outer_tails);

        match op {
            PackratOp::TagField { body, .. } => {
                scan_backtrack_sites(
                    plan,
                    body,
                    &cur_tails,
                    &after_follows[i],
                    tails_exit_follow,
                    first1,
                    use_llk,
                    enclosing_rule,
                    enclosing_pratt,
                    rule_seeds,
                    pratt_seeds,
                );
            }
            PackratOp::OrderedChoice(arms) => {
                if arms.len() >= 2 {
                    let any_leading_zw = !use_llk
                        && arms
                            .iter()
                            .any(|arm| ops_have_leading_zero_width_effect(plan, first1, arm));
                    let arm_infos: Vec<(bool, FixedBitSet)> =
                        arms.iter().map(|arm| first1.ops_info(arm)).collect();
                    let can_dispatch = !any_leading_zw
                        && first1.num_terms > 0
                        && arm_infos
                            .iter()
                            .all(|(null, f)| !null && f.count_ones(..) > 0);
                    if can_dispatch {
                        let firsts: Vec<FixedBitSet> =
                            arm_infos.into_iter().map(|(_, f)| f).collect();
                        let (groups, _) = group_arms_by_first1(&firsts, first1.num_terms);
                        let la_arms: Vec<LookaheadArm<'_>> =
                            arms.iter().map(|a| LookaheadArm::Ops(a)).collect();
                        for (arm_list, toks) in &groups {
                            if arm_list.len() >= 2 {
                                if !use_llk {
                                    for &ai in arm_list {
                                        seed_targets_in_ops(&arms[ai], rule_seeds, pratt_seeds);
                                    }
                                    continue;
                                }
                                let refined =
                                    refine_arm_group(plan, first1, &la_arms, arm_list, toks);
                                let mut overlap_bits = 0u64;
                                let mut unrefined = false;
                                for (_, node_opt) in &refined {
                                    if let Some(node) = node_opt {
                                        overlap_bits |= node.overlapping_arm_bits();
                                    } else {
                                        unrefined = true;
                                        break;
                                    }
                                }
                                if unrefined {
                                    for &ai in arm_list {
                                        seed_targets_in_ops(&arms[ai], rule_seeds, pratt_seeds);
                                    }
                                } else if overlap_bits != 0 {
                                    for (k, &ai) in arm_list.iter().enumerate() {
                                        if (overlap_bits & (1u64 << k)) != 0 {
                                            seed_targets_in_ops(&arms[ai], rule_seeds, pratt_seeds);
                                        }
                                    }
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
                        plan,
                        arm,
                        &cur_tails,
                        &after_follows[i],
                        tails_exit_follow,
                        first1,
                        use_llk,
                        enclosing_rule,
                        enclosing_pratt,
                        rule_seeds,
                        pratt_seeds,
                    );
                }
            }
            PackratOp::Optional(body) => {
                let (b_null, b_first) = first1.ops_info(body);
                let disjoint = !b_null
                    && if use_llk {
                        optional_disjoint_from_continuation(
                            plan,
                            first1,
                            body,
                            &b_first,
                            &cur_tails,
                            &after_follows[i],
                            tails_exit_follow,
                        )
                    } else {
                        !ops_have_leading_zero_width_effect(plan, first1, body)
                            && follow_disjoint_from_first(&b_first, &after_follows[i])
                    };
                if !disjoint {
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
                    plan,
                    body,
                    &cur_tails,
                    &after_follows[i],
                    tails_exit_follow,
                    first1,
                    use_llk,
                    enclosing_rule,
                    enclosing_pratt,
                    rule_seeds,
                    pratt_seeds,
                );
            }
            PackratOp::Repeat { min, max, body } => {
                if max.is_none_or(|m| m > *min) {
                    let (b_null, b_first) = first1.ops_info(body);
                    let disjoint = !b_null
                        && if use_llk {
                            optional_disjoint_from_continuation(
                                plan,
                                first1,
                                body,
                                &b_first,
                                &cur_tails,
                                &after_follows[i],
                                tails_exit_follow,
                            )
                        } else {
                            !ops_have_leading_zero_width_effect(plan, first1, body)
                                && follow_disjoint_from_first(&b_first, &after_follows[i])
                        };
                    if !disjoint {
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
                let (body_tails, body_exit): (&[&[PackratOp]], &FixedBitSet) =
                    if max.is_none_or(|m| m > 1) {
                        (&[], &body_follow)
                    } else {
                        (&cur_tails, tails_exit_follow)
                    };
                scan_backtrack_sites(
                    plan,
                    body,
                    body_tails,
                    &body_follow,
                    body_exit,
                    first1,
                    use_llk,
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
                    plan,
                    body,
                    &cur_tails,
                    &after_follows[i],
                    tails_exit_follow,
                    first1,
                    use_llk,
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
    fn compute(plan: &PackratPlan, first1: &PackratFirst1, use_llk: bool) -> Self {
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
                plan,
                &rp.body,
                &[],
                &first1.rule_follow1[rid.index()],
                &first1.rule_follow1[rid.index()],
                first1,
                use_llk,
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

            // NUD overlap check (refined by LL(2..=4))
            let total_nud = pratt.prefix.len() + pratt.atoms.len();
            if total_nud >= 2 {
                let mut nud_infos = Vec::with_capacity(total_nud);
                let mut nud_arms: Vec<LookaheadArm<'_>> = Vec::with_capacity(total_nud);
                for p in &pratt.prefix {
                    nud_infos.push(first1.ops_info(&p.head_ops));
                    nud_arms.push(LookaheadArm::PrattPrefix {
                        op_id,
                        head_ops: &p.head_ops,
                    });
                }
                for a in &pratt.atoms {
                    nud_infos.push(first1.ops_info(&a.ops));
                    nud_arms.push(LookaheadArm::Ops(&a.ops));
                }
                let any_nud_leading_zw =
                    !use_llk
                        && (pratt.prefix.iter().any(|p| {
                            ops_have_leading_zero_width_effect(plan, first1, &p.head_ops)
                        }) || pratt
                            .atoms
                            .iter()
                            .any(|a| ops_have_leading_zero_width_effect(plan, first1, &a.ops)));
                let can_dispatch_nud = !any_nud_leading_zw
                    && first1.num_terms > 0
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
                    for (arm_list, toks) in &groups {
                        if arm_list.len() >= 2 {
                            if !use_llk {
                                for &ai in arm_list {
                                    seed_nud_arm(ai);
                                }
                                continue;
                            }
                            let refined = refine_arm_group(plan, first1, &nud_arms, arm_list, toks);
                            let mut overlap_bits = 0u64;
                            let mut unrefined = false;
                            for (_, node_opt) in &refined {
                                if let Some(node) = node_opt {
                                    overlap_bits |= node.overlapping_arm_bits();
                                } else {
                                    unrefined = true;
                                    break;
                                }
                            }
                            if unrefined {
                                for &ai in arm_list {
                                    seed_nud_arm(ai);
                                }
                            } else if overlap_bits != 0 {
                                for (k, &ai) in arm_list.iter().enumerate() {
                                    if (overlap_bits & (1u64 << k)) != 0 {
                                        seed_nud_arm(ai);
                                    }
                                }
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
                    plan,
                    &atom.ops,
                    &[],
                    pratt_exit,
                    pratt_exit,
                    first1,
                    use_llk,
                    None,
                    Some(op_id),
                    &mut rule_memo,
                    &mut pratt_memo,
                );
            }
            for pref in &pratt.prefix {
                scan_backtrack_sites(
                    plan,
                    &pref.head_ops,
                    &[],
                    &self_start_follow,
                    &self_start_follow,
                    first1,
                    use_llk,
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
                            plan,
                            &led.op_ops,
                            &[],
                            pratt_exit,
                            pratt_exit,
                            first1,
                            use_llk,
                            None,
                            Some(op_id),
                            &mut rule_memo,
                            &mut pratt_memo,
                        );
                    }
                    PrattLedKind::Binary => {
                        scan_backtrack_sites(
                            plan,
                            &led.op_ops,
                            &[],
                            &self_start_follow,
                            &self_start_follow,
                            first1,
                            use_llk,
                            None,
                            Some(op_id),
                            &mut rule_memo,
                            &mut pratt_memo,
                        );
                    }
                    PrattLedKind::Ternary => {
                        scan_backtrack_sites(
                            plan,
                            &led.op_ops,
                            &[],
                            &self_start_follow,
                            &self_start_follow,
                            first1,
                            use_llk,
                            None,
                            Some(op_id),
                            &mut rule_memo,
                            &mut pratt_memo,
                        );
                        scan_backtrack_sites(
                            plan,
                            &led.second_ops,
                            &[],
                            &self_start_follow,
                            &self_start_follow,
                            first1,
                            use_llk,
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

fn remap_mask(local_mask: u64, arm_list: &[usize]) -> u64 {
    let mut out = 0u64;
    for (k, &arm_idx) in arm_list.iter().enumerate() {
        if (local_mask & (1u64 << k)) != 0 {
            out |= 1u64 << arm_idx;
        }
    }
    out
}

fn remap_lookahead_node(node: LookaheadNode, arm_list: &[usize]) -> LookaheadNode {
    match node {
        LookaheadNode::Mask(m) => LookaheadNode::Mask(remap_mask(m, arm_list)),
        LookaheadNode::Switch {
            offset,
            branches,
            default,
        } => LookaheadNode::Switch {
            offset,
            branches: branches
                .into_iter()
                .map(|(toks, sub)| (toks, remap_lookahead_node(sub, arm_list)))
                .collect(),
            default: Box::new(remap_lookahead_node(*default, arm_list)),
        },
    }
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

pub(super) fn emit_packrat_parser(
    out: &mut String,
    compiled: &CompiledGrammar,
    plan: &PackratPlan,
    names: &RustNames,
) {
    let first1 = PackratFirst1::compute(compiled, plan);
    let fast_memo = PackratMemoPlan::compute(plan, &first1, true);
    let mut full_memo = PackratMemoPlan::compute(plan, &first1, false);
    for (full, &fast) in full_memo.rule_memo.iter_mut().zip(&fast_memo.rule_memo) {
        *full |= fast;
    }
    for (full, &fast) in full_memo.pratt_memo.iter_mut().zip(&fast_memo.pratt_memo) {
        *full |= fast;
    }
    full_memo.any_memo |= fast_memo.any_memo;
    let any_memo = full_memo.any_memo;
    let fast_any_memo = fast_memo.any_memo;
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
    Ok(Parsed {{ tree: parse_with::<Cst>(source)? }})
}}

#[allow(dead_code)]
pub fn parse_with<R: Reducer>(source: &str) -> Result<R::Output<'_>, ParseError> {{
    packrat_rt::parse_impl::<R>(source)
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

    // In the strict fast pass each front bucket moves only to a later token.
    // A displaced key can miss once more, but its next insertion must go into
    // the permanent table. Never evict there: a bounded cache alone can turn
    // recursive ordered choices back into exponential searches.
    struct MemoTable<const TRACK_ERRORS: bool> {{
        front: Vec<MemoSlot>,
        slots: Vec<MemoSlot>,
        len: usize,
    }}

    impl<const TRACK_ERRORS: bool> MemoTable<TRACK_ERRORS> {{
        #[inline]
        fn empty() -> Self {{
            Self {{
                front: Vec::new(),
                slots: Vec::new(),
                len: 0,
            }}
        }}

        fn init_with_token_hint(&mut self, token_count: usize) {{
            // Replaying a failure must not change diagnostic order or recovery.
            if TRACK_ERRORS {{
                let cap = token_count.next_power_of_two().clamp(64, 1 << 18);
                self.slots = vec![MemoSlot::EMPTY; cap];
            }} else {{
                let cap = token_count.next_power_of_two().clamp(64, 512);
                self.front = vec![MemoSlot::EMPTY; cap];
            }}
        }}

        #[inline]
        fn front_index(&self, key: u64) -> usize {{
            // Both key formats put the token position in the low word.
            let pos = key as u32;
            let rule = (key >> 40) as u32;
            pos.wrapping_mul(37).wrapping_add(rule) as usize & (self.front.len() - 1)
        }}

        #[inline]
        fn hash_key(key: u64) -> usize {{
            let h = (key ^ (key >> 32)).wrapping_mul(0x517cc1b727220a95);
            (h ^ (h >> 32)) as usize
        }}

        #[inline]
        fn get(&self, key: u64) -> Option<MemoResult> {{
            if !TRACK_ERRORS {{
                let slot = self.front[self.front_index(key)];
                if slot.key == key && slot.tag_and_pos != TAG_EMPTY {{
                    return Some(slot.into_result());
                }}
                if key as u32 > slot.key as u32 || self.slots.is_empty() {{
                    return None;
                }}
            }}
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

        #[inline(always)]
        fn insert(&mut self, key: u64, res: MemoResult) {{
            if !TRACK_ERRORS {{
                let idx = self.front_index(key);
                let slot = &mut self.front[idx];
                if slot.tag_and_pos == TAG_EMPTY || key as u32 > slot.key as u32 || slot.key == key {{
                    *slot = MemoSlot::from_result(key, res);
                    return;
                }}
            }}
            self.insert_permanent(key, res);
        }}

        #[inline(never)]
        fn insert_permanent(&mut self, key: u64, res: MemoResult) {{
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
        memo: MemoTable<TRACK_ERRORS>,
        memo_edges: Vec<Edge>,
        memo_spans: Vec<(u32, u32)>,"
    } else {
        ""
    };

    let mut ctx = EmitPackratCtx {
        plan,
        names,
        first1: &first1,
        any_memo,
        var_counter: 0,
        max_k_used: 1,
    };
    let mut body_buf = String::with_capacity(plan.rules.len().saturating_mul(256));
    for (rid, rule_opt) in plan.rules.iter() {
        let Some(rule_plan) = rule_opt else {
            continue;
        };
        let memo_fast = fast_memo.rule_memo[rid.index()];
        let memo_full = full_memo.rule_memo[rid.index()];
        emit_rule_fn(
            &mut body_buf,
            rid,
            &rule_plan.body,
            memo_fast,
            memo_full,
            &mut ctx,
        );
    }
    for (op_id, pratt_plan) in plan.pratt.iter() {
        let memo_fast = fast_memo.pratt_memo[op_id.index()];
        let memo_full = full_memo.pratt_memo[op_id.index()];
        emit_pratt_fn(
            &mut body_buf,
            op_id,
            pratt_plan,
            memo_fast,
            memo_full,
            &mut ctx,
        );
    }
    let sentinels = ctx.max_k_used.clamp(1, PACKRAT_MAX_LOOKAHEAD_K);

    let extract_push_sentinels = if sentinels == 1 {
        "        non_trivia.push((tokens.len() - 1) as u32);".to_string()
    } else {
        format!(
            "        let eof_idx = (tokens.len() - {sentinels}) as u32;\n        for _ in 0..{sentinels} {{\n            non_trivia.push(eof_idx);\n        }}"
        )
    };
    let peek_method = if sentinels > 1 {
        "\n        #[inline(always)]\n        fn peek(&self, offset: usize) -> TokenKind {\n            self.load_cur(self.pos + offset)\n        }\n"
    } else {
        ""
    };

    let eager_activate_memo = if any_memo {
        "        parser.activate_memo();\n"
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
        let mut non_trivia = Vec::with_capacity(trivia_mask.len() + {sentinels});
        for (i, &is_t) in trivia_mask.iter().enumerate() {{
            if !is_t {{
                non_trivia.push(i as u32);
            }}
        }}
{extract_push_sentinels}
        non_trivia
    }}

    pub(super) fn parse_impl<'src, R: Reducer>(source: &'src str) -> Result<R::Output<'src>, ParseError> {{
        let (tokens, trivia_mask) = Lexer::tokenize_with_sentinels::<{sentinels}>(source)?;
        let non_trivia = if HAS_TRIVIA {{
            extract_non_trivia(&tokens, &trivia_mask)
        }} else {{
            Vec::new()
        }};
        let token_count = if HAS_TRIVIA {{
            non_trivia.len() - {sentinels}
        }} else {{
            tokens.len() - {sentinels}
        }};
        let init_cur = if HAS_TRIVIA {{
            tokens[non_trivia[0] as usize].kind
        }} else {{
            tokens[0].kind
        }};
        let (tokens, trivia_mask) = {{
            let mut parser = PackratParser::<'src, '_, false, false, R> {{
                source,
                non_trivia: &non_trivia,
                token_count,
                builder: Builder::new_with_sentinels(source, tokens, trivia_mask, {sentinels}),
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
                return Ok(parser.builder.finish_top());
            }}
            parser.builder.into_tokens()
        }};

        let mut parser = PackratParser::<'src, '_, false, true, R> {{
            source,
            non_trivia: &non_trivia,
            token_count,
            builder: Builder::new_with_sentinels(source, tokens, trivia_mask, {sentinels}),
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
{eager_activate_memo}        let start_ok = parser.parse_rule_{start_idx}();
        if start_ok && parser.pos == parser.token_count {{
            return Ok(parser.builder.finish_top());
        }}
        Err(parser.build_strict_error(start_ok))
    }}

    pub(super) fn parse_recovering_impl<'src>(
        source: &'src str,
        options: RecoveryOptions,
    ) -> ParseReport<'src> {{
        let (tokens, trivia_mask, errors) =
            Lexer::tokenize_recovering_with_sentinels::<{sentinels}>(source, options.max_errors);
        let non_trivia = if HAS_TRIVIA {{
            extract_non_trivia(&tokens, &trivia_mask)
        }} else {{
            Vec::new()
        }};
        let token_count = if HAS_TRIVIA {{
            non_trivia.len() - {sentinels}
        }} else {{
            tokens.len() - {sentinels}
        }};
        let init_cur = if HAS_TRIVIA {{
            tokens[non_trivia[0] as usize].kind
        }} else {{
            tokens[0].kind
        }};
        let mut parser = PackratParser::<'src, '_, true, true, Cst> {{
            source,
            non_trivia: &non_trivia,
            token_count,
            builder: TreeBuilder::new_with_sentinels(source, tokens, trivia_mask, {sentinels}),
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
{eager_activate_memo}        let start_ok = parser.parse_rule_{start_idx}();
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

    struct PackratParser<'src, 'nt, const RECOVERING: bool, const TRACK_ERRORS: bool, R: Reducer> {{
        source: &'src str,
        non_trivia: &'nt [u32],
        token_count: usize,
        builder: Builder<'src, R>,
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

    impl<'src, 'nt, const RECOVERING: bool, const TRACK_ERRORS: bool, R: Reducer>
        PackratParser<'src, 'nt, RECOVERING, TRACK_ERRORS, R>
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
{peek_method}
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
        let activate_cond = if fast_any_memo {
            "!self.backtracked"
        } else {
            "TRACK_ERRORS && !self.backtracked"
        };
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
            if {activate_cond} {{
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

    out.push_str(&body_buf);

    writeln!(out, "    }}\n}}").ok();
}

struct EmitPackratCtx<'a> {
    plan: &'a PackratPlan,
    names: &'a RustNames,
    first1: &'a PackratFirst1,
    any_memo: bool,
    var_counter: usize,
    max_k_used: usize,
}

impl EmitPackratCtx<'_> {
    fn next_id(&mut self) -> usize {
        let id = self.var_counter;
        self.var_counter += 1;
        id
    }

    fn note_k(&mut self, k: usize) {
        if k > self.max_k_used {
            self.max_k_used = k;
        }
    }
}

fn format_peek_cond(names: &RustNames, offset: usize, toks: &[u16]) -> String {
    if toks.len() == 1 {
        let v = &names.token_variants[toks[0] as usize];
        format!("self.peek({offset}) == TokenKind::{v}")
    } else {
        let pat = format_tok_pattern(names, toks);
        format!("matches!(self.peek({offset}), {pat})")
    }
}

fn format_lookahead_mask_expr(names: &RustNames, node: &LookaheadNode, depth: usize) -> String {
    match node {
        LookaheadNode::Mask(m) => format!("{m}u64"),
        LookaheadNode::Switch {
            offset,
            branches,
            default,
        } => {
            if branches.len() == 1 {
                let (toks, sub) = &branches[0];
                let cond = format_peek_cond(names, *offset, toks);
                let then_expr = format_lookahead_mask_expr(names, sub, depth + 1);
                let else_expr = format_lookahead_mask_expr(names, default, depth + 1);
                format!("if {cond} {{ {then_expr} }} else {{ {else_expr} }}")
            } else {
                let pad = "    ".repeat(depth);
                let mut s = format!("match self.peek({offset}) {{\n");
                for (toks, sub) in branches {
                    let pat = format_tok_pattern(names, toks);
                    let sub_expr = format_lookahead_mask_expr(names, sub, depth + 1);
                    let _ = writeln!(s, "{pad}    {pat} => {sub_expr},");
                }
                let def_expr = format_lookahead_mask_expr(names, default, depth + 1);
                let _ = writeln!(s, "{pad}    _ => {def_expr},");
                let _ = write!(s, "{pad}}}");
                s
            }
        }
    }
}

fn format_lookahead_bool_expr(names: &RustNames, node: &LookaheadNode, depth: usize) -> String {
    match node {
        LookaheadNode::Mask(m) => {
            if (*m & 1u64) != 0 {
                "true".to_string()
            } else {
                "false".to_string()
            }
        }
        LookaheadNode::Switch {
            offset,
            branches,
            default,
        } => {
            if branches.len() == 1 {
                let (toks, sub) = &branches[0];
                if default.is_constant() == Some(0) {
                    let cond = format_peek_cond(names, *offset, toks);
                    if sub.is_constant() == Some(1) {
                        return cond;
                    }
                    let sub_expr = format_lookahead_bool_expr(names, sub, depth + 1);
                    return format!("({cond}) && ({sub_expr})");
                }
                if default.is_constant() == Some(1) && sub.is_constant() == Some(0) {
                    if toks.len() == 1 {
                        let v = &names.token_variants[toks[0] as usize];
                        return format!("self.peek({offset}) != TokenKind::{v}");
                    }
                    let pat = format_tok_pattern(names, toks);
                    return format!("!matches!(self.peek({offset}), {pat})");
                }
            }
            let pad = "    ".repeat(depth);
            let mut s = format!("match self.peek({offset}) {{\n");
            for (toks, sub) in branches {
                let pat = format_tok_pattern(names, toks);
                let sub_expr = format_lookahead_bool_expr(names, sub, depth + 1);
                let _ = writeln!(s, "{pad}    {pat} => {sub_expr},");
            }
            let def_expr = format_lookahead_bool_expr(names, default, depth + 1);
            let _ = writeln!(s, "{pad}    _ => {def_expr},");
            let _ = write!(s, "{pad}}}");
            s
        }
    }
}

fn format_body_guard_expr(
    names: &RustNames,
    entries: &[(Vec<u16>, Option<LookaheadNode>)],
    depth: usize,
) -> String {
    if entries.len() == 1 {
        if let Some(node) = &entries[0].1 {
            return format_lookahead_bool_expr(names, node, depth);
        }
        return "true".to_string();
    }
    let pad = "    ".repeat(depth);
    let mut s = String::from("match self.cur {\n");
    for (toks, node_opt) in entries {
        if let Some(node) = node_opt {
            let pat = format_tok_pattern(names, toks);
            let expr = format_lookahead_bool_expr(names, node, depth + 1);
            let _ = writeln!(s, "{pad}    {pat} => {expr},");
        }
    }
    let _ = writeln!(s, "{pad}    _ => true,");
    let _ = write!(s, "{pad}}}");
    s
}

fn emit_rule_fn(
    out: &mut String,
    rid: RuleId,
    body: &[PackratOp],
    memo_fast: bool,
    memo_full: bool,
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
    if memo_full {
        let memo_cond = if memo_fast {
            "self.backtracked"
        } else {
            "TRACK_ERRORS && self.backtracked"
        };
        let fail_rollback = if memo_fast {
            "self.rollback_speculative(start_pos, start_mark);"
        } else {
            "if TRACK_ERRORS {
                    self.rollback_speculative(start_pos, start_mark);
                } else {
                    self.rollback(start_pos, start_mark);
                }"
        };
        writeln!(out, "        fn parse_rule_{idx}(&mut self) -> bool {{").ok();
        // A FIRST mismatch is cheaper to reject than to look up and cache.
        // Keep the diagnostic pass in grammar order, including leading predicates.
        let first = &ctx.first1.rule_first1[idx];
        if memo_fast
            && !ctx.first1.rule_nullable[idx]
            && (1..=PACKRAT_MAX_SINGLE_GUARD_TOKS).contains(&first.count_ones(..))
        {
            let toks: Vec<_> = first.ones().map(|t| t as u16).collect();
            let pat = format_tok_pattern(ctx.names, &toks);
            writeln!(
                out,
                "            if !TRACK_ERRORS && !matches!(self.cur, {pat}) {{
                return false;
            }}"
            )
            .ok();
        }
        writeln!(
            out,
            "            let start_pos = self.pos;
            let start_mark = self.builder.mark();
            let errors_before = if RECOVERING {{ self.errors.len() }} else {{ 0 }};

            if {memo_cond} && self.can_use_memo(errors_before) {{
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

        let rule_follow = ctx.first1.rule_follow1[idx].clone();
        emit_ops_block(out, body, &lbl, &rule_follow, ctx, None, 4);

        writeln!(
            out,
            "            }};
            if TRACK_ERRORS {{
                self.rule_stack.pop();
            }}

            if !ok {{
                {fail_rollback}
            }}

            if {memo_cond} && self.can_use_memo(errors_before) {{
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

        let rule_follow = ctx.first1.rule_follow1[idx].clone();
        emit_ops_block(out, body, &lbl, &rule_follow, ctx, None, 4);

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

fn compute_after_follows(
    ops: &[PackratOp],
    exit_follow: &FixedBitSet,
    first1: &PackratFirst1,
) -> Vec<FixedBitSet> {
    let mut after_follows: Vec<FixedBitSet> =
        vec![FixedBitSet::with_capacity(exit_follow.len()); ops.len()];
    let mut cur_follow = exit_follow.clone();
    for i in (0..ops.len()).rev() {
        after_follows[i] = cur_follow.clone();
        let (on, of) = first1.op_info(&ops[i]);
        if on {
            union_first_into_follow(&mut cur_follow, &of);
        } else {
            cur_follow.clear();
            union_first_into_follow(&mut cur_follow, &of);
        }
    }
    after_follows
}

fn pratt_self_start_follow(first1: &PackratFirst1, op_idx: usize) -> FixedBitSet {
    let follow_bits = first1.num_terms + 1;
    let mut f = FixedBitSet::with_capacity(follow_bits);
    union_first_into_follow(&mut f, &first1.pratt_first1[op_idx]);
    if first1.pratt_nullable[op_idx] {
        f.union_with(&first1.pratt_follow1[op_idx]);
    }
    f
}

fn emit_ops_block(
    out: &mut String,
    ops: &[PackratOp],
    fail_label: &str,
    exit_follow: &FixedBitSet,
    ctx: &mut EmitPackratCtx<'_>,
    mut known_first: Option<TermId>,
    depth: usize,
) {
    let mut open_nodes = Vec::new();
    let diverged = emit_ops_inner(
        out,
        ops,
        fail_label,
        exit_follow,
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

#[allow(clippy::too_many_arguments)]
fn emit_ops_inner(
    out: &mut String,
    ops: &[PackratOp],
    fail_label: &str,
    exit_follow: &FixedBitSet,
    ctx: &mut EmitPackratCtx<'_>,
    open_nodes: &mut Vec<(String, NodeKindId, Option<FieldId>)>,
    known_first: &mut Option<TermId>,
    depth: usize,
) -> bool {
    let pad = "    ".repeat(depth);
    let none_fld = &ctx.names.field_none_variant;
    let after_follows = compute_after_follows(ops, exit_follow, ctx.first1);
    for (op_idx, op) in ops.iter().enumerate() {
        let op_follow = &after_follows[op_idx];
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
                    if emit_ops_inner(
                        out,
                        body,
                        fail_label,
                        op_follow,
                        ctx,
                        open_nodes,
                        known_first,
                        depth,
                    ) {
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
                        op_follow,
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
                    if emit_ops_inner(
                        out,
                        body,
                        fail_label,
                        op_follow,
                        ctx,
                        open_nodes,
                        known_first,
                        depth,
                    ) {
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
                if can_dispatch && arms.len() <= 64 {
                    let firsts: Vec<FixedBitSet> = arm_infos.into_iter().map(|(_, f)| f).collect();
                    let (groups, _) = group_arms_by_first1(&firsts, ctx.first1.num_terms);
                    if !groups.is_empty() {
                        emit_choice_dispatch(out, arms, &groups, fail_label, op_follow, ctx, depth);
                        continue;
                    }
                }

                emit_choice_linear(out, arms, fail_label, op_follow, ctx, depth);
            }
            PackratOp::Optional(body) => {
                *known_first = None;
                let (b_null, b_first) = ctx.first1.ops_info(body);
                let toks: Vec<u16> = b_first.ones().map(|t| t as u16).collect();
                let guard = (!b_null && !toks.is_empty()).then_some(toks);
                let id = ctx.next_id();
                let opt_lbl = format!("'opt_{id}");
                if let Some(ref toks) = guard {
                    let cond_expr = if toks.len() == 1 {
                        let v = &ctx.names.token_variants[toks[0] as usize];
                        format!("self.cur == TokenKind::{v}")
                    } else {
                        let pat = format_tok_pattern(ctx.names, toks);
                        format!("matches!(self.cur, {pat})")
                    };
                    let llk_guard = if follow_disjoint_from_first(&b_first, op_follow) {
                        None
                    } else {
                        build_body_llk_guard(ctx.plan, ctx.first1, body, toks)
                    };
                    if let Some(ref entries) = llk_guard {
                        for (_, n_opt) in entries {
                            if let Some(n) = n_opt {
                                ctx.note_k(n.max_k());
                            }
                        }
                        let guard_expr = format_body_guard_expr(ctx.names, entries, depth + 1);
                        writeln!(
                            out,
                            "{pad}let enter_opt_{id} = if TRACK_ERRORS || RECOVERING {{
{pad}    true
{pad}}} else if {cond_expr} {{
{pad}    {guard_expr}
{pad}}} else {{
{pad}    false
{pad}}};"
                        )
                        .ok();
                    } else {
                        writeln!(
                            out,
                            "{pad}let enter_opt_{id} = TRACK_ERRORS || RECOVERING || ({cond_expr});"
                        )
                        .ok();
                    }
                    writeln!(
                        out,
                        "{pad}if enter_opt_{id} {{
{pad}    let opt_pos_{id} = self.pos;
{pad}    let opt_mark_{id} = self.builder.mark();
{pad}    if RECOVERING {{
{pad}        self.speculative_depth += 1;
{pad}    }}
{pad}    let opt_ok_{id} = {opt_lbl}: {{"
                    )
                    .ok();
                    emit_ops_block(out, body, &opt_lbl, op_follow, ctx, None, depth + 2);
                    writeln!(
                        out,
                        "{pad}    }};
{pad}    if RECOVERING {{
{pad}        self.speculative_depth -= 1;
{pad}    }}
{pad}    if !opt_ok_{id} {{
{pad}        self.rollback_speculative(opt_pos_{id}, opt_mark_{id});
{pad}    }}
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
                    emit_ops_block(out, body, &opt_lbl, op_follow, ctx, None, depth + 1);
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
                let (b_null, b_first) = ctx.first1.ops_info(body);
                let mut body_follow = op_follow.clone();
                if max.is_none_or(|m| m > 1) {
                    union_first_into_follow(&mut body_follow, &b_first);
                }
                if *min == 1 {
                    let mut kf_none = None;
                    if emit_ops_inner(
                        out,
                        body,
                        fail_label,
                        &body_follow,
                        ctx,
                        open_nodes,
                        &mut kf_none,
                        depth,
                    ) {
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
                        &body_follow,
                        ctx,
                        &mut rep_open,
                        &mut kf_none,
                        depth + 1,
                    );
                    let _ = div;
                    writeln!(out, "{pad}}}").ok();
                }

                if max.is_none_or(|m| m > *min) {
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

                    let iter_kf = None;
                    if let Some(ref toks) = guard {
                        let neg_cond = if toks.len() == 1 {
                            let v = &ctx.names.token_variants[toks[0] as usize];
                            format!("self.cur != TokenKind::{v}")
                        } else {
                            let pat = format_tok_pattern(ctx.names, toks);
                            format!("!matches!(self.cur, {pat})")
                        };
                        writeln!(
                            out,
                            "{pad}    if !TRACK_ERRORS && !RECOVERING && ({neg_cond}) {{
{pad}        break;
{pad}    }}"
                        )
                        .ok();
                        if !follow_disjoint_from_first(&b_first, op_follow)
                            && let Some(entries) =
                                build_body_llk_guard(ctx.plan, ctx.first1, body, toks)
                        {
                            for (_, n_opt) in &entries {
                                if let Some(n) = n_opt {
                                    ctx.note_k(n.max_k());
                                }
                            }
                            let guard_expr = format_body_guard_expr(ctx.names, &entries, depth + 1);
                            writeln!(
                                out,
                                "{pad}    if !TRACK_ERRORS && !RECOVERING && !({guard_expr}) {{
{pad}        break;
{pad}    }}"
                            )
                            .ok();
                        }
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
                    emit_ops_block(out, body, &rep_lbl, &body_follow, ctx, iter_kf, depth + 2);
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
                if let [PackratOp::Expect(tid)] = body.as_slice() {
                    let tok = ctx.names.token_variant(*tid).expect("valid TermId");
                    writeln!(
                        out,
                        "{pad}if TRACK_ERRORS {{
{pad}    let saved = self.take_furthest_for_iter(self.pos);
{pad}    if self.cur != TokenKind::{tok} {{
{pad}        self.record_failure(TokenKind::{tok}.as_u16());
{pad}    }}
{pad}    self.restore_or_merge_furthest(saved);
{pad}}}
{pad}if self.cur != TokenKind::{tok} {{
{pad}    break {fail_label} false;
{pad}}}"
                    )
                    .ok();
                    continue;
                }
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
                let mut pred_follow = FixedBitSet::with_capacity(op_follow.len());
                pred_follow.insert_range(..);
                emit_ops_block(out, body, &lbl, &pred_follow, ctx, None, depth + 1);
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
                if let [PackratOp::Expect(tid)] = body.as_slice() {
                    let tok = ctx.names.token_variant(*tid).expect("valid TermId");
                    writeln!(
                        out,
                        "{pad}if self.cur == TokenKind::{tok} {{
{pad}    break {fail_label} false;
{pad}}}"
                    )
                    .ok();
                    continue;
                }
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
                let mut pred_follow = FixedBitSet::with_capacity(op_follow.len());
                pred_follow.insert_range(..);
                emit_ops_block(out, body, &lbl, &pred_follow, ctx, None, depth + 1);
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

fn emit_choice_linear(
    out: &mut String,
    arms: &[Vec<PackratOp>],
    fail_label: &str,
    exit_follow: &FixedBitSet,
    ctx: &mut EmitPackratCtx<'_>,
    depth: usize,
) {
    let pad = "    ".repeat(depth);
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
        emit_ops_block(out, arm, &arm_lbl, exit_follow, ctx, None, depth + 2);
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

#[allow(clippy::too_many_arguments)]
fn emit_choice_dispatch(
    out: &mut String,
    arms: &[Vec<PackratOp>],
    groups: &BTreeMap<Vec<usize>, Vec<u16>>,
    fail_label: &str,
    exit_follow: &FixedBitSet,
    ctx: &mut EmitPackratCtx<'_>,
    depth: usize,
) {
    let pad = "    ".repeat(depth);
    let id = ctx.next_id();
    let all_arms_mask = full_arm_mask(arms.len());
    let la_arms: Vec<LookaheadArm<'_>> = arms.iter().map(|a| LookaheadArm::Ops(a)).collect();
    writeln!(
        out,
        "{pad}let mut cand_mask_{id}: u64 = if TRACK_ERRORS || RECOVERING {{
{pad}    {all_arms_mask}u64
{pad}}} else {{
{pad}    match self.cur {{"
    )
    .ok();
    for (arm_list, toks) in groups {
        if arm_list.len() == 1 {
            let pat = format_tok_pattern(ctx.names, toks);
            let bit = 1u64 << arm_list[0];
            writeln!(out, "{pad}        {pat} => {bit}u64,").ok();
        } else {
            let refined = refine_arm_group(ctx.plan, ctx.first1, &la_arms, arm_list, toks);
            let group_mask = remap_mask(full_arm_mask(arm_list.len()), arm_list);
            for (sub_toks, node_opt) in refined {
                let pat = format_tok_pattern(ctx.names, &sub_toks);
                if let Some(node) = node_opt {
                    ctx.note_k(node.max_k());
                    let global_node = remap_lookahead_node(node, arm_list);
                    let mask_expr = format_lookahead_mask_expr(ctx.names, &global_node, depth + 2);
                    writeln!(out, "{pad}        {pat} => {mask_expr},").ok();
                } else {
                    writeln!(out, "{pad}        {pat} => {group_mask}u64,").ok();
                }
            }
        }
    }
    let choice_lbl = format!("'choice_{id}");
    writeln!(
        out,
        "{pad}        _ => 0u64,
{pad}    }}
{pad}}};
{pad}let choice_pos_{id} = self.pos;
{pad}let choice_mark_{id} = self.builder.mark();
{pad}let choice_ok_{id} = {choice_lbl}: {{
{pad}    while cand_mask_{id} != 0 {{
{pad}        let arm_idx_{id} = cand_mask_{id}.trailing_zeros();
{pad}        cand_mask_{id} &= cand_mask_{id} - 1;
{pad}        let has_more_{id} = cand_mask_{id} != 0;
{pad}        match arm_idx_{id} {{"
    )
    .ok();
    let len = arms.len();
    for (ai, arm) in arms.iter().enumerate() {
        let is_speculative = ai + 1 < len;
        let arm_lbl = format!("'arm_{id}_{ai}");
        writeln!(out, "{pad}            {ai} => {{").ok();
        if is_speculative {
            writeln!(
                out,
                "{pad}                if RECOVERING {{
{pad}                    self.speculative_depth += 1;
{pad}                }}"
            )
            .ok();
        }
        writeln!(
            out,
            "{pad}                let arm_ok_{id}_{ai} = {arm_lbl}: {{"
        )
        .ok();
        emit_ops_block(out, arm, &arm_lbl, exit_follow, ctx, None, depth + 5);
        writeln!(out, "{pad}                }};").ok();
        if is_speculative {
            writeln!(
                out,
                "{pad}                if RECOVERING {{
{pad}                    self.speculative_depth -= 1;
{pad}                }}"
            )
            .ok();
        }
        writeln!(
            out,
            "{pad}                if arm_ok_{id}_{ai} {{
{pad}                    break {choice_lbl} true;
{pad}                }}
{pad}            }}"
        )
        .ok();
    }
    writeln!(
        out,
        "{pad}            _ => break {choice_lbl} false,
{pad}        }}
{pad}        if has_more_{id} {{
{pad}            self.rollback_speculative(choice_pos_{id}, choice_mark_{id});
{pad}        }} else {{
{pad}            self.rollback(choice_pos_{id}, choice_mark_{id});
{pad}            break {choice_lbl} false;
{pad}        }}
{pad}    }}
{pad}    false
{pad}}};
{pad}if !choice_ok_{id} {{
{pad}    break {fail_label} false;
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
        let head_follow = pratt_self_start_follow(ctx.first1, op_idx);
        let div = emit_ops_inner(
            out,
            &p.head_ops,
            lbl,
            &head_follow,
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
        let atom_follow = ctx.first1.pratt_follow1[op_idx].clone();
        let div = emit_ops_inner(
            out,
            &a.ops,
            lbl,
            &atom_follow,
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
    let op_follow = match led.kind {
        PrattLedKind::Postfix => ctx.first1.pratt_follow1[op_idx].clone(),
        PrattLedKind::Binary | PrattLedKind::Ternary => pratt_self_start_follow(ctx.first1, op_idx),
    };
    emit_ops_block(
        out,
        &led.op_ops,
        &op_lbl,
        &op_follow,
        ctx,
        known_first,
        depth + 1,
    );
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
            let second_follow = pratt_self_start_follow(ctx.first1, op_idx);
            let div = emit_ops_inner(
                out,
                &led.second_ops,
                rest_lbl,
                &second_follow,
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
    memo_fast: bool,
    memo_full: bool,
    ctx: &mut EmitPackratCtx<'_>,
) {
    let idx = op_id.index();
    let op_u32 = op_id.as_u32();
    let min_bp_param = if pratt.led.is_empty() && !memo_full {
        "_min_bp: u8"
    } else {
        "min_bp: u8"
    };
    let bp_arg = "min_bp";
    let memo_cond = if memo_fast {
        "self.backtracked"
    } else {
        "TRACK_ERRORS && self.backtracked"
    };

    if memo_full {
        writeln!(
            out,
            "        fn parse_pratt_{idx}(&mut self, {min_bp_param}) -> bool {{
            let start_pos = self.pos;
            let lhs_mark = self.builder.mark();
            let errors_before = if RECOVERING {{ self.errors.len() }} else {{ 0 }};

            if {memo_cond} && self.can_use_memo(errors_before) {{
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
        if memo_full {
            if memo_fast {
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
                    "            let _ = lhs_mark;
            if TRACK_ERRORS {{
                if !self.backtracked {{
                    self.activate_memo();
                }}
                if self.can_use_memo(errors_before) {{
                    if let Some(key) = memo_pratt_key({op_u32}, {bp_arg}, start_pos) {{
                        self.memo.insert(key, MemoResult::Fail);
                    }}
                }}
            }}
            false
        }}"
                )
                .ok();
            }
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

    if can_dispatch_nud && total_nud <= 64 {
        let firsts: Vec<FixedBitSet> = nud_infos.into_iter().map(|(_, f)| f).collect();
        let (groups, _) = group_arms_by_first1(&firsts, ctx.first1.num_terms);
        if !groups.is_empty() {
            let mut nud_arms: Vec<LookaheadArm<'_>> = Vec::with_capacity(total_nud);
            for p in &pratt.prefix {
                nud_arms.push(LookaheadArm::PrattPrefix {
                    op_id,
                    head_ops: &p.head_ops,
                });
            }
            for a in &pratt.atoms {
                nud_arms.push(LookaheadArm::Ops(&a.ops));
            }
            let all_nud_mask = full_arm_mask(total_nud);
            let grp_id = ctx.next_id();
            let grp_lbl = format!("'nud_grp_{grp_id}");
            writeln!(
                out,
                "            let mut nud_mask_{grp_id}: u64 = if TRACK_ERRORS || RECOVERING {{
                {all_nud_mask}u64
            }} else {{
                match self.cur {{"
            )
            .ok();
            for (arm_list, toks) in &groups {
                if arm_list.len() == 1 {
                    let pat = format_tok_pattern(ctx.names, toks);
                    let bit = 1u64 << arm_list[0];
                    writeln!(out, "                    {pat} => {bit}u64,").ok();
                } else {
                    let refined = refine_arm_group(ctx.plan, ctx.first1, &nud_arms, arm_list, toks);
                    let group_mask = remap_mask(full_arm_mask(arm_list.len()), arm_list);
                    for (sub_toks, node_opt) in refined {
                        let pat = format_tok_pattern(ctx.names, &sub_toks);
                        if let Some(node) = node_opt {
                            ctx.note_k(node.max_k());
                            let global_node = remap_lookahead_node(node, arm_list);
                            let mask_expr = format_lookahead_mask_expr(ctx.names, &global_node, 5);
                            writeln!(out, "                    {pat} => {mask_expr},").ok();
                        } else {
                            writeln!(out, "                    {pat} => {group_mask}u64,").ok();
                        }
                    }
                }
            }
            writeln!(
                out,
                "                    _ => 0u64,
                }}
            }};
            let nud_matched = {grp_lbl}: {{
                while nud_mask_{grp_id} != 0 {{
                    let nud_idx_{grp_id} = nud_mask_{grp_id}.trailing_zeros();
                    nud_mask_{grp_id} &= nud_mask_{grp_id} - 1;
                    let has_more_{grp_id} = nud_mask_{grp_id} != 0;
                    match nud_idx_{grp_id} {{"
            )
            .ok();
            for arm_idx in 0..total_nud {
                let is_speculative = arm_idx + 1 < total_nud;
                let id = ctx.next_id();
                let lbl = format!("'nud_{id}");
                writeln!(out, "                        {arm_idx} => {{").ok();
                if is_speculative {
                    writeln!(
                        out,
                        "                            if RECOVERING {{
                                self.speculative_depth += 1;
                            }}"
                    )
                    .ok();
                }
                writeln!(out, "                            let ok_{id} = {lbl}: {{").ok();
                emit_pratt_nud_arm(out, idx, arm_idx, pratt, &lbl, ctx, None, 8);
                writeln!(out, "                            }};").ok();
                if is_speculative {
                    writeln!(
                        out,
                        "                            if RECOVERING {{
                                self.speculative_depth -= 1;
                            }}"
                    )
                    .ok();
                }
                writeln!(
                    out,
                    "                            if ok_{id} {{
                                break {grp_lbl} true;
                            }}
                        }}"
                )
                .ok();
            }
            writeln!(
                out,
                "                        _ => break {grp_lbl} false,
                    }}
                    if has_more_{grp_id} {{
                        self.rollback_speculative(start_pos, lhs_mark);
                    }} else {{
                        self.rollback(start_pos, lhs_mark);
                        break {grp_lbl} false;
                    }}
                }}
                false
            }};"
            )
            .ok();
        } else {
            emit_pratt_nud_linear(out, idx, pratt, ctx);
        }
    } else {
        emit_pratt_nud_linear(out, idx, pratt, ctx);
    }

    if memo_full {
        if memo_fast {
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
                if TRACK_ERRORS {{
                    if !self.backtracked {{
                        self.activate_memo();
                    }}
                    if self.can_use_memo(errors_before) {{
                        if let Some(key) = memo_pratt_key({op_u32}, {bp_arg}, start_pos) {{
                            self.memo.insert(key, MemoResult::Fail);
                        }}
                    }}
                }}
                return false;
            }}"
            )
            .ok();
        }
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
            if memo_full {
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

        let firsts: Vec<FixedBitSet> = led_infos.into_iter().map(|(_, f)| f).collect();
        if can_dispatch_led && pratt.led.len() <= 64 {
            let (groups, _) = group_arms_by_first1(&firsts, ctx.first1.num_terms);
            if !groups.is_empty() {
                let led_arms: Vec<LookaheadArm<'_>> = pratt
                    .led
                    .iter()
                    .map(|led| LookaheadArm::PrattLed {
                        op_id,
                        led,
                        // Preserve exact nonassoc error triggering on invalid RHS in recovering mode.
                        include_rhs: !led.nonassoc,
                    })
                    .collect();
                let all_led_mask = full_arm_mask(pratt.led.len());
                let lid = ctx.next_id();
                writeln!(
                    out,
                    "                let mut led_mask_{lid}: u64 = if TRACK_ERRORS || RECOVERING {{
                    {all_led_mask}u64
                }} else {{
                    match self.cur {{"
                )
                .ok();
                for (arm_list, toks) in &groups {
                    if arm_list.len() == 1 {
                        let pat = format_tok_pattern(ctx.names, toks);
                        let bit = 1u64 << arm_list[0];
                        writeln!(out, "                        {pat} => {bit}u64,").ok();
                    } else {
                        let refined =
                            refine_arm_group(ctx.plan, ctx.first1, &led_arms, arm_list, toks);
                        let group_mask = remap_mask(full_arm_mask(arm_list.len()), arm_list);
                        for (sub_toks, node_opt) in refined {
                            let pat = format_tok_pattern(ctx.names, &sub_toks);
                            if let Some(node) = node_opt {
                                ctx.note_k(node.max_k());
                                let global_node = remap_lookahead_node(node, arm_list);
                                let mask_expr =
                                    format_lookahead_mask_expr(ctx.names, &global_node, 6);
                                writeln!(out, "                        {pat} => {mask_expr},").ok();
                            } else {
                                writeln!(out, "                        {pat} => {group_mask}u64,")
                                    .ok();
                            }
                        }
                    }
                }
                writeln!(
                    out,
                    "                        _ => 0u64,
                    }}
                }};
                while !matched_led && led_mask_{lid} != 0 {{
                    let led_idx_{lid} = led_mask_{lid}.trailing_zeros();
                    led_mask_{lid} &= led_mask_{lid} - 1;
                    match led_idx_{lid} {{"
                )
                .ok();
                for (led_idx, led) in pratt.led.iter().enumerate() {
                    let lbp = led.lbp;
                    writeln!(out, "                        {led_idx} => {{").ok();
                    writeln!(out, "                            if {lbp} >= min_bp {{").ok();
                    emit_pratt_led_arm(
                        out,
                        idx,
                        led_idx,
                        pratt,
                        has_nonassoc,
                        memo_full,
                        ctx,
                        None,
                        8,
                    );
                    writeln!(out, "                            }}").ok();
                    writeln!(out, "                        }}").ok();
                }
                writeln!(
                    out,
                    "                        _ => break,
                    }}
                }}"
                )
                .ok();
            } else {
                emit_pratt_led_linear(out, idx, pratt, has_nonassoc, memo_full, ctx);
            }
        } else {
            emit_pratt_led_linear(out, idx, pratt, has_nonassoc, memo_full, ctx);
        }

        writeln!(
            out,
            "                if !matched_led || self.pos == saved_pos {{
                    break 'led_loop;
                }}
            }}"
        )
        .ok();

        if memo_full {
            if has_nonassoc {
                writeln!(
                    out,
                    "            if {memo_cond} && !saw_nonassoc_recovery && self.can_use_memo(errors_before) {{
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
                    "            if {memo_cond} && self.can_use_memo(errors_before) {{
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
    } else if memo_full {
        writeln!(
            out,
            "            if {memo_cond} && self.can_use_memo(errors_before) {{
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
    use std::fmt::Write as _;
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

    #[test]
    fn distant_backtracking_preserves_fields_and_predicate_errors() {
        let grammar = r#"
            use std.ascii.IDENT
            use std.ws.WHITESPACE
            trivia WHITESPACE
            start doc = &"(" !")" body:choice
            choice = first:entry+ "!" -> One
                   | second:entry+ "?" -> Two
                   | third:entry+ ";" -> Three
            entry = "(" name:IDENT ")"
        "#;
        let compiled = compile_grammar(grammar, EngineKind::Packrat);
        let emitted = emit_rust(&compiled).unwrap();
        // Revisit the same positions under different field labels, including
        // entries far enough back to have been displaced by later matches.
        let mut input = String::new();
        for i in 0..700 {
            write!(input, "(v{i}) ").unwrap();
        }
        input.push(';');
        let expected = format_sexpr(
            &parse(&compiled, &input).unwrap(),
            &compiled.hir,
            &compiled.schema,
        );
        let driver = format!(
            r#"
fn main() {{
    let parsed = parse({input:?}).unwrap();
    assert_eq!(parsed.tree().format_sexpr(), {expected:?});
    let err = parse(")").unwrap_err();
    assert_eq!((err.start, err.end), (0, 1));
    assert_eq!(err.expected, ["\"(\""]);
    let report = parse_recovering({input:?}, RecoveryOptions::default());
    assert!(report.errors().is_empty());
    assert_eq!(report.tree().format_sexpr(), {expected:?});
}}
"#
        );
        let dir = tempfile::tempdir().unwrap();
        run_driver(dir.path(), &emitted, &driver, "pk_distant_backtrack");
    }

    #[test]
    fn llk_static_dispatch_prunes_memo_and_preserves_peg_semantics_and_errors() {
        let dir = tempfile::tempdir().expect("tempdir");

        // 1. LL(2) choice + LL(2) repeat + LL(3) choice emit zero MemoTable and use `self.peek(...)`.
        let llk_grammar = r#"
            use std.ascii.IDENT
            use std.num.UINT
            use std.ws.WHITESPACE
            skip WHITESPACE

            start program = (labels:IDENT ":")* body:stmt ;
            stmt = IDENT "=" val:UINT ";"           -> Assign
                 | IDENT "(" arg:IDENT ")" ";"      -> Call
                 | "kw" IDENT "a" ";"               -> KwA
                 | "kw" IDENT "b" ";"               -> KwB ;
        "#;
        let llk_pk = compile_grammar(llk_grammar, EngineKind::Packrat);
        let llk_emitted = emit_rust(&llk_pk).expect("emit llk");
        assert!(
            llk_emitted.contains("if TRACK_ERRORS && !self.backtracked"),
            "LL(2..=3) disjoint grammar must skip memoization completely in Pass 1"
        );
        assert!(
            llk_emitted.contains("tokenize_with_sentinels::<3>"),
            "LL(3) grammar should allocate 3 EOF sentinels"
        );
        assert!(llk_emitted.contains("self.peek(1)"));
        assert!(llk_emitted.contains("self.peek(2)"));
        rustc_check_lib_and_empty_bin(dir.path(), &llk_emitted, "pk_llk_nomemo");

        let s1 = format_sexpr(
            &parse(&llk_pk, "l1: l2: x = 42;").unwrap(),
            &llk_pk.hir,
            &llk_pk.schema,
        );
        let s2 = format_sexpr(
            &parse(&llk_pk, "f(y);").unwrap(),
            &llk_pk.hir,
            &llk_pk.schema,
        );
        let s3 = format_sexpr(
            &parse(&llk_pk, "kw foo b;").unwrap(),
            &llk_pk.hir,
            &llk_pk.schema,
        );
        let err_ref = parse(&llk_pk, "x ;").unwrap_err();
        let err_k3_ref = parse(&llk_pk, "kw foo ;").unwrap_err();
        assert_eq!(err_ref.code, "E_PARSE_UNEXPECTED");
        assert_eq!(err_k3_ref.code, "E_PARSE_UNEXPECTED");
        assert!(!err_ref.expected.is_empty());
        assert!(!err_k3_ref.expected.is_empty());

        let rep_f_ref = crate::interpret::parse_recovering(
            &llk_pk,
            "f(y);",
            crate::interpret::RecoveryOptions::default(),
        );
        let rep_f_sexpr = format_sexpr(&rep_f_ref.tree, &llk_pk.hir, &llk_pk.schema);
        let rep_f_codes: Vec<&str> = rep_f_ref.errors.iter().map(|e| e.code).collect();

        let llk_driver = format!(
            r#"
fn main() {{
    assert_eq!(parse("l1: l2: x = 42;").unwrap().tree().format_sexpr(), {s1:?});
    assert_eq!(parse("f(y);").unwrap().tree().format_sexpr(), {s2:?});
    assert_eq!(parse("kw foo b;").unwrap().tree().format_sexpr(), {s3:?});

    // Strict error parity on LL(2) and LL(3) mismatches
    let e = parse("x ;").unwrap_err();
    assert_eq!(e.code, {ec:?});
    assert_eq!((e.start, e.end), ({es}, {ee}));
    assert_eq!(e.expected.iter().map(String::as_str).collect::<Vec<_>>(), {eexp:?});

    let e3 = parse("kw foo ;").unwrap_err();
    assert_eq!(e3.code, {ec3:?});
    assert_eq!((e3.start, e3.end), ({es3}, {ee3}));
    assert_eq!(e3.expected.iter().map(String::as_str).collect::<Vec<_>>(), {eexp3:?});

    // Recovering mode matches interpreter CST and error sequence identically
    let rep_f = parse_recovering("f(y);", RecoveryOptions::default());
    assert_eq!(rep_f.tree().format_sexpr(), {rep_f_sexpr:?});
    assert_eq!(
        rep_f.errors().iter().map(|e| e.code).collect::<Vec<_>>(),
        {rep_f_codes:?}
    );
}}
"#,
            ec = err_ref.code,
            es = err_ref.start,
            ee = err_ref.end,
            eexp = err_ref.expected,
            ec3 = err_k3_ref.code,
            es3 = err_k3_ref.start,
            ee3 = err_k3_ref.end,
            eexp3 = err_k3_ref.expected,
        );
        run_driver(dir.path(), &llk_emitted, &llk_driver, "pk_llk_nomemo");

        // 2. PEG ordered-choice soundness: `a = "p" | "p" "q"` followed by `"x"` MUST commit
        //    to `"p"` and reject `"p q x"` (never skip arm 0 using FOLLOW_2).
        let peg_order_grammar = r#"
            use std.ws.WHITESPACE
            skip WHITESPACE
            start s = a "x" ;
            a = "p" -> Short | "p" "q" -> Long ;
        "#;
        let po_pk = compile_grammar(peg_order_grammar, EngineKind::Packrat);
        let po_emitted = emit_rust(&po_pk).expect("emit peg order");
        rustc_check_lib_and_empty_bin(dir.path(), &po_emitted, "pk_peg_order");
        assert!(parse(&po_pk, "p x").is_ok());
        assert!(parse(&po_pk, "p q x").is_err());
        run_driver(
            dir.path(),
            &po_emitted,
            r#"
fn main() {
    assert!(parse("p x").is_ok());
    assert!(parse("p q x").is_err(), "PEG ordered choice must commit to short prefix arm");
}
"#,
            "pk_peg_order",
        );

        // 3. Per-token crossover LL(2) grammar (`("a" "x" | "b" "y")` vs `("a" "y" | "b" "x")`)
        //    and predicate error parity (`"p" ~ "a" "x"` vs `"p" "b" "y"`).
        let cross_grammar = r#"
            use std.ws.WHITESPACE
            skip WHITESPACE
            start s = ("a" "x" | "b" "y") "!" -> One
                    | ("a" "y" | "b" "x") "!" -> Two ;
        "#;
        let cross_pk = compile_grammar(cross_grammar, EngineKind::Packrat);
        let cross_emitted = emit_rust(&cross_pk).expect("emit cross");
        assert!(
            !cross_emitted.contains("struct MemoTable"),
            "per-token split LL(2) crossover grammar should emit zero MemoTable"
        );
        rustc_check_lib_and_empty_bin(dir.path(), &cross_emitted, "pk_cross");
        let c1 = format_sexpr(
            &parse(&cross_pk, "a x !").unwrap(),
            &cross_pk.hir,
            &cross_pk.schema,
        );
        let c2 = format_sexpr(
            &parse(&cross_pk, "b x !").unwrap(),
            &cross_pk.hir,
            &cross_pk.schema,
        );
        run_driver(
            dir.path(),
            &cross_emitted,
            &format!(
                r#"
fn main() {{
    assert_eq!(parse("a x !").unwrap().tree().format_sexpr(), {c1:?});
    assert_eq!(parse("b x !").unwrap().tree().format_sexpr(), {c2:?});
}}
"#
            ),
            "pk_cross",
        );

        // 4. Predicate error parity: `"p" ~ "a" "x"` fails adjacency on `"p a x"` with space,
        //    and Pass 2 must still match interpreter error metadata identically.
        let pred_grammar = r#"
            use std.ws.WHITESPACE
            skip WHITESPACE
            start s = "p" ~ "a" "x" -> Adj | "p" "b" "y" -> Other ;
        "#;
        let pred_pk = compile_grammar(pred_grammar, EngineKind::Packrat);
        let pred_emitted = emit_rust(&pred_pk).expect("emit pred");
        rustc_check_lib_and_empty_bin(dir.path(), &pred_emitted, "pk_pred_err");
        let pred_err = parse(&pred_pk, "p a x").unwrap_err();
        run_driver(
            dir.path(),
            &pred_emitted,
            &format!(
                r#"
fn main() {{
    assert!(parse("pa x").is_ok());
    assert!(parse("p b y").is_ok());
    let e = parse("p a x").unwrap_err();
    assert_eq!(e.code, {pc:?});
    assert_eq!((e.start, e.end), ({ps}, {pe}));
    assert_eq!(e.expected.iter().map(String::as_str).collect::<Vec<_>>(), {pexp:?});
}}
"#,
                pc = pred_err.code,
                ps = pred_err.start,
                pe = pred_err.end,
                pexp = pred_err.expected,
            ),
            "pk_pred_err",
        );

        // 5. Pratt LL(4) cast-vs-paren dispatch emits `self.peek(3)` and keeps nonassoc recovery parity.
        let pratt_ll4 = r#"
            use std.ascii.IDENT
            use std.num.UINT
            use std.ws.WHITESPACE
            skip WHITESPACE

            start top = expr ;
            expr = val:UINT -> Int
                 | name:IDENT -> Var
                 | "(" inner:expr ")" -> Paren
                 > postfix
                   callee:expr "<" targs:IDENT ("," targs:IDENT)* ">" "(" args:expr? ")" -> GenCall
                 > prefix
                   "(" ty:IDENT ")" operand:expr -> Cast
                 > nonassoc
                   lhs:expr "<" rhs:expr -> Lt ;
        "#;
        let pratt_pk = compile_grammar(pratt_ll4, EngineKind::Packrat);
        let pratt_emitted = emit_rust(&pratt_pk).expect("emit pratt ll4");
        assert!(
            pratt_emitted.contains("self.peek(3)"),
            "prefix cast vs paren should refine up to k=4 (peek(3))"
        );
        rustc_check_lib_and_empty_bin(dir.path(), &pratt_emitted, "pk_pratt_ll4");
        let rec_na = crate::interpret::parse_recovering(
            &pratt_pk,
            "a < b < )",
            crate::interpret::RecoveryOptions::default(),
        );
        assert_eq!(rec_na.errors[0].code, "E_PARSE_NONASSOC");
        let na_codes: Vec<&str> = rec_na.errors.iter().map(|e| e.code).collect();
        let na_start = rec_na.errors[0].start;
        let na_end = rec_na.errors[0].end;
        let na_rules = &rec_na.errors[0].rules;
        run_driver(
            dir.path(),
            &pratt_emitted,
            &format!(
                r#"
fn main() {{
    assert!(parse("(T) x < y").unwrap().tree().format_sexpr().contains("ExprCast"));
    assert!(parse("(x) < y").unwrap().tree().format_sexpr().contains("ExprParen"));
    assert!(parse("f < 1").unwrap().tree().format_sexpr().contains("ExprLt"));
    assert!(parse("f<A, B>(1)").unwrap().tree().format_sexpr().contains("ExprGenCall"));
    let rep = parse_recovering("a < b < )", RecoveryOptions::default());
    assert_eq!(
        rep.errors().iter().map(|e| e.code).collect::<Vec<_>>(),
        {na_codes:?}
    );
    assert_eq!((rep.errors()[0].start, rep.errors()[0].end), ({na_start}, {na_end}));
    assert_eq!(
        rep.errors()[0].rules.iter().map(String::as_str).collect::<Vec<_>>(),
        {na_rules:?}
    );
}}
"#
            ),
            "pk_pratt_ll4",
        );
    }

    #[test]
    fn llk_regression_nullable_pratt_pass2_complexity_and_recovery_speculative_parity() {
        let dir = tempfile::tempdir().expect("tempdir");

        // 1. Nullable Pratt atom with postfix LED must include LED FIRST_1 in LL(k) dispatch.
        let nullable_pratt = r#"
            start s = "p" expr "!" -> One
                    | "p" "q"      -> Two ;
            expr = "x"? -> X
                 > postfix lhs:expr "+" -> Plus ;
        "#;
        let np_pk = compile_grammar(nullable_pratt, EngineKind::Packrat);
        let np_emitted = emit_rust(&np_pk).expect("emit nullable pratt");
        rustc_check_lib_and_empty_bin(dir.path(), &np_emitted, "pk_null_pratt");
        let np_p_plus = format_sexpr(&parse(&np_pk, "p+!").unwrap(), &np_pk.hir, &np_pk.schema);
        let np_px_plus = format_sexpr(&parse(&np_pk, "px+!").unwrap(), &np_pk.hir, &np_pk.schema);
        let np_p_bang = format_sexpr(&parse(&np_pk, "p!").unwrap(), &np_pk.hir, &np_pk.schema);
        let np_pq = format_sexpr(&parse(&np_pk, "pq").unwrap(), &np_pk.hir, &np_pk.schema);
        assert_eq!(np_p_plus, "(SOne \"p\" (ExprPlus lhs=(ExprX) \"+\") \"!\")");
        run_driver(
            dir.path(),
            &np_emitted,
            &format!(
                r#"
fn main() {{
    assert_eq!(parse("p+!").unwrap().tree().format_sexpr(), {np_p_plus:?});
    assert_eq!(parse("px+!").unwrap().tree().format_sexpr(), {np_px_plus:?});
    assert_eq!(parse("p!").unwrap().tree().format_sexpr(), {np_p_bang:?});
    assert_eq!(parse("pq").unwrap().tree().format_sexpr(), {np_pq:?});
}}
"#
            ),
            "pk_null_pratt",
        );

        // 2a. Overlapping recursive nullable Pratt must keep MemoTable, preserve PEG order on
        //     `a+a+x`, and fail in O(N) on `"a+".repeat(30)`.
        let np_rec = r#"
            start s = "a" expr s -> One
                    | "a" "+" s  -> Two
                    | "x"        -> End ;
            expr = "y"? -> Y
                 > postfix lhs:expr "+" -> Plus ;
        "#;
        let npr_pk = compile_grammar(np_rec, EngineKind::Packrat);
        let npr_emitted = emit_rust(&npr_pk).expect("emit nullable pratt rec");
        assert!(
            npr_emitted.contains("struct MemoTable"),
            "overlapping nullable Pratt recursive choice must retain MemoTable"
        );
        rustc_check_lib_and_empty_bin(dir.path(), &npr_emitted, "pk_null_pratt_rec");
        let npr_ok = format_sexpr(
            &parse(&npr_pk, "a+a+x").unwrap(),
            &npr_pk.hir,
            &npr_pk.schema,
        );
        let npr_bad = "a+".repeat(30);
        let npr_err = parse(&npr_pk, &npr_bad).unwrap_err();
        run_driver(
            dir.path(),
            &npr_emitted,
            &format!(
                r#"
fn main() {{
    assert_eq!(parse("a+a+x").unwrap().tree().format_sexpr(), {npr_ok:?});
    let t0 = std::time::Instant::now();
    let e = parse({npr_bad:?}).unwrap_err();
    assert!(t0.elapsed().as_secs_f64() < 0.5, "nullable Pratt invalid input took too long");
    assert_eq!(e.code, {ec:?});
    assert_eq!((e.start, e.end), ({es}, {ee}));
}}
"#,
                ec = npr_err.code,
                es = npr_err.start,
                ee = npr_err.end,
            ),
            "pk_null_pratt_rec",
        );

        // 2b. LL(2)-disjoint recursive grammar omits Pass 1 memo checks while retaining
        //     TRACK_ERRORS-gated memoization so Pass 2 runs in O(N) with exact PEG order!
        let ll2_rec = r#"
            start s = "a" "b" s -> One
                    | "a" "c" s -> Two
                    | "x"       -> End ;
        "#;
        let l2r_pk = compile_grammar(ll2_rec, EngineKind::Packrat);
        let l2r_emitted = emit_rust(&l2r_pk).expect("emit ll2 rec");
        assert!(
            l2r_emitted.contains("if TRACK_ERRORS && self.backtracked"),
            "LL(2)-disjoint recursive grammar should gate memoization strictly on TRACK_ERRORS"
        );
        assert!(
            l2r_emitted.contains("if TRACK_ERRORS && !self.backtracked"),
            "LL(2)-disjoint recursive grammar should never activate memoization in Pass 1"
        );
        rustc_check_lib_and_empty_bin(dir.path(), &l2r_emitted, "pk_ll2_rec");
        let l2r_bad = "ab".repeat(30);
        let l2r_err = parse(&l2r_pk, &l2r_bad).unwrap_err();
        run_driver(
            dir.path(),
            &l2r_emitted,
            &format!(
                r#"
fn main() {{
    assert!(parse("abacx").is_ok());
    let t0 = std::time::Instant::now();
    let e = parse({l2r_bad:?}).unwrap_err();
    assert!(t0.elapsed().as_secs_f64() < 0.5, "Pass 2 on LL(2) recursive grammar took too long");
    assert_eq!(e.code, {ec:?});
    assert_eq!((e.start, e.end), ({es}, {ee}));
    assert_eq!(e.expected.iter().map(String::as_str).collect::<Vec<_>>(), {eexp:?});
}}
"#,
                ec = l2r_err.code,
                es = l2r_err.start,
                ee = l2r_err.end,
                eexp = l2r_err.expected,
            ),
            "pk_ll2_rec",
        );

        // 3. LL(k) body guards must NOT suppress error recovery on Repeat/Optional or choices.
        let rep_rec = r#"start s = ("a" "b")* ;"#;
        let rr_pk = compile_grammar(rep_rec, EngineKind::Packrat);
        let rr_emitted = emit_rust(&rr_pk).expect("emit rep rec");
        rustc_check_lib_and_empty_bin(dir.path(), &rr_emitted, "pk_rep_rec");
        let rr_ref = crate::interpret::parse_recovering(
            &rr_pk,
            "aaab",
            crate::interpret::RecoveryOptions::default(),
        );
        let rr_sexpr = format_sexpr(&rr_ref.tree, &rr_pk.hir, &rr_pk.schema);
        assert_eq!(rr_sexpr, "(S (Error \"a\" \"a\") \"a\" \"b\")");
        run_driver(
            dir.path(),
            &rr_emitted,
            &format!(
                r#"
fn main() {{
    let rep = parse_recovering("aaab", RecoveryOptions::default());
    assert_eq!(rep.tree().format_sexpr(), {rr_sexpr:?});
    assert_eq!(rep.errors().len(), {rc});
    assert_eq!(rep.errors()[0].code, {rcode:?});
    assert_eq!((rep.errors()[0].start, rep.errors()[0].end), ({rs}, {re}));
    assert_eq!(
        rep.errors()[0].expected.iter().map(String::as_str).collect::<Vec<_>>(),
        {rexp:?}
    );
}}
"#,
                rc = rr_ref.errors.len(),
                rcode = rr_ref.errors[0].code,
                rs = rr_ref.errors[0].start,
                re = rr_ref.errors[0].end,
                rexp = rr_ref.errors[0].expected,
            ),
            "pk_rep_rec",
        );

        // 3b. Overlapping LL(2)-guarded Repeat (`("a" "b")* "a" "c"`) must also preserve exact
        //     recovery parity on invalid `"aaabac"` AND fast LL(2) skip on valid `"abac"`.
        let ov_rep = r#"start s = ("a" "b")* "a" "c" ;"#;
        let ovr_pk = compile_grammar(ov_rep, EngineKind::Packrat);
        let ovr_emitted = emit_rust(&ovr_pk).expect("emit ov rep");
        assert!(
            ovr_emitted.contains("self.peek(1)"),
            "overlapping repeat must emit LL(2) guard"
        );
        rustc_check_lib_and_empty_bin(dir.path(), &ovr_emitted, "pk_ov_rep");
        let ovr_ok = format_sexpr(
            &parse(&ovr_pk, "abac").unwrap(),
            &ovr_pk.hir,
            &ovr_pk.schema,
        );
        let ovr_ref = crate::interpret::parse_recovering(
            &ovr_pk,
            "aaabac",
            crate::interpret::RecoveryOptions::default(),
        );
        let ovr_sexpr = format_sexpr(&ovr_ref.tree, &ovr_pk.hir, &ovr_pk.schema);
        let ovr_codes: Vec<&str> = ovr_ref.errors.iter().map(|e| e.code).collect();
        run_driver(
            dir.path(),
            &ovr_emitted,
            &format!(
                r#"
fn main() {{
    assert_eq!(parse("abac").unwrap().tree().format_sexpr(), {ovr_ok:?});
    let rep = parse_recovering("aaabac", RecoveryOptions::default());
    assert_eq!(rep.tree().format_sexpr(), {ovr_sexpr:?});
    assert_eq!(
        rep.errors().iter().map(|e| e.code).collect::<Vec<_>>(),
        {ovr_codes:?}
    );
}}
"#
            ),
            "pk_ov_rep",
        );

        let opt_rec = r#"start s = ("a" "b")? "c" ;"#;
        let or_pk = compile_grammar(opt_rec, EngineKind::Packrat);
        let or_emitted = emit_rust(&or_pk).expect("emit opt rec");
        rustc_check_lib_and_empty_bin(dir.path(), &or_emitted, "pk_opt_rec");
        let or_strict = parse(&or_pk, "ac").unwrap_err();
        let or_rep = crate::interpret::parse_recovering(
            &or_pk,
            "ac",
            crate::interpret::RecoveryOptions::default(),
        );
        let or_rep_sexpr = format_sexpr(&or_rep.tree, &or_pk.hir, &or_pk.schema);
        run_driver(
            dir.path(),
            &or_emitted,
            &format!(
                r#"
fn main() {{
    let se = parse("ac").unwrap_err();
    assert_eq!((se.start, se.end), ({ss}, {se_end}));
    assert_eq!(se.expected.iter().map(String::as_str).collect::<Vec<_>>(), {sexp:?});

    let rep = parse_recovering("ac", RecoveryOptions::default());
    assert_eq!(rep.tree().format_sexpr(), {or_rep_sexpr:?});
    assert_eq!(rep.errors().len(), {rc});
    assert_eq!((rep.errors()[0].start, rep.errors()[0].end), ({rs}, {re}));
    assert_eq!(
        rep.errors()[0].expected.iter().map(String::as_str).collect::<Vec<_>>(),
        {rexp:?}
    );
}}
"#,
                ss = or_strict.start,
                se_end = or_strict.end,
                sexp = or_strict.expected,
                rc = or_rep.errors.len(),
                rs = or_rep.errors[0].start,
                re = or_rep.errors[0].end,
                rexp = or_rep.errors[0].expected,
            ),
            "pk_opt_rec",
        );

        let choice_rec = r#"
            use std.ws.WHITESPACE
            skip WHITESPACE
            start s = "p" "a" "x" "!" -> One
                    | "p" ("a" "b")* "c" -> Two ;
        "#;
        let cr_pk = compile_grammar(choice_rec, EngineKind::Packrat);
        let cr_emitted = emit_rust(&cr_pk).expect("emit choice rec");
        rustc_check_lib_and_empty_bin(dir.path(), &cr_emitted, "pk_choice_rec");
        let cr_ref = crate::interpret::parse_recovering(
            &cr_pk,
            "p a x a b c",
            crate::interpret::RecoveryOptions::default(),
        );
        let cr_sexpr = format_sexpr(&cr_ref.tree, &cr_pk.hir, &cr_pk.schema);
        let cr_codes: Vec<&str> = cr_ref.errors.iter().map(|e| e.code).collect();
        run_driver(
            dir.path(),
            &cr_emitted,
            &format!(
                r#"
fn main() {{
    let rep = parse_recovering("p a x a b c", RecoveryOptions::default());
    assert_eq!(rep.tree().format_sexpr(), {cr_sexpr:?});
    assert_eq!(
        rep.errors().iter().map(|e| e.code).collect::<Vec<_>>(),
        {cr_codes:?}
    );
}}
"#
            ),
            "pk_choice_rec",
        );

        // 4. Candidate filtering (both LL(k) and FIRST_1 single-arm) must preserve original PEG
        //    speculative_depth so valid nonassoc outer continuations report 0 recovery errors.
        let spec_ll2 = r#"
            start s = "p" "q" expr "<" "x" -> One
                    | "p" "r"              -> Two ;
            expr = "x" -> X
                 > nonassoc lhs:expr "<" rhs:expr -> Lt ;
        "#;
        let sll2_pk = compile_grammar(spec_ll2, EngineKind::Packrat);
        let sll2_emitted = emit_rust(&sll2_pk).expect("emit spec ll2");
        rustc_check_lib_and_empty_bin(dir.path(), &sll2_emitted, "pk_spec_ll2");
        let sll2_ref = crate::interpret::parse_recovering(
            &sll2_pk,
            "pqx<x<x",
            crate::interpret::RecoveryOptions::default(),
        );
        assert!(sll2_ref.errors.is_empty());
        let sll2_sexpr = format_sexpr(&sll2_ref.tree, &sll2_pk.hir, &sll2_pk.schema);
        run_driver(
            dir.path(),
            &sll2_emitted,
            &format!(
                r#"
fn main() {{
    let rep = parse_recovering("pqx<x<x", RecoveryOptions::default());
    assert!(rep.errors().is_empty(), "valid input must have 0 recovery errors: {{:?}}", rep.errors());
    assert_eq!(rep.tree().format_sexpr(), {sll2_sexpr:?});
}}
"#
            ),
            "pk_spec_ll2",
        );

        let spec_ll1 = r#"
            start s = "p" expr "<" "x" -> One
                    | "q"              -> Two ;
            expr = "x" -> X
                 > nonassoc lhs:expr "<" rhs:expr -> Lt ;
        "#;
        let sll1_pk = compile_grammar(spec_ll1, EngineKind::Packrat);
        let sll1_emitted = emit_rust(&sll1_pk).expect("emit spec ll1");
        rustc_check_lib_and_empty_bin(dir.path(), &sll1_emitted, "pk_spec_ll1");
        let sll1_ref = crate::interpret::parse_recovering(
            &sll1_pk,
            "px<x<x",
            crate::interpret::RecoveryOptions::default(),
        );
        assert!(sll1_ref.errors.is_empty());
        let sll1_sexpr = format_sexpr(&sll1_ref.tree, &sll1_pk.hir, &sll1_pk.schema);
        run_driver(
            dir.path(),
            &sll1_emitted,
            &format!(
                r#"
fn main() {{
    let rep = parse_recovering("px<x<x", RecoveryOptions::default());
    assert!(rep.errors().is_empty(), "valid FIRST_1 single-arm input must have 0 recovery errors: {{:?}}", rep.errors());
    assert_eq!(rep.tree().format_sexpr(), {sll1_sexpr:?});
}}
"#
            ),
            "pk_spec_ll1",
        );

        // 5. Overlapping Optional (`("a" "b")? "a" "c"`) must emit LL(2) guard in Pass 1 and
        //    preserve exact strict/recovery error parity.
        let ov_opt = r#"start s = ("a" "b")? "a" "c" ;"#;
        let ovo_pk = compile_grammar(ov_opt, EngineKind::Packrat);
        let ovo_emitted = emit_rust(&ovo_pk).expect("emit ov opt");
        assert!(ovo_emitted.contains("self.peek(1)"));
        rustc_check_lib_and_empty_bin(dir.path(), &ovo_emitted, "pk_ov_opt");
        let ovo_ok1 = format_sexpr(
            &parse(&ovo_pk, "abac").unwrap(),
            &ovo_pk.hir,
            &ovo_pk.schema,
        );
        let ovo_ok2 = format_sexpr(&parse(&ovo_pk, "ac").unwrap(), &ovo_pk.hir, &ovo_pk.schema);
        let ovo_err = parse(&ovo_pk, "aa").unwrap_err();
        assert_eq!(ovo_err.code, "E_PARSE_UNEXPECTED");
        let ovo_rep = crate::interpret::parse_recovering(
            &ovo_pk,
            "aa",
            crate::interpret::RecoveryOptions::default(),
        );
        let ovo_rep_sexpr = format_sexpr(&ovo_rep.tree, &ovo_pk.hir, &ovo_pk.schema);
        run_driver(
            dir.path(),
            &ovo_emitted,
            &format!(
                r#"
fn main() {{
    assert_eq!(parse("abac").unwrap().tree().format_sexpr(), {ovo_ok1:?});
    assert_eq!(parse("ac").unwrap().tree().format_sexpr(), {ovo_ok2:?});
    let e = parse("aa").unwrap_err();
    assert_eq!(e.code, "E_PARSE_UNEXPECTED");
    assert_eq!((e.start, e.end), ({es}, {ee}));
    assert_eq!(e.expected.iter().map(String::as_str).collect::<Vec<_>>(), {eexp:?});
    let rep = parse_recovering("aa", RecoveryOptions::default());
    assert_eq!(rep.tree().format_sexpr(), {ovo_rep_sexpr:?});
    assert_eq!((rep.errors()[0].start, rep.errors()[0].end), ({rs}, {re}));
    assert_eq!(
        rep.errors()[0].expected.iter().map(String::as_str).collect::<Vec<_>>(),
        {rexp:?}
    );
}}
"#,
                es = ovo_err.start,
                ee = ovo_err.end,
                eexp = ovo_err.expected,
                rs = ovo_rep.errors[0].start,
                re = ovo_rep.errors[0].end,
                rexp = ovo_rep.errors[0].expected,
            ),
            "pk_ov_opt",
        );

        // 6. Successful shorter refined candidate MUST NOT discard earlier diagnostic failures
        //    (OrderedChoice repeat recovery, strict OrderedChoice, Pratt NUD, Pratt LED, And).
        let short_rec = r#"
            start s = (pick "!")* ;
            pick = "a" "b" "c" -> Long
                 | "a"         -> Short ;
        "#;
        let sr_pk = compile_grammar(short_rec, EngineKind::Packrat);
        let sr_emitted = emit_rust(&sr_pk).expect("emit short rec");
        rustc_check_lib_and_empty_bin(dir.path(), &sr_emitted, "pk_short_rec");
        let sr_rep = crate::interpret::parse_recovering(
            &sr_pk,
            "ab!a!",
            crate::interpret::RecoveryOptions::default(),
        );
        let sr_sexpr = format_sexpr(&sr_rep.tree, &sr_pk.hir, &sr_pk.schema);
        assert_eq!(
            sr_sexpr,
            "(S (Error \"a\" \"b\" \"!\") (PickShort \"a\") \"!\")"
        );
        run_driver(
            dir.path(),
            &sr_emitted,
            &format!(
                r#"
fn main() {{
    let rep = parse_recovering("ab!a!", RecoveryOptions::default());
    assert_eq!(rep.tree().format_sexpr(), {sr_sexpr:?});
    assert_eq!(rep.errors().len(), {rc});
    assert_eq!((rep.errors()[0].start, rep.errors()[0].end), ({rs}, {re}));
    assert_eq!(
        rep.errors()[0].expected.iter().map(String::as_str).collect::<Vec<_>>(),
        {rexp:?}
    );
}}
"#,
                rc = sr_rep.errors.len(),
                rs = sr_rep.errors[0].start,
                re = sr_rep.errors[0].end,
                rexp = sr_rep.errors[0].expected,
            ),
            "pk_short_rec",
        );

        let short_strict_cases = [
            (
                "pk_short_choice",
                r#"
                    start s = pick "!" ;
                    pick = "a" "b" "c" -> Long | "a" -> Short ;
                "#,
                "ab!",
            ),
            (
                "pk_short_nud",
                r#"
                    start s = expr "!" ;
                    expr = "a" "b" "c" -> Long | "a" -> Short
                         > postfix lhs:expr "+" -> Plus ;
                "#,
                "ab!",
            ),
            (
                "pk_short_led",
                r#"
                    start s = expr "!" ;
                    expr = "x" -> X
                         > postfix lhs:expr "a" "b" "c" -> Long
                                 | lhs:expr "a"         -> Short ;
                "#,
                "xab!",
            ),
            (
                "pk_short_and",
                r#"
                    start s = "a" &("b" "c" "d") "x" -> One
                            | "a" "b"                -> Two ;
                "#,
                "abcx",
            ),
        ];
        for (tag, src, bad_in) in short_strict_cases {
            let pk = compile_grammar(src, EngineKind::Packrat);
            let emitted = emit_rust(&pk).expect("emit short strict");
            rustc_check_lib_and_empty_bin(dir.path(), &emitted, tag);
            let err_ref = parse(&pk, bad_in).unwrap_err();
            run_driver(
                dir.path(),
                &emitted,
                &format!(
                    r#"
fn main() {{
    let e = parse({bad_in:?}).unwrap_err();
    assert_eq!(e.code, {ec:?});
    assert_eq!((e.start, e.end), ({es}, {ee}));
    assert_eq!(e.expected.iter().map(String::as_str).collect::<Vec<_>>(), {eexp:?});
    assert_eq!(e.rules.iter().map(String::as_str).collect::<Vec<_>>(), {er:?});
}}
"#,
                    ec = err_ref.code,
                    es = err_ref.start,
                    ee = err_ref.end,
                    eexp = err_ref.expected,
                    er = err_ref.rules,
                ),
                tag,
            );
        }

        // 7. Skipping speculative calls must not alter memoization in recovering mode
        //    (`"p" probe "x" | "p" probe "a" "c"` on `"pac"` must return 0 errors + exact CST).
        let spec_memo = r#"
            start s = "p" probe "x"     -> One
                    | "p" probe "a" "c" -> Two ;
            probe = ("a" "b")* ;
        "#;
        let sm_pk = compile_grammar(spec_memo, EngineKind::Packrat);
        let sm_emitted = emit_rust(&sm_pk).expect("emit spec memo");
        rustc_check_lib_and_empty_bin(dir.path(), &sm_emitted, "pk_spec_memo");
        let sm_ref = crate::interpret::parse_recovering(
            &sm_pk,
            "pac",
            crate::interpret::RecoveryOptions::default(),
        );
        assert!(sm_ref.errors.is_empty());
        let sm_sexpr = format_sexpr(&sm_ref.tree, &sm_pk.hir, &sm_pk.schema);
        assert_eq!(sm_sexpr, "(STwo \"p\" (Probe) \"a\" \"c\")");
        run_driver(
            dir.path(),
            &sm_emitted,
            &format!(
                r#"
fn main() {{
    let rep = parse_recovering("pac", RecoveryOptions::default());
    assert!(rep.errors().is_empty(), "valid input must report 0 errors: {{:?}}", rep.errors());
    assert_eq!(rep.tree().format_sexpr(), {sm_sexpr:?});
}}
"#
            ),
            "pk_spec_memo",
        );

        // 8. Diagnostic expected-token and rule-stack ordering must match original PEG order.
        let diag_order = r#"
            start s = "a" one | "a" two ;
            one = "b" ;
            two = "d"? !"c" "c" ;
        "#;
        let do_pk = compile_grammar(diag_order, EngineKind::Packrat);
        let do_emitted = emit_rust(&do_pk).expect("emit diag order");
        rustc_check_lib_and_empty_bin(dir.path(), &do_emitted, "pk_diag_order");
        let do_err = parse(&do_pk, "ac").unwrap_err();
        run_driver(
            dir.path(),
            &do_emitted,
            &format!(
                r#"
fn main() {{
    let e = parse("ac").unwrap_err();
    assert_eq!((e.start, e.end), ({es}, {ee}));
    assert_eq!(e.expected.iter().map(String::as_str).collect::<Vec<_>>(), {eexp:?});
    assert_eq!(e.rules.iter().map(String::as_str).collect::<Vec<_>>(), {er:?});
}}
"#,
                es = do_err.start,
                ee = do_err.end,
                eexp = do_err.expected,
                er = do_err.rules,
            ),
            "pk_diag_order",
        );

        // 9. Nullable Pratt atom + nullable ternary first op must be rejected at compile time
        //    with `E_PACKRAT_LEFT_RECURSION` (no runtime stack overflow), while well-founded
        //    left-associative nullable binary operators still compile and run cleanly.
        let null_tern = r#"
            start s = expr "!" -> One | ":" "!" -> Two ;
            expr = "x"? -> X
                 > right lhs:expr "?"? mid:expr ":" rhs:expr -> T ;
        "#;
        let (_, nt_diags) = crate::compile_source(
            "test",
            "test.ehwaz",
            null_tern,
            EngineKind::Packrat,
            &MemorySourceProvider::new(),
        )
        .expect_err("nullable ternary zero-progress cycle must fail Packrat compile");
        assert!(
            nt_diags
                .iter()
                .any(|d| d.code == "E_PACKRAT_LEFT_RECURSION"),
            "expected E_PACKRAT_LEFT_RECURSION, got: {nt_diags:?}"
        );

        let left_juxt = r#"
            start s = expr "!" ;
            expr = "x"? -> X
                 > left lhs:expr &"x" rhs:expr -> Juxt ;
        "#;
        let lj_pk = compile_grammar(left_juxt, EngineKind::Packrat);
        let lj_emitted = emit_rust(&lj_pk).expect("emit left juxt");
        rustc_check_lib_and_empty_bin(dir.path(), &lj_emitted, "pk_left_juxt");
        let lj_ok = format_sexpr(&parse(&lj_pk, "xx!").unwrap(), &lj_pk.hir, &lj_pk.schema);
        run_driver(
            dir.path(),
            &lj_emitted,
            &format!(
                r#"
fn main() {{
    assert_eq!(parse("xx!").unwrap().tree().format_sexpr(), {lj_ok:?});
}}
"#
            ),
            "pk_left_juxt",
        );

        // 10. Eager memo activation in TRACK_ERRORS/RECOVERING mode: first speculative success of
        //     a TRACK_ERRORS-only memoized rule before any rollback must still memoize so arm 2
        //     reuses the memo hit without replaying inner failures into repeat recovery.
        let eager_memo = r#"
            skip / +/
            start s = "p" probe "x"              -> One
                    | "p" (probe ~ "d")* "a" "c" -> Two ;
            probe = "a" "b"? ;
        "#;
        let em_pk = compile_grammar(eager_memo, EngineKind::Packrat);
        let em_emitted = emit_rust(&em_pk).expect("emit eager memo");
        rustc_check_lib_and_empty_bin(dir.path(), &em_emitted, "pk_eager_memo");
        let em_ref = crate::interpret::parse_recovering(
            &em_pk,
            "pa c",
            crate::interpret::RecoveryOptions::default(),
        );
        assert!(em_ref.errors.is_empty());
        let em_sexpr = format_sexpr(&em_ref.tree, &em_pk.hir, &em_pk.schema);
        assert_eq!(em_sexpr, "(STwo \"p\" \"a\" \"c\")");
        run_driver(
            dir.path(),
            &em_emitted,
            &format!(
                r#"
fn main() {{
    let rep = parse_recovering("pa c", RecoveryOptions::default());
    assert!(rep.errors().is_empty(), "valid input must report 0 errors: {{:?}}", rep.errors());
    assert_eq!(rep.tree().format_sexpr(), {em_sexpr:?});
}}
"#
            ),
            "pk_eager_memo",
        );

        // 11. Leading zero-width predicates / nullable calls in FIRST_1-disjoint choices must
        //     still execute in original PEG order in TRACK_ERRORS/RECOVERING mode.
        let pred_memo_rec = r#"
            start s = &probe "x"    -> One
                    | probe "a" "c" -> Two ;
            probe = ("a" "b")* ;
        "#;
        let pmr_pk = compile_grammar(pred_memo_rec, EngineKind::Packrat);
        let pmr_emitted = emit_rust(&pmr_pk).expect("emit pred memo rec");
        rustc_check_lib_and_empty_bin(dir.path(), &pmr_emitted, "pk_pred_memo_rec");
        let pmr_ref = crate::interpret::parse_recovering(
            &pmr_pk,
            "ac",
            crate::interpret::RecoveryOptions::default(),
        );
        assert!(pmr_ref.errors.is_empty());
        let pmr_sexpr = format_sexpr(&pmr_ref.tree, &pmr_pk.hir, &pmr_pk.schema);
        assert_eq!(pmr_sexpr, "(STwo (Probe) \"a\" \"c\")");
        run_driver(
            dir.path(),
            &pmr_emitted,
            &format!(
                r#"
fn main() {{
    let rep = parse_recovering("ac", RecoveryOptions::default());
    assert!(rep.errors().is_empty(), "valid input must report 0 errors: {{:?}}", rep.errors());
    assert_eq!(rep.tree().format_sexpr(), {pmr_sexpr:?});
}}
"#
            ),
            "pk_pred_memo_rec",
        );

        let pred_first1_err = r#"start s = (&("a" "b" "c") "x" | "a") "!" ;"#;
        let pfe_pk = compile_grammar(pred_first1_err, EngineKind::Packrat);
        let pfe_emitted = emit_rust(&pfe_pk).expect("emit pred first1 err");
        rustc_check_lib_and_empty_bin(dir.path(), &pfe_emitted, "pk_pred_first1_err");
        let pfe_err = parse(&pfe_pk, "ab!").unwrap_err();
        assert_eq!((pfe_err.start, pfe_err.end), (2, 3));
        run_driver(
            dir.path(),
            &pfe_emitted,
            &format!(
                r#"
fn main() {{
    let e = parse("ab!").unwrap_err();
    assert_eq!((e.start, e.end), ({es}, {ee}));
    assert_eq!(e.expected.iter().map(String::as_str).collect::<Vec<_>>(), {eexp:?});
}}
"#,
                es = pfe_err.start,
                ee = pfe_err.end,
                eexp = pfe_err.expected,
            ),
            "pk_pred_first1_err",
        );

        let first1_diag_order = r#"
            start s = one | two ;
            one = "b" ;
            two = "d"? !"c" "c" ;
        "#;
        let fdo_pk = compile_grammar(first1_diag_order, EngineKind::Packrat);
        let fdo_emitted = emit_rust(&fdo_pk).expect("emit first1 diag order");
        rustc_check_lib_and_empty_bin(dir.path(), &fdo_emitted, "pk_f1_diag_order");
        let fdo_err = parse(&fdo_pk, "c").unwrap_err();
        run_driver(
            dir.path(),
            &fdo_emitted,
            &format!(
                r#"
fn main() {{
    let e = parse("c").unwrap_err();
    assert_eq!((e.start, e.end), ({es}, {ee}));
    assert_eq!(e.expected.iter().map(String::as_str).collect::<Vec<_>>(), {eexp:?});
    assert_eq!(e.rules.iter().map(String::as_str).collect::<Vec<_>>(), {er:?});
}}
"#,
                es = fdo_err.start,
                ee = fdo_err.end,
                eexp = fdo_err.expected,
                er = fdo_err.rules,
            ),
            "pk_f1_diag_order",
        );

        // 12. Failed non-nullable rule calls (`probe?`, `probe*`, `(probe | "c")`) MUST execute
        //     and memoize `Fail` in TRACK_ERRORS/RECOVERING mode so arm 2 gets a memo hit and
        //     never triggers spurious repeat recovery on valid input `"pc"`.
        let failed_memo_cases = [
            (
                "pk_fail_memo_opt",
                r#"
                    start s = "p" probe? "x"       -> One
                            | ("p" probe)* "p" "c" -> Two ;
                    probe = "b" ;
                "#,
            ),
            (
                "pk_fail_memo_rep",
                r#"
                    start s = "p" probe* "x"       -> One
                            | ("p" probe)* "p" "c" -> Two ;
                    probe = "b" ;
                "#,
            ),
            (
                "pk_fail_memo_choice",
                r#"
                    start s = "p" (probe | "c") "x" -> One
                            | ("p" probe)* "p" "c"  -> Two ;
                    probe = "b" ;
                "#,
            ),
        ];
        for (tag, src) in failed_memo_cases {
            let pk = compile_grammar(src, EngineKind::Packrat);
            let emitted = emit_rust(&pk).expect("emit failed memo");
            rustc_check_lib_and_empty_bin(dir.path(), &emitted, tag);
            let rep_ref = crate::interpret::parse_recovering(
                &pk,
                "pc",
                crate::interpret::RecoveryOptions::default(),
            );
            assert!(rep_ref.errors.is_empty());
            let sexpr = format_sexpr(&rep_ref.tree, &pk.hir, &pk.schema);
            assert_eq!(sexpr, "(STwo \"p\" \"c\")");
            run_driver(
                dir.path(),
                &emitted,
                &format!(
                    r#"
fn main() {{
    let rep = parse_recovering("pc", RecoveryOptions::default());
    assert!(rep.errors().is_empty(), "valid input must report 0 errors: {{:?}}", rep.errors());
    assert_eq!(rep.tree().format_sexpr(), {sexpr:?});
}}
"#
                ),
                tag,
            );
        }

        // 13. Negative predicate AFTER a mandatory consuming terminal (`two = "d"? "c" !"a"`)
        //     must still preserve `one`'s expected tokens and rule stack in diagnostic mode.
        let post_not_diag = r#"
            start s = one | two ;
            one = "b" ;
            two = "d"? "c" !"a" ;
        "#;
        let pnd_pk = compile_grammar(post_not_diag, EngineKind::Packrat);
        let pnd_emitted = emit_rust(&pnd_pk).expect("emit post not diag");
        rustc_check_lib_and_empty_bin(dir.path(), &pnd_emitted, "pk_post_not_diag");
        let pnd_err = parse(&pnd_pk, "ca").unwrap_err();
        assert_eq!((pnd_err.start, pnd_err.end), (0, 1));
        run_driver(
            dir.path(),
            &pnd_emitted,
            &format!(
                r#"
fn main() {{
    let e = parse("ca").unwrap_err();
    assert_eq!((e.start, e.end), ({es}, {ee}));
    assert_eq!(e.expected.iter().map(String::as_str).collect::<Vec<_>>(), {eexp:?});
    assert_eq!(e.rules.iter().map(String::as_str).collect::<Vec<_>>(), {er:?});
}}
"#,
                es = pnd_err.start,
                ee = pnd_err.end,
                eexp = pnd_err.expected,
                er = pnd_err.rules,
            ),
            "pk_post_not_diag",
        );

        // 14. Single-emission guarantee: deeply nested predicate-guarded optionals AND choices
        //     (depth 12) must emit O(n) source size and exact 1:1 bodies (never 2^n duplication).
        let depth_n = 12usize;
        let nested_opt_src = format!(
            "start s = {}\"a\"{} \"!\" ;",
            "(&\"a\" ".repeat(depth_n),
            " \"a\")?".repeat(depth_n),
        );
        let no_pk = compile_grammar(&nested_opt_src, EngineKind::Packrat);
        let no_emitted = emit_rust(&no_pk).expect("emit nested opt");
        assert_eq!(
            no_emitted.matches("let opt_pos_").count(),
            depth_n,
            "nested predicate optionals must emit each body exactly once (no 2^n duplication)"
        );
        assert!(
            no_emitted.len() < 200_000,
            "nested predicate optionals generated excessive source: {} bytes",
            no_emitted.len()
        );
        rustc_check_lib_and_empty_bin(dir.path(), &no_emitted, "pk_nested_opt_linear");

        let nested_choice_src = format!(
            "start s = {}\"a\"{} \"!\" ;",
            "(&\"a\" ".repeat(depth_n),
            " \"a\" | \"b\")".repeat(depth_n),
        );
        let nc_pk = compile_grammar(&nested_choice_src, EngineKind::Packrat);
        let nc_emitted = emit_rust(&nc_pk).expect("emit nested choice");
        assert_eq!(
            nc_emitted.matches("let choice_pos_").count(),
            depth_n,
            "nested predicate choices must emit each choice arm exactly once (no 2^n duplication)"
        );
        assert!(
            nc_emitted.len() < 350_000,
            "nested predicate choices generated excessive source: {} bytes",
            nc_emitted.len()
        );
        rustc_check_lib_and_empty_bin(dir.path(), &nc_emitted, "pk_nested_choice_linear");

        // 15. Prefix-only Pratt memoization must key on actual `min_bp` (not hardcoded 0),
        //     preserving both failed and successful memo-vs-diagnostic parity with interpreter.
        let pref_bp_fail = r#"
            start s = !("p" expr? "x") expr* "!" ;
            expr = "b" -> B
                 > prefix "p" rhs:expr -> P ;
        "#;
        let pbf_pk = compile_grammar(pref_bp_fail, EngineKind::Packrat);
        let pbf_emitted = emit_rust(&pbf_pk).expect("emit pref bp fail");
        assert!(
            pbf_emitted.contains("memo_pratt_key(0, min_bp, start_pos)"),
            "prefix-only Pratt memoization must key on `min_bp`"
        );
        rustc_check_lib_and_empty_bin(dir.path(), &pbf_emitted, "pk_pref_bp_fail");
        let pbf_err = parse(&pbf_pk, "p!!").unwrap_err();
        let pbf_rep = crate::interpret::parse_recovering(
            &pbf_pk,
            "p!!",
            crate::interpret::RecoveryOptions::default(),
        );
        let pbf_sexpr = format_sexpr(&pbf_rep.tree, &pbf_pk.hir, &pbf_pk.schema);
        assert_eq!(pbf_sexpr, "(S (Error \"p\" \"!\") \"!\")");
        let pbf_rcodes: Vec<&str> = pbf_rep.errors.iter().map(|e| e.code).collect();
        run_driver(
            dir.path(),
            &pbf_emitted,
            &format!(
                r#"
fn main() {{
    let e = parse("p!!").unwrap_err();
    assert_eq!(e.code, {ec:?});
    assert_eq!((e.start, e.end), ({es}, {ee}));
    assert_eq!(e.expected.iter().map(String::as_str).collect::<Vec<_>>(), {eexp:?});
    assert_eq!(e.rules.iter().map(String::as_str).collect::<Vec<_>>(), {er:?});

    let rep = parse_recovering("p!!", RecoveryOptions::default());
    assert_eq!(rep.tree().format_sexpr(), {pbf_sexpr:?});
    assert_eq!(
        rep.errors().iter().map(|e| e.code).collect::<Vec<_>>(),
        {pbf_rcodes:?}
    );
    assert_eq!((rep.errors()[0].start, rep.errors()[0].end), ({rs}, {re}));
    assert_eq!(
        rep.errors()[0].expected.iter().map(String::as_str).collect::<Vec<_>>(),
        {rexp:?}
    );
}}
"#,
                ec = pbf_err.code,
                es = pbf_err.start,
                ee = pbf_err.end,
                eexp = pbf_err.expected,
                er = pbf_err.rules,
                rs = pbf_rep.errors[0].start,
                re = pbf_rep.errors[0].end,
                rexp = pbf_rep.errors[0].expected,
            ),
            "pk_pref_bp_fail",
        );

        let pref_bp_ok = r#"
            start s = !("p" expr "x") expr "!" ;
            expr = "b" "d"? -> B
                 > prefix "p" rhs:expr -> P ;
        "#;
        let pbo_pk = compile_grammar(pref_bp_ok, EngineKind::Packrat);
        let pbo_emitted = emit_rust(&pbo_pk).expect("emit pref bp ok");
        rustc_check_lib_and_empty_bin(dir.path(), &pbo_emitted, "pk_pref_bp_ok");
        let pbo_err = parse(&pbo_pk, "pbp").unwrap_err();
        let pbo_rep = crate::interpret::parse_recovering(
            &pbo_pk,
            "pbp",
            crate::interpret::RecoveryOptions::default(),
        );
        let pbo_sexpr = format_sexpr(&pbo_rep.tree, &pbo_pk.hir, &pbo_pk.schema);
        run_driver(
            dir.path(),
            &pbo_emitted,
            &format!(
                r#"
fn main() {{
    let e = parse("pbp").unwrap_err();
    assert_eq!(e.code, {ec:?});
    assert_eq!((e.start, e.end), ({es}, {ee}));
    assert_eq!(e.expected.iter().map(String::as_str).collect::<Vec<_>>(), {eexp:?});
    assert_eq!(e.rules.iter().map(String::as_str).collect::<Vec<_>>(), {er:?});

    let rep = parse_recovering("pbp", RecoveryOptions::default());
    assert_eq!(rep.tree().format_sexpr(), {pbo_sexpr:?});
    assert_eq!((rep.errors()[0].start, rep.errors()[0].end), ({rs}, {re}));
    assert_eq!(
        rep.errors()[0].expected.iter().map(String::as_str).collect::<Vec<_>>(),
        {rexp:?}
    );
}}
"#,
                ec = pbo_err.code,
                es = pbo_err.start,
                ee = pbo_err.end,
                eexp = pbo_err.expected,
                er = pbo_err.rules,
                rs = pbo_rep.errors[0].start,
                re = pbo_rep.errors[0].end,
                rexp = pbo_rep.errors[0].expected,
            ),
            "pk_pref_bp_ok",
        );
    }
}
