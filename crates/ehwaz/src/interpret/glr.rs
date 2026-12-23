use std::collections::VecDeque;

use rustc_hash::{FxHashMap, FxHashSet};

use crate::arena::{FieldId, NodeKindId, RuleId};
use crate::cst::{Token, Tree, TreeBuilder};
use crate::hir::ExtentDir;
use crate::plan::{CompiledGrammar, GlrAction, GlrEpsResolution, GlrPlan, decode_glr_action};
use crate::schema::TreeRecipe;

use super::lex::LexOutput;
use super::types::{ParseError, ParseReport};
use super::{
    current_error_location, finalize_recovering_builder, format_term_kind, rule_names_from_ids,
    wrap_remaining_tokens_as_error,
};

pub(crate) fn parse_glr<'src>(
    compiled: &CompiledGrammar,
    plan: &GlrPlan,
    source: &'src str,
    lex: LexOutput,
) -> Result<Tree<'src>, ParseError> {
    let (tree, _) = run_glr(compiled, plan, source, lex, false, 1)?;
    Ok(tree)
}

pub(crate) fn parse_glr_recovering<'src>(
    compiled: &CompiledGrammar,
    plan: &GlrPlan,
    source: &'src str,
    lex: LexOutput,
    max_errors: usize,
) -> ParseReport<'src> {
    match run_glr(compiled, plan, source, lex, true, max_errors) {
        Ok((tree, errors)) => ParseReport { tree, errors },
        Err(err) => unreachable!("recovering GLR parser never returns Err: {err}"),
    }
}

#[derive(Debug, Clone, Copy)]
struct GssEdge {
    to: u32,
    sppf: u32,
}

#[derive(Debug, Clone)]
struct GssNode {
    state: u32,
    pos: usize,
    edges: Vec<GssEdge>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct SppfFamily {
    prod_id: u32,
    children: Vec<u32>,
}

#[derive(Debug, Clone)]
enum SppfNode {
    Token {
        tok_idx: u32,
        pos: usize,
    },
    Eps {
        eps_id: u32,
        pos: usize,
    },
    NonTerm {
        nt: u32,
        left: usize,
        right: usize,
        families: Vec<SppfFamily>,
    },
}

#[derive(Debug, Clone)]
struct ReductionTask {
    rn_id: u32,
    node: u32,
    rem: u16,
    prefix: Vec<u32>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct Continuation {
    rn_id: u32,
    rem: u16,
    prefix: Vec<u32>,
}

struct GlrEngine<'a> {
    plan: &'a GlrPlan,
    gss: Vec<GssNode>,
    sppf: Vec<SppfNode>,
    frontier: Vec<u32>,
    state_to_gss: Vec<u32>,
    cur_eps: Vec<u32>,
    cur_nt_sppf: FxHashMap<(u32, usize), u32>,
    continuations: FxHashMap<u32, Vec<Continuation>>,
    reduction_queue: VecDeque<ReductionTask>,
    shift_queue: Vec<(u32, u32)>,
    accepted_sppf: Option<u32>,
}

impl<'a> GlrEngine<'a> {
    fn new(plan: &'a GlrPlan) -> Self {
        let gss = vec![GssNode {
            state: 0,
            pos: 0,
            edges: Vec::new(),
        }];
        let mut state_to_gss = vec![u32::MAX; plan.num_states as usize];
        if !state_to_gss.is_empty() {
            state_to_gss[0] = 0;
        }
        Self {
            plan,
            gss,
            sppf: Vec::new(),
            frontier: vec![0],
            state_to_gss,
            cur_eps: vec![u32::MAX; plan.eps_nodes.len()],
            cur_nt_sppf: FxHashMap::default(),
            continuations: FxHashMap::default(),
            reduction_queue: VecDeque::new(),
            shift_queue: Vec::new(),
            accepted_sppf: None,
        }
    }

    fn reset_step_caches(&mut self) {
        self.cur_eps.fill(u32::MAX);
        self.cur_nt_sppf.clear();
        self.continuations.clear();
    }

    fn intern_eps(&mut self, eps_id: u32, pos: usize) -> u32 {
        let existing = self.cur_eps[eps_id as usize];
        if existing != u32::MAX {
            return existing;
        }
        let id = self.sppf.len() as u32;
        self.sppf.push(SppfNode::Eps { eps_id, pos });
        self.cur_eps[eps_id as usize] = id;
        id
    }

    fn intern_nonterm_add_family(
        &mut self,
        nt: u32,
        left: usize,
        right: usize,
        prod_id: u32,
        children: Vec<u32>,
    ) -> u32 {
        let id = if let Some(&existing) = self.cur_nt_sppf.get(&(nt, left)) {
            existing
        } else {
            let new_id = self.sppf.len() as u32;
            self.sppf.push(SppfNode::NonTerm {
                nt,
                left,
                right,
                families: Vec::new(),
            });
            self.cur_nt_sppf.insert((nt, left), new_id);
            new_id
        };
        if let SppfNode::NonTerm { families, .. } = &mut self.sppf[id as usize]
            && !families
                .iter()
                .any(|f| f.prod_id == prod_id && f.children == children)
        {
            families.push(SppfFamily { prod_id, children });
        }
        id
    }

    fn alloc_token(&mut self, tok_idx: u32, pos: usize) -> u32 {
        let id = self.sppf.len() as u32;
        self.sppf.push(SppfNode::Token { tok_idx, pos });
        id
    }

    fn seed_node_all_edges(&mut self, w: u32, cur_col: u16) {
        let state = self.gss[w as usize].state;
        let edge_count = self.gss[w as usize].edges.len();
        match self.plan.action_at(state, cur_col) {
            GlrAction::Accept => {
                if self.accepted_sppf.is_none()
                    && let Some(edge) = self.gss[w as usize].edges.first()
                {
                    self.accepted_sppf = Some(edge.sppf);
                }
            }
            GlrAction::Reduce(rn_id) => {
                self.enqueue_node_reduction(w, rn_id, edge_count);
            }
            GlrAction::Multi(range_idx) => {
                for &raw in self.plan.conflict_slice(range_idx) {
                    match decode_glr_action(raw) {
                        GlrAction::Accept => {
                            if self.accepted_sppf.is_none()
                                && let Some(edge) = self.gss[w as usize].edges.first()
                            {
                                self.accepted_sppf = Some(edge.sppf);
                            }
                        }
                        GlrAction::Reduce(rn_id) => {
                            self.enqueue_node_reduction(w, rn_id, edge_count);
                        }
                        GlrAction::Shift(_) | GlrAction::Multi(_) | GlrAction::Error => {}
                    }
                }
            }
            GlrAction::Shift(_) | GlrAction::Error => {}
        }
    }

    fn enqueue_node_reduction(&mut self, w: u32, rn_id: u32, edge_count: usize) {
        let pop_len = self.plan.rn_reductions[rn_id as usize].pop_len;
        if pop_len == 0 {
            self.reduction_queue.push_back(ReductionTask {
                rn_id,
                node: w,
                rem: 0,
                prefix: Vec::new(),
            });
        } else {
            for i in 0..edge_count {
                let edge = self.gss[w as usize].edges[i];
                self.reduction_queue.push_back(ReductionTask {
                    rn_id,
                    node: edge.to,
                    rem: pop_len - 1,
                    prefix: vec![edge.sppf],
                });
            }
        }
    }

    fn seed_new_edge(&mut self, w: u32, base: u32, sppf: u32, cur_col: u16) {
        let state = self.gss[w as usize].state;
        match self.plan.action_at(state, cur_col) {
            GlrAction::Accept => {
                if self.accepted_sppf.is_none() {
                    self.accepted_sppf = Some(sppf);
                }
            }
            GlrAction::Reduce(rn_id) => {
                let pop_len = self.plan.rn_reductions[rn_id as usize].pop_len;
                if pop_len > 0 {
                    self.reduction_queue.push_back(ReductionTask {
                        rn_id,
                        node: base,
                        rem: pop_len - 1,
                        prefix: vec![sppf],
                    });
                }
            }
            GlrAction::Multi(range_idx) => {
                for &raw in self.plan.conflict_slice(range_idx) {
                    match decode_glr_action(raw) {
                        GlrAction::Accept => {
                            if self.accepted_sppf.is_none() {
                                self.accepted_sppf = Some(sppf);
                            }
                        }
                        GlrAction::Reduce(rn_id) => {
                            let pop_len = self.plan.rn_reductions[rn_id as usize].pop_len;
                            if pop_len > 0 {
                                self.reduction_queue.push_back(ReductionTask {
                                    rn_id,
                                    node: base,
                                    rem: pop_len - 1,
                                    prefix: vec![sppf],
                                });
                            }
                        }
                        GlrAction::Shift(_) | GlrAction::Multi(_) | GlrAction::Error => {}
                    }
                }
            }
            GlrAction::Shift(_) | GlrAction::Error => {}
        }

        if let Some(conts) = self.continuations.get(&w) {
            for cont in conts {
                let mut next_prefix = cont.prefix.clone();
                next_prefix.push(sppf);
                self.reduction_queue.push_back(ReductionTask {
                    rn_id: cont.rn_id,
                    node: base,
                    rem: cont.rem - 1,
                    prefix: next_prefix,
                });
            }
        }
    }

    fn process_reductions(&mut self, cur_step: usize, cur_col: u16) {
        while let Some(task) = self.reduction_queue.pop_front() {
            if task.rem == 0 {
                let rn = &self.plan.rn_reductions[task.rn_id as usize];
                let prod_id = rn.prod_id;
                let lhs = rn.lhs;
                let pop_len = rn.pop_len;
                let tail_start = rn.eps_tail_start as usize;
                let tail_end = tail_start + rn.eps_tail_len as usize;
                let base = task.node;

                let mut children = Vec::with_capacity(task.prefix.len() + (tail_end - tail_start));
                children.extend(task.prefix.iter().rev().copied());
                for idx in tail_start..tail_end {
                    let eps_id = self.plan.eps_tail_pool[idx];
                    children.push(self.intern_eps(eps_id, cur_step));
                }

                let left = if pop_len == 0 {
                    cur_step
                } else {
                    self.gss[base as usize].pos
                };
                let right = cur_step;
                let all_eps_here = children.iter().all(|&cid| {
                    matches!(self.sppf[cid as usize], SppfNode::Eps { pos, .. } if pos == cur_step)
                });

                let sppf_id = if left == right || all_eps_here {
                    let eps_id = self.plan.nt_to_eps[lhs as usize];
                    debug_assert_ne!(eps_id, u32::MAX);
                    self.intern_eps(eps_id, cur_step)
                } else {
                    self.intern_nonterm_add_family(lhs, left, right, prod_id, children)
                };

                let base_state = self.gss[base as usize].state;
                let Some(goto_state) = self.plan.goto_at(base_state, lhs) else {
                    continue;
                };

                let existing_w = self.state_to_gss[goto_state as usize];
                if existing_w == u32::MAX {
                    let w = self.gss.len() as u32;
                    self.gss.push(GssNode {
                        state: goto_state,
                        pos: cur_step,
                        edges: vec![GssEdge {
                            to: base,
                            sppf: sppf_id,
                        }],
                    });
                    self.state_to_gss[goto_state as usize] = w;
                    self.frontier.push(w);
                    self.seed_node_all_edges(w, cur_col);
                } else if add_edge_if_absent(&mut self.gss, existing_w, base, sppf_id) {
                    self.seed_new_edge(existing_w, base, sppf_id, cur_col);
                }
            } else {
                let curr = task.node;
                if self.gss[curr as usize].pos == cur_step {
                    let cont = Continuation {
                        rn_id: task.rn_id,
                        rem: task.rem,
                        prefix: task.prefix.clone(),
                    };
                    let list = self.continuations.entry(curr).or_default();
                    if list.contains(&cont) {
                        continue;
                    }
                    list.push(cont);
                }

                let edge_count = self.gss[curr as usize].edges.len();
                for i in 0..edge_count {
                    let edge = self.gss[curr as usize].edges[i];
                    let mut next_prefix = task.prefix.clone();
                    next_prefix.push(edge.sppf);
                    self.reduction_queue.push_back(ReductionTask {
                        rn_id: task.rn_id,
                        node: edge.to,
                        rem: task.rem - 1,
                        prefix: next_prefix,
                    });
                }
            }
        }
    }

    fn collect_shifts(&mut self, cur_col: u16) {
        self.shift_queue.clear();
        for &w in &self.frontier {
            let state = self.gss[w as usize].state;
            match self.plan.action_at(state, cur_col) {
                GlrAction::Shift(target) => {
                    self.shift_queue.push((w, target));
                }
                GlrAction::Multi(range_idx) => {
                    for &raw in self.plan.conflict_slice(range_idx) {
                        if let GlrAction::Shift(target) = decode_glr_action(raw) {
                            self.shift_queue.push((w, target));
                        }
                    }
                }
                GlrAction::Reduce(_) | GlrAction::Accept | GlrAction::Error => {}
            }
        }
    }

    fn perform_shifts(&mut self, cur_step: usize, tok_idx: u32, next_col: u16) {
        let tok_sppf = self.alloc_token(tok_idx, cur_step);
        for &w in &self.frontier {
            let st = self.gss[w as usize].state as usize;
            self.state_to_gss[st] = u32::MAX;
        }
        let next_step = cur_step + 1;
        let mut next_frontier = Vec::new();
        for i in 0..self.shift_queue.len() {
            let (from_gss, target_state) = self.shift_queue[i];
            let existing = self.state_to_gss[target_state as usize];
            if existing == u32::MAX {
                let nid = self.gss.len() as u32;
                self.gss.push(GssNode {
                    state: target_state,
                    pos: next_step,
                    edges: vec![GssEdge {
                        to: from_gss,
                        sppf: tok_sppf,
                    }],
                });
                self.state_to_gss[target_state as usize] = nid;
                next_frontier.push(nid);
            } else {
                add_edge_if_absent(&mut self.gss, existing, from_gss, tok_sppf);
            }
        }
        self.frontier = next_frontier;
        self.reset_step_caches();
        for i in 0..self.frontier.len() {
            let w = self.frontier[i];
            self.seed_node_all_edges(w, next_col);
        }
    }

    fn reseed_for_recovery(&mut self, cur_col: u16) {
        for &w in &self.frontier {
            let st = self.gss[w as usize].state as usize;
            self.state_to_gss[st] = u32::MAX;
        }
        self.reset_step_caches();
        self.reduction_queue.clear();
        self.accepted_sppf = None;
        for i in 0..self.frontier.len() {
            let w = self.frontier[i];
            self.seed_node_all_edges(w, cur_col);
        }
    }
}

fn add_edge_if_absent(gss: &mut [GssNode], from: u32, to: u32, sppf: u32) -> bool {
    let edges = &mut gss[from as usize].edges;
    if edges.iter().any(|e| e.to == to) {
        return false;
    }
    edges.push(GssEdge { to, sppf });
    true
}

fn run_glr<'src>(
    compiled: &CompiledGrammar,
    plan: &GlrPlan,
    source: &'src str,
    lex: LexOutput,
    recovering: bool,
    max_errors: usize,
) -> Result<(Tree<'src>, Vec<ParseError>), ParseError> {
    let LexOutput {
        tokens,
        trivia_mask,
        non_trivia,
        mut errors,
    } = lex;

    let eof_col = plan.num_terminals.saturating_sub(1) as u16;
    let col_at = |p: usize| -> u16 {
        non_trivia
            .get(p)
            .and_then(|&ti| tokens.get(ti as usize))
            .map_or(eof_col, |t| t.kind)
    };

    let mut engine = GlrEngine::new(plan);
    let mut pos = 0usize;
    let mut cur_col = col_at(0);
    let mut skipped_tokens: Vec<u32> = Vec::new();

    engine.seed_node_all_edges(0, cur_col);

    loop {
        engine.process_reductions(pos, cur_col);

        if pos >= non_trivia.len() {
            break;
        }

        engine.collect_shifts(cur_col);
        if engine.shift_queue.is_empty() {
            let err = make_glr_unexpected_error(
                compiled,
                plan,
                source,
                &tokens,
                &non_trivia,
                pos,
                &engine.gss,
                &engine.frontier,
                eof_col,
            );
            if !recovering {
                return Err(err);
            }
            if errors.len() >= max_errors {
                break;
            }
            errors.push(err);
            skipped_tokens.push(non_trivia[pos]);
            pos += 1;
            cur_col = col_at(pos);
            engine.reseed_for_recovery(cur_col);
            continue;
        }

        let tok_idx = non_trivia[pos];
        let next_col = col_at(pos + 1);
        engine.perform_shifts(pos, tok_idx, next_col);
        pos += 1;
        cur_col = next_col;
    }

    if let Some(root_sppf) = engine.accepted_sppf
        && pos >= non_trivia.len()
    {
        let strict_res = resolve_strict_sppf(
            compiled,
            plan,
            source,
            &tokens,
            &non_trivia,
            &engine.sppf,
            root_sppf,
        );
        if !recovering {
            let chosen = strict_res?;
            let mut builder = TreeBuilder::new(source, tokens, trivia_mask);
            materialize_sppf(
                root_sppf,
                &engine.sppf,
                plan,
                Some(&chosen),
                None,
                &mut builder,
            );
            return Ok((builder.finish_top(), errors));
        }

        if let Err(err) = strict_res
            && errors.len() < max_errors
        {
            errors.push(err);
        }
        let best_fam = compute_best_families(plan, &engine.sppf);
        let mut builder = TreeBuilder::new(source, tokens, trivia_mask);
        for &tok_idx in &skipped_tokens {
            let m = builder.mark();
            builder.push_token(tok_idx, FieldId::NONE);
            builder.wrap(m, NodeKindId(0));
        }
        materialize_sppf(
            root_sppf,
            &engine.sppf,
            plan,
            None,
            Some(&best_fam),
            &mut builder,
        );
        return Ok((finalize_recovering_builder(builder), errors));
    }

    let err = make_glr_unexpected_error(
        compiled,
        plan,
        source,
        &tokens,
        &non_trivia,
        pos,
        &engine.gss,
        &engine.frontier,
        eof_col,
    );
    if !recovering {
        return Err(err);
    }
    if errors.len() < max_errors {
        errors.push(err);
    }

    let best_fam = compute_best_families(plan, &engine.sppf);
    let mut builder = TreeBuilder::new(source, tokens, trivia_mask);
    for sppf_id in collect_partial_derivations(&engine.gss, &engine.frontier) {
        materialize_sppf(
            sppf_id,
            &engine.sppf,
            plan,
            None,
            Some(&best_fam),
            &mut builder,
        );
    }
    for &tok_idx in &skipped_tokens {
        let m = builder.mark();
        builder.push_token(tok_idx, FieldId::NONE);
        builder.wrap(m, NodeKindId(0));
    }
    wrap_remaining_tokens_as_error(&mut builder, &non_trivia, &mut pos);
    builder.wrap(0, NodeKindId(0));
    Ok((builder.finish_top(), errors))
}

#[inline]
fn sppf_span(node: &SppfNode) -> (usize, usize) {
    match node {
        SppfNode::Token { pos, .. } => (*pos, *pos + 1),
        SppfNode::Eps { pos, .. } => (*pos, *pos),
        SppfNode::NonTerm { left, right, .. } => (*left, *right),
    }
}

/// Apply node-local rank (`@prefer`/`@avoid`) and shared-field extent tie-break
/// (`@longest(field)` / `@shortest(field)`) to a packed SPPF node's families.
fn select_optimal_families(
    plan: &GlrPlan,
    sppf: &[SppfNode],
    families: &[SppfFamily],
) -> Vec<usize> {
    if families.len() <= 1 {
        return (0..families.len()).collect();
    }
    if !plan.has_disambig {
        return (0..families.len()).collect();
    }

    let mut max_rank = i8::MIN;
    for fam in families {
        let r = plan.prod_rank[fam.prod_id as usize];
        if r > max_rank {
            max_rank = r;
        }
    }
    let mut winners: Vec<usize> = families
        .iter()
        .enumerate()
        .filter_map(|(i, fam)| (plan.prod_rank[fam.prod_id as usize] == max_rank).then_some(i))
        .collect();
    if winners.len() <= 1 {
        return winners;
    }

    // Tier 2: shared-field extent tie-break iff EVERY rank-tied family declares the
    // exact same `(ExtentDir, FieldId)` and shares an aligned `field.left` token boundary.
    let Some(first_ext) = plan.prod_extent[families[winners[0]].prod_id as usize] else {
        return winners;
    };
    let mut spans: Vec<(usize, usize)> = Vec::with_capacity(winners.len());
    let mut common_left: Option<usize> = None;
    for &fi in &winners {
        let fam = &families[fi];
        let Some(ext) = plan.prod_extent[fam.prod_id as usize] else {
            return winners;
        };
        if ext.dir != first_ext.dir || ext.field != first_ext.field {
            return winners;
        }
        let Some(&child_id) = fam.children.get(ext.slot as usize) else {
            return winners;
        };
        let (cl, cr) = sppf_span(&sppf[child_id as usize]);
        match common_left {
            None => common_left = Some(cl),
            Some(prev) if prev != cl => return winners,
            Some(_) => {}
        }
        spans.push((cl, cr));
    }

    let target_len = match first_ext.dir {
        ExtentDir::Longest => spans
            .iter()
            .map(|&(l, r)| r.saturating_sub(l))
            .max()
            .unwrap_or(0),
        ExtentDir::Shortest => spans
            .iter()
            .map(|&(l, r)| r.saturating_sub(l))
            .min()
            .unwrap_or(0),
    };
    let mut kept = Vec::with_capacity(winners.len());
    for (&fi, &(l, r)) in winners.iter().zip(spans.iter()) {
        if r.saturating_sub(l) == target_len {
            kept.push(fi);
        }
    }
    winners = kept;
    winners
}

/// Iterative O(V + F + E) strict selected-forest resolution with visiting/visited cycle detection.
fn resolve_strict_sppf(
    compiled: &CompiledGrammar,
    plan: &GlrPlan,
    source: &str,
    tokens: &[Token],
    non_trivia: &[u32],
    sppf: &[SppfNode],
    root_sppf: u32,
) -> Result<Vec<usize>, ParseError> {
    // state: 0 = unvisited, 1 = visiting, 2 = resolved_ok
    let mut state = vec![0u8; sppf.len()];
    let mut chosen = vec![usize::MAX; sppf.len()];
    let mut stack: Vec<(u32, usize, usize)> = Vec::with_capacity(64);

    // Push root frame after validating node selection.
    let push_node = |id: u32,
                     state: &mut [u8],
                     chosen: &mut [usize],
                     stack: &mut Vec<(u32, usize, usize)>|
     -> Result<(), ParseError> {
        let idx = id as usize;
        match state[idx] {
            2 => return Ok(()),
            1 => {
                if let SppfNode::NonTerm {
                    nt, left, right, ..
                } = &sppf[idx]
                {
                    return Err(make_ambiguous_error(
                        compiled, plan, source, tokens, non_trivia, *nt, *left, *right,
                    ));
                }
                return Ok(());
            }
            _ => {}
        }
        match &sppf[idx] {
            SppfNode::Token { .. } => {
                state[idx] = 2;
            }
            SppfNode::Eps { eps_id, pos } => {
                let e_idx = *eps_id as usize;
                if matches!(plan.eps_resolution[e_idx], GlrEpsResolution::Ambiguous) {
                    let node = &plan.eps_nodes[e_idx];
                    return Err(make_ambiguous_error(
                        compiled, plan, source, tokens, non_trivia, node.nt, *pos, *pos,
                    ));
                }
                state[idx] = 2;
            }
            SppfNode::NonTerm {
                nt,
                left,
                right,
                families,
            } => {
                let winners = select_optimal_families(plan, sppf, families);
                if winners.len() != 1 {
                    return Err(make_ambiguous_error(
                        compiled, plan, source, tokens, non_trivia, *nt, *left, *right,
                    ));
                }
                let fam_idx = winners[0];
                chosen[idx] = fam_idx;
                state[idx] = 1;
                stack.push((id, fam_idx, 0));
            }
        }
        Ok(())
    };

    push_node(root_sppf, &mut state, &mut chosen, &mut stack)?;
    while let Some((nid, fam_idx, child_i)) = stack.pop() {
        let SppfNode::NonTerm { families, .. } = &sppf[nid as usize] else {
            continue;
        };
        let children = &families[fam_idx].children;
        if child_i < children.len() {
            stack.push((nid, fam_idx, child_i + 1));
            push_node(children[child_i], &mut state, &mut chosen, &mut stack)?;
        } else {
            state[nid as usize] = 2;
        }
    }

    Ok(chosen)
}

fn family_better_tiebreak(
    sppf: &[SppfNode],
    cand_h: u32,
    cand_fam: &SppfFamily,
    cur_h: u32,
    cur_fam: &SppfFamily,
) -> bool {
    if cand_h != cur_h {
        return cand_h < cur_h;
    }
    if cand_fam.prod_id != cur_fam.prod_id {
        return cand_fam.prod_id < cur_fam.prod_id;
    }
    for (&ca, &cb) in cand_fam.children.iter().zip(cur_fam.children.iter()) {
        let ra = sppf_span(&sppf[ca as usize]).1;
        let rb = sppf_span(&sppf[cb as usize]).1;
        if ra != rb {
            return ra < rb;
        }
    }
    false
}

/// Preference-aware finite recovery family selection:
/// Pass 1 relaxes only families surviving `select_optimal_families`;
/// Pass 2 falls back to raw families only for nodes lacking a finite preferred proof.
fn compute_best_families(plan: &GlrPlan, sppf: &[SppfNode]) -> Vec<Option<(u32, usize)>> {
    let mut best: Vec<Option<(u32, usize)>> = vec![None; sppf.len()];
    let mut opt_winners: Vec<Vec<usize>> = vec![Vec::new(); sppf.len()];
    for (id, node) in sppf.iter().enumerate() {
        match node {
            SppfNode::Token { .. } | SppfNode::Eps { .. } => {
                best[id] = Some((1, 0));
            }
            SppfNode::NonTerm { families, .. } => {
                opt_winners[id] = select_optimal_families(plan, sppf, families);
            }
        }
    }

    for pass in 0..2 {
        loop {
            let mut changed = false;
            for (id, node) in sppf.iter().enumerate() {
                if pass == 1 && best[id].is_some() {
                    continue;
                }
                let SppfNode::NonTerm { families, .. } = node else {
                    continue;
                };
                for (fam_idx, fam) in families.iter().enumerate() {
                    if pass == 0 && !opt_winners[id].contains(&fam_idx) {
                        continue;
                    }
                    let mut max_child_h = 0u32;
                    let mut all_ready = true;
                    for &c in &fam.children {
                        if let Some((ch, _)) = best[c as usize] {
                            max_child_h = max_child_h.max(ch);
                        } else {
                            all_ready = false;
                            break;
                        }
                    }
                    if !all_ready {
                        continue;
                    }
                    let cand_h = max_child_h.saturating_add(1);
                    let is_better = match best[id] {
                        None => true,
                        Some((cur_h, cur_fam)) => {
                            family_better_tiebreak(sppf, cand_h, fam, cur_h, &families[cur_fam])
                        }
                    };
                    if is_better {
                        best[id] = Some((cand_h, fam_idx));
                        changed = true;
                    }
                }
            }
            if !changed {
                break;
            }
        }
    }

    best
}

fn collect_partial_derivations(gss: &[GssNode], frontier: &[u32]) -> Vec<u32> {
    let Some(&best_w) = frontier
        .iter()
        .max_by_key(|&&w| (gss[w as usize].pos, gss[w as usize].edges.len(), w))
    else {
        return Vec::new();
    };
    if best_w == 0 {
        return Vec::new();
    }

    // BFS backwards from `best_w` to node 0 to obtain a simple path in left-to-right order.
    let mut seen = vec![false; gss.len()];
    let mut next_towards_w: Vec<Option<(u32, u32)>> = vec![None; gss.len()];
    let mut q = VecDeque::new();
    seen[best_w as usize] = true;
    q.push_back(best_w);

    let mut reached_zero = false;
    while let Some(u) = q.pop_front() {
        if u == 0 {
            reached_zero = true;
            break;
        }
        for edge in &gss[u as usize].edges {
            let v = edge.to;
            if !seen[v as usize] {
                seen[v as usize] = true;
                next_towards_w[v as usize] = Some((u, edge.sppf));
                q.push_back(v);
            }
        }
    }

    if !reached_zero {
        return Vec::new();
    }

    let mut sppfs = Vec::new();
    let mut cur = 0u32;
    while cur != best_w {
        let Some((next, sppf_id)) = next_towards_w[cur as usize] else {
            break;
        };
        sppfs.push(sppf_id);
        cur = next;
    }
    sppfs
}

fn materialize_sppf(
    sppf_id: u32,
    sppf: &[SppfNode],
    plan: &GlrPlan,
    chosen_fam: Option<&[usize]>,
    best_fam: Option<&[Option<(u32, usize)>]>,
    builder: &mut TreeBuilder<'_>,
) {
    // Iterative explicit stack avoids call-stack overflow on deep left-recursive chains.
    // Frame: (sppf_id, fam_idx, prod_id, lhs_mark, mark_base, next_child)
    let mut frames: Vec<(u32, usize, u32, u32, usize, usize)> = Vec::new();
    let mut mark_stack: Vec<u32> = Vec::new();
    let mut cur = Some(sppf_id);
    loop {
        if let Some(id) = cur.take() {
            match &sppf[id as usize] {
                SppfNode::Token { tok_idx, .. } => {
                    builder.push_token(*tok_idx, FieldId::NONE);
                }
                SppfNode::Eps { eps_id, .. } => {
                    materialize_eps(*eps_id, plan, &mut mark_stack, builder);
                }
                SppfNode::NonTerm { families, .. } => {
                    let fam_idx = if let Some(chosen) = chosen_fam {
                        chosen[id as usize]
                    } else if let Some(best) = best_fam {
                        match best[id as usize] {
                            Some((_, idx)) => idx,
                            None => usize::MAX,
                        }
                    } else {
                        0
                    };
                    if let Some(fam) = families.get(fam_idx) {
                        let lhs_mark = builder.mark();
                        let mark_base = mark_stack.len();
                        frames.push((id, fam_idx, fam.prod_id, lhs_mark, mark_base, 0));
                    }
                }
            }
        }
        let Some(top) = frames.last_mut() else {
            break;
        };
        let child_opt = match &sppf[top.0 as usize] {
            SppfNode::NonTerm { families, .. } => families[top.1].children.get(top.5).copied(),
            _ => None,
        };
        if let Some(child) = child_opt {
            top.5 += 1;
            mark_stack.push(builder.mark());
            cur = Some(child);
        } else {
            let (_, _, prod_id, lhs_mark, mark_base, _) = frames.pop().unwrap();
            let prod = &plan.productions[prod_id as usize];
            apply_recipe(&prod.recipe, lhs_mark, &mark_stack[mark_base..], builder);
            mark_stack.truncate(mark_base);
        }
    }
}

fn materialize_eps(
    eps_id: u32,
    plan: &GlrPlan,
    mark_stack: &mut Vec<u32>,
    builder: &mut TreeBuilder<'_>,
) {
    let mut frames: Vec<(u32, u32, usize, usize, usize)> = Vec::new();
    let mut cur = Some(eps_id);
    loop {
        if let Some(id) = cur.take() {
            let node = &plan.eps_nodes[id as usize];
            if node.families_len > 0 {
                let rel = plan
                    .eps_recovery_choice
                    .get(id as usize)
                    .copied()
                    .unwrap_or(0) as usize;
                let fam = &plan.eps_families[node.families_start as usize + rel];
                let lhs_mark = builder.mark();
                let mark_base = mark_stack.len();
                let start = fam.children_start as usize;
                let end = start + fam.children_len as usize;
                frames.push((fam.prod_id, lhs_mark, mark_base, start, end));
            }
        }
        let Some(top) = frames.last_mut() else {
            break;
        };
        if top.3 < top.4 {
            let child_eps = plan.eps_child_pool[top.3];
            top.3 += 1;
            mark_stack.push(builder.mark());
            cur = Some(child_eps);
        } else {
            let (prod_id, lhs_mark, mark_base, _, _) = frames.pop().unwrap();
            let prod = &plan.productions[prod_id as usize];
            apply_recipe(&prod.recipe, lhs_mark, &mark_stack[mark_base..], builder);
            mark_stack.truncate(mark_base);
        }
    }
}

fn apply_recipe(
    recipe: &TreeRecipe,
    lhs_mark: u32,
    slot_marks: &[u32],
    builder: &mut TreeBuilder<'_>,
) {
    let slots = match recipe {
        TreeRecipe::Transparent { slots } | TreeRecipe::Construct { slots, .. } => slots,
    };
    let rhs_len = slot_marks.len();
    for sr in slots {
        let slot_i = sr.slot as usize;
        let start = if slot_i < rhs_len {
            slot_marks[slot_i]
        } else {
            builder.pending_len() as u32
        };
        let end = if slot_i + 1 < rhs_len {
            slot_marks[slot_i + 1]
        } else {
            builder.pending_len() as u32
        };
        builder.tag_range(start, end, sr.field);
    }
    if let TreeRecipe::Construct { kind, .. } = recipe {
        builder.wrap(lhs_mark, *kind);
    }
}

#[allow(clippy::too_many_arguments)]
fn make_ambiguous_error(
    compiled: &CompiledGrammar,
    plan: &GlrPlan,
    source: &str,
    tokens: &[Token],
    non_trivia: &[u32],
    nt: u32,
    left: usize,
    right: usize,
) -> ParseError {
    let (start, end) = if left < right {
        let s = non_trivia
            .get(left)
            .and_then(|&ti| tokens.get(ti as usize))
            .map_or(source.len() as u32, |t| t.start);
        let e = non_trivia
            .get(right - 1)
            .and_then(|&ti| tokens.get(ti as usize))
            .map_or(s, |t| t.end);
        (s, e.max(s))
    } else {
        let pos_byte = non_trivia
            .get(left)
            .and_then(|&ti| tokens.get(ti as usize))
            .map_or(source.len() as u32, |t| t.start);
        (pos_byte, pos_byte)
    };

    let found = if start < end {
        let s = (start as usize).min(source.len());
        let e = (end as usize).clamp(s, source.len());
        source.get(s..e).map(str::to_string)
    } else {
        None
    };

    let rule_name = plan
        .nt_rules
        .get(nt as usize)
        .copied()
        .flatten()
        .and_then(|rid| compiled.hir.rules.get(rid))
        .map(|r| r.name.clone())
        .unwrap_or_else(|| {
            plan.nt_names
                .get(nt as usize)
                .cloned()
                .unwrap_or_else(|| format!("nt#{nt}"))
        });

    ParseError {
        code: "E_PARSE_AMBIGUOUS",
        message: format!("ambiguous derivation for rule `{rule_name}`"),
        start,
        end,
        found,
        expected: Vec::new(),
        rules: vec![rule_name],
    }
}

#[allow(clippy::too_many_arguments)]
fn make_glr_unexpected_error(
    compiled: &CompiledGrammar,
    plan: &GlrPlan,
    source: &str,
    tokens: &[Token],
    non_trivia: &[u32],
    pos: usize,
    gss: &[GssNode],
    frontier: &[u32],
    eof_col: u16,
) -> ParseError {
    let (start, end, found) = current_error_location(source, tokens, non_trivia, pos);
    let message = match &found {
        Some(text) => format!("unexpected token `{text}`"),
        None => "unexpected end of input".to_string(),
    };

    let mut seen_cols = vec![false; plan.num_terminals as usize];
    let mut expected_cols = Vec::new();
    let mut seen_rules: FxHashSet<RuleId> = FxHashSet::default();
    let mut rule_ids = Vec::new();

    for &w in frontier {
        let state = gss[w as usize].state;
        for col in plan.expected_terminals(state) {
            if !seen_cols[col as usize] {
                seen_cols[col as usize] = true;
                expected_cols.push(col);
            }
        }
        if let Some(ctx) = plan.state_contexts.get(state as usize) {
            for &rid in ctx {
                if seen_rules.insert(rid) {
                    rule_ids.push(rid);
                }
            }
        }
    }

    expected_cols.sort_unstable();
    let expected = expected_cols
        .into_iter()
        .map(|col| {
            if col == eof_col {
                "EOF".to_string()
            } else {
                format_term_kind(compiled, col)
            }
        })
        .collect();
    let rules = rule_names_from_ids(compiled, &rule_ids);

    ParseError {
        code: "E_PARSE_UNEXPECTED",
        message,
        start,
        end,
        found,
        expected,
        rules,
    }
}

#[cfg(test)]
mod tests {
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
            panic!(
                "compile failed for {engine:?}:\n{}",
                d.render_human(&sm, false)
            )
        })
    }

    #[test]
    fn parses_hidden_left_recursion() {
        let glr = compile(
            r#"
            use std.ws.WHITESPACE
            skip WHITESPACE
            start s = a s "b" | "x" ;
            a = ;
            "#,
            EngineKind::Glr,
        );
        let t0 = parse(&glr, "x").expect("parses x");
        assert_eq!(format_sexpr(&t0, &glr.hir, &glr.schema), "(S \"x\")");

        let t1 = parse(&glr, "x b").expect("parses x b");
        assert_eq!(
            format_sexpr(&t1, &glr.hir, &glr.schema),
            "(S (A) (S \"x\") \"b\")"
        );

        let t2 = parse(&glr, "x b b").expect("parses x b b");
        assert_eq!(
            format_sexpr(&t2, &glr.hir, &glr.schema),
            "(S (A) (S (A) (S \"x\") \"b\") \"b\")"
        );
    }

    #[test]
    fn rejects_cyclic_nullable_and_recovers_valid_tree() {
        let glr = compile("start s = s | () ;", EngineKind::Glr);
        let err = parse(&glr, "").expect_err("cyclic nullable must fail with ambiguity");
        assert_eq!(err.code, "E_PARSE_AMBIGUOUS");
        assert_eq!(err.rules, vec!["s".to_string()]);

        let report = parse_recovering(&glr, "", RecoveryOptions::default());
        assert_eq!(report.errors.len(), 1);
        assert_eq!(report.errors[0].code, "E_PARSE_AMBIGUOUS");
        assert_eq!(format_sexpr(&report.tree, &glr.hir, &glr.schema), "(S)");
    }

    #[test]
    fn parses_unambiguous_right_nullable_chain_matching_lalr() {
        let src = r#"
            use std.ws.WHITESPACE
            skip WHITESPACE
            start x = head:"a" bf:b cf:c ;
            b = ;
            c = ;
        "#;
        let glr = compile(src, EngineKind::Glr);
        let lr = compile(src, EngineKind::Lalr);

        let t_glr = parse(&glr, "a").expect("GLR parses right-nullable chain");
        let t_lr = parse(&lr, "a").expect("LALR parses right-nullable chain");
        let s_glr = format_sexpr(&t_glr, &glr.hir, &glr.schema);
        let s_lr = format_sexpr(&t_lr, &lr.hir, &lr.schema);
        assert_eq!(s_glr, "(X head=\"a\" bf=(B) cf=(C))");
        assert_eq!(s_glr, s_lr);
    }

    #[test]
    fn parses_unbounded_lookahead_arrow_vs_tuple() {
        let src = r#"
            use std.ascii.IDENT
            use std.ws.WHITESPACE
            skip WHITESPACE

            start expr = "(" params ")" "=>" body:expr -> Arrow
                       | "(" group ")"                 -> Paren
                       | IDENT                         -> Var ;
            params = args:IDENT ("," args:IDENT)* ;
            group = items:expr ("," items:expr)* ;
        "#;
        let glr = compile(src, EngineKind::Glr);

        let arrow = parse(&glr, "(a, b, c) => a").expect("parses arrow with unbounded lookahead");
        assert_eq!(
            format_sexpr(&arrow, &glr.hir, &glr.schema),
            "(ExprArrow \"(\" (Params args=\"a\" \",\" args=\"b\" \",\" args=\"c\") \")\" \"=>\" body=(ExprVar \"a\"))"
        );

        let tuple = parse(&glr, "(a, b, c)").expect("parses tuple with unbounded lookahead");
        assert_eq!(
            format_sexpr(&tuple, &glr.hir, &glr.schema),
            "(ExprParen \"(\" (Group items=(ExprVar \"a\") \",\" items=(ExprVar \"b\") \",\" items=(ExprVar \"c\")) \")\")"
        );
    }

    #[test]
    fn unit_cycle_ambiguity_terminates_without_stack_overflow() {
        let glr = compile(
            r#"
            start a = b ;
            b = a | "x" ;
            "#,
            EngineKind::Glr,
        );
        let err = parse(&glr, "x").expect_err("unit cycle is ambiguous");
        assert_eq!(err.code, "E_PARSE_AMBIGUOUS");

        let report = parse_recovering(&glr, "x", RecoveryOptions::default());
        assert_eq!(report.errors.len(), 1);
        assert_eq!(report.errors[0].code, "E_PARSE_AMBIGUOUS");
        assert_eq!(
            format_sexpr(&report.tree, &glr.hir, &glr.schema),
            "(A (B \"x\"))"
        );
    }

    #[test]
    fn parity_with_ll_and_lalr_and_error_recovery() {
        let src = r#"
            use std.ascii.IDENT
            use std.num.UINT
            use std.ws.WHITESPACE
            use std.comment.C_BLOCK

            skip WHITESPACE
            trivia C_BLOCK

            start program = stmts:stmt*

            stmt = "let" name:IDENT "=" value:expr ";" -> Let
                 | value:expr ";"                     -> Expr

            expr = UINT                               -> Int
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
        let ll = compile(src, EngineKind::Ll);
        let lr = compile(src, EngineKind::Lalr);
        let glr = compile(src, EngineKind::Glr);

        for input in [
            "/* c1 */ let x = -2^2 + f(1, 2)[0]; /* c2 */ letter;",
            "a < b ? c : d^e^f;",
            "(a < b) < c;",
        ] {
            let ll_s = format_sexpr(&parse(&ll, input).unwrap(), &ll.hir, &ll.schema);
            let lr_s = format_sexpr(&parse(&lr, input).unwrap(), &lr.hir, &lr.schema);
            let glr_s = format_sexpr(&parse(&glr, input).unwrap(), &glr.hir, &glr.schema);
            assert_eq!(glr_s, ll_s);
            assert_eq!(glr_s, lr_s);
        }

        // Strict parse error check
        let err = parse(&glr, "let x = * 2;").expect_err("syntax error fails");
        assert_eq!(err.code, "E_PARSE_UNEXPECTED");
        assert_eq!(err.found.as_deref(), Some("*"));
        assert!(!err.expected.is_empty());
        assert!(!err.rules.is_empty());

        // Recovering parse checks
        for bad in ["let x = ;", "let x = 1 +", "let x = * 2;"] {
            let rep = parse_recovering(&glr, bad, RecoveryOptions::default());
            assert!(!rep.errors.is_empty(), "expected errors for `{bad}`");
            let sexpr = format_sexpr(&rep.tree, &glr.hir, &glr.schema);
            assert!(sexpr.contains("Error"), "expected Error in `{sexpr}`");
        }

        // Non-nullable start rule recovery on malformed inputs & lex errors
        let full_prec = compile(
            r#"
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
            "#,
            EngineKind::Glr,
        );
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
            "/* kept */ 1 + * 2 /* tail */",
        ] {
            let rep = parse_recovering(&full_prec, bad, RecoveryOptions::default());
            assert!(!rep.errors.is_empty(), "expected errors for `{bad}`");
            let sexpr = format_sexpr(&rep.tree, &full_prec.hir, &full_prec.schema);
            assert!(
                sexpr.contains("Error"),
                "expected Error in `{sexpr}` for `{bad}`"
            );
        }

        let r0 = parse_recovering(&glr, "🚀 @", RecoveryOptions { max_errors: 0 });
        assert!(r0.errors.is_empty());
    }

    #[test]
    fn nested_eps_ambiguity_and_multi_pop_continuations() {
        // 1. Nested Eps ambiguity: `b` has two empty derivations reached inside `x = "a" b`.
        let nested_eps = compile(
            r#"
            use std.ws.WHITESPACE
            skip WHITESPACE
            start x = "a" b ;
            b = c | () ;
            c = () ;
            "#,
            EngineKind::Glr,
        );
        let err = parse(&nested_eps, "a").expect_err("nested eps ambiguity must be rejected");
        assert_eq!(err.code, "E_PARSE_AMBIGUOUS");
        assert_eq!(err.rules, vec!["b".to_string()]);
        assert_eq!((err.start, err.end), (1, 1));

        let rep = parse_recovering(&nested_eps, "a", RecoveryOptions::default());
        assert_eq!(rep.errors.len(), 1);
        assert_eq!(rep.errors[0].code, "E_PARSE_AMBIGUOUS");
        assert_eq!(
            format_sexpr(&rep.tree, &nested_eps.hir, &nested_eps.schema),
            "(X \"a\" (B))"
        );

        // 2. Multi-pop epsilon continuation (`c -> a b` with pop_len=2 inside U_0).
        let eps_cont = compile(
            r#"
            use std.ws.WHITESPACE
            skip WHITESPACE
            start s = c "x" ;
            a = () ;
            b = a ;
            c = a b ;
            "#,
            EngineKind::Glr,
        );
        let tree = parse(&eps_cont, "x").expect("unambiguous multi-pop epsilon chain parses");
        assert_eq!(
            format_sexpr(&tree, &eps_cont.hir, &eps_cont.schema),
            "(S (C (A) (B (A))) \"x\")"
        );

        // 3. Dangling else ambiguity vs unambiguous if-else.
        let dangling = compile(
            r#"
            use std.ws.WHITESPACE
            skip WHITESPACE
            start stmt = "if" expr "then" stmt "else" stmt -> IfElse
                       | "if" expr "then" stmt             -> If
                       | "s"                               -> Simple ;
            expr = "e" ;
            "#,
            EngineKind::Glr,
        );
        assert!(parse(&dangling, "if e then s else s").is_ok());
        let d_err = parse(&dangling, "if e then if e then s else s")
            .expect_err("dangling else is ambiguous");
        assert_eq!(d_err.code, "E_PARSE_AMBIGUOUS");
        let d_rep = parse_recovering(
            &dangling,
            "if e then if e then s else s",
            RecoveryOptions::default(),
        );
        assert_eq!(d_rep.errors.len(), 1);
        assert_eq!(d_rep.errors[0].code, "E_PARSE_AMBIGUOUS");
        let d_sexpr = format_sexpr(&d_rep.tree, &dangling.hir, &dangling.schema);
        assert!(d_sexpr.starts_with("(StmtIf"));

        // 4. IELR(1) \ LALR(1) grammar parity.
        let lr1 = compile(
            r#"
            use std.ws.WHITESPACE
            skip WHITESPACE
            start s = "a" a "d" -> Ad
                    | "b" b "d" -> Bd
                    | "a" b "e" -> Ae
                    | "b" a "e" -> Be ;
            a = "c" ;
            b = "c" ;
            "#,
            EngineKind::Glr,
        );
        for input in ["a c d", "b c d", "a c e", "b c e"] {
            assert!(parse(&lr1, input).is_ok(), "failed on {input}");
        }
    }
}
