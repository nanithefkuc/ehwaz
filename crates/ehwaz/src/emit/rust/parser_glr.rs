use std::fmt::Write;

use crate::arena::Idx;
use crate::emit::symbols::{Language, string_literal};
use crate::plan::{
    CompiledGrammar, GLR_ACTION_ACCEPT, GLR_ACTION_ERROR, GLR_ACTION_MULTI,
    GLR_ACTION_PAYLOAD_MASK, GLR_ACTION_REDUCE, GLR_ACTION_SHIFT, GlrPlan,
};
use crate::schema::TreeRecipe;

use super::names::RustNames;

pub(super) fn emit_glr_parser(
    out: &mut String,
    compiled: &CompiledGrammar,
    plan: &GlrPlan,
    names: &RustNames,
) {
    let err_nk = &names.node_kind_variants[0];
    let none_fld = &names.field_none_variant;
    let has_trivia = !compiled.hir.trivia_terms.is_empty();
    let eof_col = plan.num_terminals.saturating_sub(1);

    writeln!(
        out,
        "#[allow(dead_code)]
mod glr_rt {{
    use std::collections::{{BTreeMap, VecDeque}};
    use super::{{FieldId, NodeKind, ParseError, ParseReport, Token, TokenKind, Tree, TreeBuilder}};

    const ACTION_PAYLOAD_MASK: u32 = {GLR_ACTION_PAYLOAD_MASK};
    const ACTION_ERROR: u32 = {GLR_ACTION_ERROR};
    const ACTION_SHIFT: u32 = {GLR_ACTION_SHIFT};
    const ACTION_REDUCE: u32 = {GLR_ACTION_REDUCE};
    const ACTION_ACCEPT: u32 = {GLR_ACTION_ACCEPT};
    const ACTION_MULTI: u32 = {GLR_ACTION_MULTI};

    const NUM_STATES: usize = {};
    const NUM_TERMINALS: usize = {};
    const NUM_NONTERMINALS: usize = {};
    const EOF_COL: u16 = {};",
        plan.num_states, plan.num_terminals, plan.num_nonterminals, eof_col,
    )
    .ok();

    emit_u32_array(out, "ACTION", &plan.action);
    emit_u32_array(out, "GOTO", &plan.goto);

    write!(out, "    const CONFLICT_RANGES: &[(u32, u16)] = &[").ok();
    for (i, &(start, len)) in plan.conflict_ranges.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        write!(out, "({start},{len})").ok();
    }
    writeln!(out, "];").ok();
    emit_u32_array(out, "CONFLICT_ACTIONS", &plan.conflict_actions);

    writeln!(
        out,
        "    #[derive(Clone, Copy)]
    struct Prod {{
        node_kind: u32,
        slots_start: u32,
        slots_len: u16,
    }}"
    )
    .ok();

    let mut flat_slots: Vec<(u16, u32)> = Vec::new();
    write!(out, "    const PRODS: &[Prod] = &[").ok();
    for (i, p) in plan.productions.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        let nk = match p.recipe {
            TreeRecipe::Transparent { .. } => u32::MAX,
            TreeRecipe::Construct { kind, .. } => kind.as_u32(),
        };
        let slots = match &p.recipe {
            TreeRecipe::Transparent { slots } | TreeRecipe::Construct { slots, .. } => slots,
        };
        let s_start = flat_slots.len() as u32;
        let s_len = slots.len() as u16;
        for sr in slots {
            flat_slots.push((sr.slot, sr.field.as_u32()));
        }
        write!(
            out,
            "Prod {{ node_kind: {nk}, slots_start: {s_start}, slots_len: {s_len} }}"
        )
        .ok();
    }
    writeln!(out, "];").ok();

    write!(out, "    const SLOTS: &[(u16, u32)] = &[").ok();
    for (i, &(slot, field_raw)) in flat_slots.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        write!(out, "({slot},{field_raw})").ok();
    }
    writeln!(out, "];").ok();

    writeln!(
        out,
        "    #[derive(Clone, Copy)]
    struct RnReduction {{
        prod_id: u32,
        lhs: u32,
        pop_len: u16,
        eps_tail_start: u32,
        eps_tail_len: u16,
    }}"
    )
    .ok();

    write!(out, "    const RN_REDUCTIONS: &[RnReduction] = &[").ok();
    for (i, rn) in plan.rn_reductions.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        write!(
            out,
            "RnReduction {{ prod_id: {}, lhs: {}, pop_len: {}, eps_tail_start: {}, eps_tail_len: {} }}",
            rn.prod_id, rn.lhs, rn.pop_len, rn.eps_tail_start, rn.eps_tail_len
        )
        .ok();
    }
    writeln!(out, "];").ok();
    emit_u32_array(out, "EPS_TAIL_POOL", &plan.eps_tail_pool);
    emit_u32_array(out, "NT_TO_EPS", &plan.nt_to_eps);

    writeln!(
        out,
        "    #[derive(Clone, Copy)]
    struct EpsNode {{
        nt: u32,
        families_start: u32,
        families_len: u16,
    }}

    #[derive(Clone, Copy)]
    struct EpsFamily {{
        prod_id: u32,
        children_start: u32,
        children_len: u16,
    }}"
    )
    .ok();

    write!(out, "    const EPS_NODES: &[EpsNode] = &[").ok();
    for (i, en) in plan.eps_nodes.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        write!(
            out,
            "EpsNode {{ nt: {}, families_start: {}, families_len: {} }}",
            en.nt, en.families_start, en.families_len
        )
        .ok();
    }
    writeln!(out, "];").ok();

    write!(out, "    const EPS_FAMILIES: &[EpsFamily] = &[").ok();
    for (i, ef) in plan.eps_families.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        write!(
            out,
            "EpsFamily {{ prod_id: {}, children_start: {}, children_len: {} }}",
            ef.prod_id, ef.children_start, ef.children_len
        )
        .ok();
    }
    writeln!(out, "];").ok();
    emit_u32_array(out, "EPS_CHILD_POOL", &plan.eps_child_pool);

    write!(out, "    const RULE_NAMES: &[&str] = &[").ok();
    for (i, rule) in compiled.hir.rules.values().iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        out.push_str(&string_literal(Language::Rust, &rule.name));
    }
    writeln!(out, "];").ok();

    write!(out, "    const NT_NAMES: &[&str] = &[").ok();
    for (i, name) in plan.nt_names.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        out.push_str(&string_literal(Language::Rust, name));
    }
    writeln!(out, "];").ok();

    let nt_rules: Vec<u32> = plan
        .nt_rules
        .iter()
        .map(|opt| opt.map_or(u32::MAX, Idx::as_u32))
        .collect();
    emit_u32_array(out, "NT_RULES", &nt_rules);

    let mut ctx_start = Vec::with_capacity(plan.state_contexts.len());
    let mut ctx_len = Vec::with_capacity(plan.state_contexts.len());
    let mut ctx_rules = Vec::new();
    for rules in &plan.state_contexts {
        ctx_start.push(ctx_rules.len() as u32);
        ctx_len.push(rules.len() as u32);
        for &rid in rules {
            ctx_rules.push(rid.as_u32());
        }
    }
    emit_u32_array(out, "STATE_CTX_START", &ctx_start);
    emit_u32_array(out, "STATE_CTX_LEN", &ctx_len);
    emit_u32_array(out, "STATE_CTX_RULES", &ctx_rules);

    writeln!(
        out,
        "    #[inline(always)]
    fn action_raw(state: u32, col: u16) -> u32 {{
        let c = col as usize;
        if c >= NUM_TERMINALS {{
            return ACTION_ERROR;
        }}
        let idx = state as usize * NUM_TERMINALS + c;
        ACTION.get(idx).copied().unwrap_or(ACTION_ERROR)
    }}

    #[inline(always)]
    fn goto(state: u32, nt: u32) -> Option<u32> {{
        let n = nt as usize;
        if n >= NUM_NONTERMINALS {{
            return None;
        }}
        let idx = state as usize * NUM_NONTERMINALS + n;
        match GOTO.get(idx).copied() {{
            Some(v) if v != u32::MAX => Some(v),
            _ => None,
        }}
    }}

    #[inline(always)]
    fn conflict_slice(range_idx: u32) -> &'static [u32] {{
        let Some(&(start, len)) = CONFLICT_RANGES.get(range_idx as usize) else {{
            return &[];
        }};
        let s = start as usize;
        let e = s.saturating_add(len as usize).min(CONFLICT_ACTIONS.len());
        if s >= e {{
            &[]
        }} else {{
            &CONFLICT_ACTIONS[s..e]
        }}
    }}

    #[derive(Clone, Copy)]
    struct GssEdge {{
        to: u32,
        sppf: u32,
    }}

    struct GssNode {{
        state: u32,
        pos: usize,
        edges: Vec<GssEdge>,
    }}

    #[derive(Clone, PartialEq, Eq)]
    struct SppfFamily {{
        prod_id: u32,
        children: Vec<u32>,
    }}

    enum SppfNode {{
        Token {{
            tok_idx: u32,
        }},
        Eps {{
            eps_id: u32,
            pos: usize,
        }},
        NonTerm {{
            nt: u32,
            left: usize,
            right: usize,
            families: Vec<SppfFamily>,
        }},
    }}

    struct ReductionTask {{
        rn_id: u32,
        node: u32,
        rem: u16,
        prefix: Vec<u32>,
    }}

    #[derive(Clone, PartialEq, Eq)]
    struct Continuation {{
        rn_id: u32,
        rem: u16,
        prefix: Vec<u32>,
    }}

    struct GlrEngine {{
        gss: Vec<GssNode>,
        sppf: Vec<SppfNode>,
        frontier: Vec<u32>,
        state_to_gss: Vec<u32>,
        cur_eps: Vec<u32>,
        cur_nt_sppf: BTreeMap<(u32, usize), u32>,
        continuations: BTreeMap<u32, Vec<Continuation>>,
        reduction_queue: VecDeque<ReductionTask>,
        shift_queue: Vec<(u32, u32)>,
        accepted_sppf: Option<u32>,
    }}

    impl GlrEngine {{
        fn new() -> Self {{
            let gss = vec![GssNode {{
                state: 0,
                pos: 0,
                edges: Vec::new(),
            }}];
            let mut state_to_gss = vec![u32::MAX; NUM_STATES];
            if !state_to_gss.is_empty() {{
                state_to_gss[0] = 0;
            }}
            Self {{
                gss,
                sppf: Vec::new(),
                frontier: vec![0],
                state_to_gss,
                cur_eps: vec![u32::MAX; EPS_NODES.len()],
                cur_nt_sppf: BTreeMap::new(),
                continuations: BTreeMap::new(),
                reduction_queue: VecDeque::new(),
                shift_queue: Vec::new(),
                accepted_sppf: None,
            }}
        }}

        fn reset_step_caches(&mut self) {{
            self.cur_eps.fill(u32::MAX);
            self.cur_nt_sppf.clear();
            self.continuations.clear();
        }}

        fn intern_eps(&mut self, eps_id: u32, pos: usize) -> u32 {{
            let existing = self.cur_eps[eps_id as usize];
            if existing != u32::MAX {{
                return existing;
            }}
            let id = self.sppf.len() as u32;
            self.sppf.push(SppfNode::Eps {{ eps_id, pos }});
            self.cur_eps[eps_id as usize] = id;
            id
        }}

        fn intern_nonterm_add_family(
            &mut self,
            nt: u32,
            left: usize,
            right: usize,
            prod_id: u32,
            children: Vec<u32>,
        ) -> u32 {{
            let id = if let Some(&existing) = self.cur_nt_sppf.get(&(nt, left)) {{
                existing
            }} else {{
                let new_id = self.sppf.len() as u32;
                self.sppf.push(SppfNode::NonTerm {{
                    nt,
                    left,
                    right,
                    families: Vec::new(),
                }});
                self.cur_nt_sppf.insert((nt, left), new_id);
                new_id
            }};
            if let SppfNode::NonTerm {{ families, .. }} = &mut self.sppf[id as usize] {{
                if !families
                    .iter()
                    .any(|f| f.prod_id == prod_id && f.children == children)
                {{
                    families.push(SppfFamily {{ prod_id, children }});
                }}
            }}
            id
        }}

        fn alloc_token(&mut self, tok_idx: u32) -> u32 {{
            let id = self.sppf.len() as u32;
            self.sppf.push(SppfNode::Token {{ tok_idx }});
            id
        }}

        fn seed_node_all_edges(&mut self, w: u32, cur_col: u16) {{
            let state = self.gss[w as usize].state;
            let edge_count = self.gss[w as usize].edges.len();
            let raw = action_raw(state, cur_col);
            let tag = raw & !ACTION_PAYLOAD_MASK;
            let payload = raw & ACTION_PAYLOAD_MASK;
            match tag {{
                ACTION_ACCEPT => {{
                    if self.accepted_sppf.is_none() {{
                        if let Some(edge) = self.gss[w as usize].edges.first() {{
                            self.accepted_sppf = Some(edge.sppf);
                        }}
                    }}
                }}
                ACTION_REDUCE => {{
                    self.enqueue_node_reduction(w, payload, edge_count);
                }}
                ACTION_MULTI => {{
                    for &sub_raw in conflict_slice(payload) {{
                        let sub_tag = sub_raw & !ACTION_PAYLOAD_MASK;
                        let sub_payload = sub_raw & ACTION_PAYLOAD_MASK;
                        match sub_tag {{
                            ACTION_ACCEPT => {{
                                if self.accepted_sppf.is_none() {{
                                    if let Some(edge) = self.gss[w as usize].edges.first() {{
                                        self.accepted_sppf = Some(edge.sppf);
                                    }}
                                }}
                            }}
                            ACTION_REDUCE => {{
                                self.enqueue_node_reduction(w, sub_payload, edge_count);
                            }}
                            _ => {{}}
                        }}
                    }}
                }}
                _ => {{}}
            }}
        }}

        fn enqueue_node_reduction(&mut self, w: u32, rn_id: u32, edge_count: usize) {{
            let pop_len = RN_REDUCTIONS[rn_id as usize].pop_len;
            if pop_len == 0 {{
                self.reduction_queue.push_back(ReductionTask {{
                    rn_id,
                    node: w,
                    rem: 0,
                    prefix: Vec::new(),
                }});
            }} else {{
                for i in 0..edge_count {{
                    let edge = self.gss[w as usize].edges[i];
                    self.reduction_queue.push_back(ReductionTask {{
                        rn_id,
                        node: edge.to,
                        rem: pop_len - 1,
                        prefix: vec![edge.sppf],
                    }});
                }}
            }}
        }}

        fn seed_new_edge(&mut self, w: u32, base: u32, sppf: u32, cur_col: u16) {{
            let state = self.gss[w as usize].state;
            let raw = action_raw(state, cur_col);
            let tag = raw & !ACTION_PAYLOAD_MASK;
            let payload = raw & ACTION_PAYLOAD_MASK;
            match tag {{
                ACTION_ACCEPT => {{
                    if self.accepted_sppf.is_none() {{
                        self.accepted_sppf = Some(sppf);
                    }}
                }}
                ACTION_REDUCE => {{
                    let pop_len = RN_REDUCTIONS[payload as usize].pop_len;
                    if pop_len > 0 {{
                        self.reduction_queue.push_back(ReductionTask {{
                            rn_id: payload,
                            node: base,
                            rem: pop_len - 1,
                            prefix: vec![sppf],
                        }});
                    }}
                }}
                ACTION_MULTI => {{
                    for &sub_raw in conflict_slice(payload) {{
                        let sub_tag = sub_raw & !ACTION_PAYLOAD_MASK;
                        let sub_payload = sub_raw & ACTION_PAYLOAD_MASK;
                        match sub_tag {{
                            ACTION_ACCEPT => {{
                                if self.accepted_sppf.is_none() {{
                                    self.accepted_sppf = Some(sppf);
                                }}
                            }}
                            ACTION_REDUCE => {{
                                let pop_len = RN_REDUCTIONS[sub_payload as usize].pop_len;
                                if pop_len > 0 {{
                                    self.reduction_queue.push_back(ReductionTask {{
                                        rn_id: sub_payload,
                                        node: base,
                                        rem: pop_len - 1,
                                        prefix: vec![sppf],
                                    }});
                                }}
                            }}
                            _ => {{}}
                        }}
                    }}
                }}
                _ => {{}}
            }}

            if let Some(conts) = self.continuations.get(&w) {{
                for cont in conts {{
                    let mut next_prefix = cont.prefix.clone();
                    next_prefix.push(sppf);
                    self.reduction_queue.push_back(ReductionTask {{
                        rn_id: cont.rn_id,
                        node: base,
                        rem: cont.rem - 1,
                        prefix: next_prefix,
                    }});
                }}
            }}
        }}

        fn process_reductions(&mut self, cur_step: usize, cur_col: u16) {{
            while let Some(task) = self.reduction_queue.pop_front() {{
                if task.rem == 0 {{
                    let rn = RN_REDUCTIONS[task.rn_id as usize];
                    let tail_start = rn.eps_tail_start as usize;
                    let tail_end = tail_start + rn.eps_tail_len as usize;
                    let base = task.node;

                    let mut children =
                        Vec::with_capacity(task.prefix.len() + (tail_end - tail_start));
                    children.extend(task.prefix.iter().rev().copied());
                    for idx in tail_start..tail_end {{
                        let eps_id = EPS_TAIL_POOL[idx];
                        children.push(self.intern_eps(eps_id, cur_step));
                    }}

                    let left = if rn.pop_len == 0 {{
                        cur_step
                    }} else {{
                        self.gss[base as usize].pos
                    }};
                    let right = cur_step;
                    let all_eps_here = children.iter().all(|&cid| match self.sppf[cid as usize] {{
                        SppfNode::Eps {{ pos, .. }} => pos == cur_step,
                        _ => false,
                    }});

                    let sppf_id = if left == right || all_eps_here {{
                        let eps_id = NT_TO_EPS[rn.lhs as usize];
                        self.intern_eps(eps_id, cur_step)
                    }} else {{
                        self.intern_nonterm_add_family(rn.lhs, left, right, rn.prod_id, children)
                    }};

                    let base_state = self.gss[base as usize].state;
                    let Some(goto_state) = goto(base_state, rn.lhs) else {{
                        continue;
                    }};

                    let existing_w = self.state_to_gss[goto_state as usize];
                    if existing_w == u32::MAX {{
                        let w = self.gss.len() as u32;
                        self.gss.push(GssNode {{
                            state: goto_state,
                            pos: cur_step,
                            edges: vec![GssEdge {{
                                to: base,
                                sppf: sppf_id,
                            }}],
                        }});
                        self.state_to_gss[goto_state as usize] = w;
                        self.frontier.push(w);
                        self.seed_node_all_edges(w, cur_col);
                    }} else if add_edge_if_absent(&mut self.gss, existing_w, base, sppf_id) {{
                        self.seed_new_edge(existing_w, base, sppf_id, cur_col);
                    }}
                }} else {{
                    let curr = task.node;
                    if self.gss[curr as usize].pos == cur_step {{
                        let cont = Continuation {{
                            rn_id: task.rn_id,
                            rem: task.rem,
                            prefix: task.prefix.clone(),
                        }};
                        let list = self.continuations.entry(curr).or_default();
                        if list.contains(&cont) {{
                            continue;
                        }}
                        list.push(cont);
                    }}

                    let edge_count = self.gss[curr as usize].edges.len();
                    for i in 0..edge_count {{
                        let edge = self.gss[curr as usize].edges[i];
                        let mut next_prefix = task.prefix.clone();
                        next_prefix.push(edge.sppf);
                        self.reduction_queue.push_back(ReductionTask {{
                            rn_id: task.rn_id,
                            node: edge.to,
                            rem: task.rem - 1,
                            prefix: next_prefix,
                        }});
                    }}
                }}
            }}
        }}

        fn collect_shifts(&mut self, cur_col: u16) {{
            self.shift_queue.clear();
            for &w in &self.frontier {{
                let state = self.gss[w as usize].state;
                let raw = action_raw(state, cur_col);
                let tag = raw & !ACTION_PAYLOAD_MASK;
                let payload = raw & ACTION_PAYLOAD_MASK;
                match tag {{
                    ACTION_SHIFT => {{
                        self.shift_queue.push((w, payload));
                    }}
                    ACTION_MULTI => {{
                        for &sub_raw in conflict_slice(payload) {{
                            if (sub_raw & !ACTION_PAYLOAD_MASK) == ACTION_SHIFT {{
                                self.shift_queue.push((w, sub_raw & ACTION_PAYLOAD_MASK));
                            }}
                        }}
                    }}
                    _ => {{}}
                }}
            }}
        }}

        fn perform_shifts(&mut self, cur_step: usize, tok_idx: u32, next_col: u16) {{
            let tok_sppf = self.alloc_token(tok_idx);
            for &w in &self.frontier {{
                let st = self.gss[w as usize].state as usize;
                self.state_to_gss[st] = u32::MAX;
            }}
            let next_step = cur_step + 1;
            let mut next_frontier = Vec::new();
            for i in 0..self.shift_queue.len() {{
                let (from_gss, target_state) = self.shift_queue[i];
                let existing = self.state_to_gss[target_state as usize];
                if existing == u32::MAX {{
                    let nid = self.gss.len() as u32;
                    self.gss.push(GssNode {{
                        state: target_state,
                        pos: next_step,
                        edges: vec![GssEdge {{
                            to: from_gss,
                            sppf: tok_sppf,
                        }}],
                    }});
                    self.state_to_gss[target_state as usize] = nid;
                    next_frontier.push(nid);
                }} else {{
                    add_edge_if_absent(&mut self.gss, existing, from_gss, tok_sppf);
                }}
            }}
            self.frontier = next_frontier;
            self.reset_step_caches();
            for i in 0..self.frontier.len() {{
                let w = self.frontier[i];
                self.seed_node_all_edges(w, next_col);
            }}
        }}

        fn reseed_for_recovery(&mut self, cur_col: u16) {{
            for &w in &self.frontier {{
                let st = self.gss[w as usize].state as usize;
                self.state_to_gss[st] = u32::MAX;
            }}
            self.reset_step_caches();
            self.reduction_queue.clear();
            self.accepted_sppf = None;
            for i in 0..self.frontier.len() {{
                let w = self.frontier[i];
                self.seed_node_all_edges(w, cur_col);
            }}
        }}
    }}

    fn add_edge_if_absent(gss: &mut [GssNode], from: u32, to: u32, sppf: u32) -> bool {{
        let edges = &mut gss[from as usize].edges;
        if edges.iter().any(|e| e.to == to) {{
            return false;
        }}
        edges.push(GssEdge {{ to, sppf }});
        true
    }}

    #[cold]
    #[inline(never)]
    fn make_unexpected_error(
        source: &str,
        tokens: &[Token],
        non_trivia: &[u32],
        pos: usize,
        gss: &[GssNode],
        frontier: &[u32],
    ) -> ParseError {{
        let (start, end, found_disp) = if let Some(&tok_idx) = non_trivia.get(pos) {{
            if let Some(tok) = tokens.get(tok_idx as usize) {{
                (tok.start, tok.end, tok.kind.display())
            }} else {{
                let eof = source.len() as u32;
                (eof, eof, \"<EOF>\")
            }}
        }} else {{
            let eof = source.len() as u32;
            (eof, eof, \"<EOF>\")
        }};

        let mut seen_cols = vec![false; NUM_TERMINALS];
        let mut expected_cols = Vec::new();
        let mut seen_rules = vec![false; RULE_NAMES.len()];
        let mut rules = Vec::new();

        for &w in frontier {{
            let state = gss[w as usize].state;
            let row_start = state as usize * NUM_TERMINALS;
            let row_end = row_start + NUM_TERMINALS;
            if let Some(row) = ACTION.get(row_start..row_end) {{
                for (col, &raw) in row.iter().enumerate() {{
                    if (raw & !ACTION_PAYLOAD_MASK) != ACTION_ERROR && !seen_cols[col] {{
                        seen_cols[col] = true;
                        expected_cols.push(col as u16);
                    }}
                }}
            }}
            if let (Some(&c_start), Some(&c_len)) = (
                STATE_CTX_START.get(state as usize),
                STATE_CTX_LEN.get(state as usize),
            ) {{
                let s = c_start as usize;
                let e = s.saturating_add(c_len as usize).min(STATE_CTX_RULES.len());
                if s < e {{
                    for &rid in &STATE_CTX_RULES[s..e] {{
                        let r = rid as usize;
                        if r < seen_rules.len() && !seen_rules[r] {{
                            seen_rules[r] = true;
                            rules.push(RULE_NAMES[r].to_string());
                        }}
                    }}
                }}
            }}
        }}

        expected_cols.sort_unstable();
        let expected = expected_cols
            .into_iter()
            .map(|col| {{
                TokenKind::from_u16(col)
                    .map_or(\"<EOF>\", TokenKind::display)
                    .to_string()
            }})
            .collect();

        ParseError {{
            code: \"E_PARSE_UNEXPECTED\",
            message: format!(\"unexpected {{found_disp}}\"),
            start,
            end,
            found: Some(found_disp.to_string()),
            expected,
            rules,
        }}
    }}

    #[cold]
    #[inline(never)]
    fn make_ambiguous_error(
        source: &str,
        tokens: &[Token],
        non_trivia: &[u32],
        nt: u32,
        left: usize,
        right: usize,
    ) -> ParseError {{
        let (start, end) = if left < right {{
            let s = non_trivia
                .get(left)
                .and_then(|&ti| tokens.get(ti as usize))
                .map_or(source.len() as u32, |t| t.start);
            let e = non_trivia
                .get(right - 1)
                .and_then(|&ti| tokens.get(ti as usize))
                .map_or(s, |t| t.end);
            (s, e.max(s))
        }} else {{
            let pos_byte = non_trivia
                .get(left)
                .and_then(|&ti| tokens.get(ti as usize))
                .map_or(source.len() as u32, |t| t.start);
            (pos_byte, pos_byte)
        }};

        let found = if start < end {{
            let s = (start as usize).min(source.len());
            let e = (end as usize).clamp(s, source.len());
            source.get(s..e).map(str::to_string)
        }} else {{
            None
        }};

        let rule_name = NT_RULES
            .get(nt as usize)
            .copied()
            .and_then(|rid| {{
                if rid == u32::MAX {{
                    None
                }} else {{
                    RULE_NAMES.get(rid as usize).copied()
                }}
            }})
            .or_else(|| NT_NAMES.get(nt as usize).copied())
            .unwrap_or(\"unknown\")
            .to_string();

        ParseError {{
            code: \"E_PARSE_AMBIGUOUS\",
            message: format!(\"ambiguous derivation for rule `{{rule_name}}`\"),
            start,
            end,
            found,
            expected: Vec::new(),
            rules: vec![rule_name],
        }}
    }}

    fn find_ambiguity(
        source: &str,
        tokens: &[Token],
        non_trivia: &[u32],
        sppf: &[SppfNode],
        root_sppf: u32,
    ) -> Option<ParseError> {{
        let mut visited = vec![false; sppf.len()];
        let mut visiting = vec![false; sppf.len()];
        let mut visited_eps = vec![false; EPS_NODES.len()];
        find_ambiguity_sppf(
            root_sppf,
            source,
            tokens,
            non_trivia,
            sppf,
            &mut visited,
            &mut visiting,
            &mut visited_eps,
        )
    }}

    fn find_ambiguity_sppf(
        sppf_id: u32,
        source: &str,
        tokens: &[Token],
        non_trivia: &[u32],
        sppf: &[SppfNode],
        visited: &mut [bool],
        visiting: &mut [bool],
        visited_eps: &mut [bool],
    ) -> Option<ParseError> {{
        let idx = sppf_id as usize;
        if visiting[idx] {{
            if let SppfNode::NonTerm {{ nt, left, right, .. }} = &sppf[idx] {{
                return Some(make_ambiguous_error(
                    source, tokens, non_trivia, *nt, *left, *right,
                ));
            }}
            return None;
        }}
        if visited[idx] {{
            return None;
        }}
        visiting[idx] = true;

        match &sppf[idx] {{
            SppfNode::Token {{ .. }} => {{}}
            SppfNode::Eps {{ eps_id, pos }} => {{
                if let Some(err) =
                    find_ambiguity_eps(*eps_id, *pos, source, tokens, non_trivia, visited_eps)
                {{
                    return Some(err);
                }}
            }}
            SppfNode::NonTerm {{
                nt,
                left,
                right,
                families,
            }} => {{
                if families.len() > 1 {{
                    return Some(make_ambiguous_error(
                        source, tokens, non_trivia, *nt, *left, *right,
                    ));
                }}
                if let Some(fam) = families.first() {{
                    for &child in &fam.children {{
                        if let Some(err) = find_ambiguity_sppf(
                            child,
                            source,
                            tokens,
                            non_trivia,
                            sppf,
                            visited,
                            visiting,
                            visited_eps,
                        ) {{
                            return Some(err);
                        }}
                    }}
                }}
            }}
        }}

        visiting[idx] = false;
        visited[idx] = true;
        None
    }}

    fn find_ambiguity_eps(
        eps_id: u32,
        pos: usize,
        source: &str,
        tokens: &[Token],
        non_trivia: &[u32],
        visited_eps: &mut [bool],
    ) -> Option<ParseError> {{
        let idx = eps_id as usize;
        let node = EPS_NODES[idx];
        if node.families_len > 1 {{
            return Some(make_ambiguous_error(
                source, tokens, non_trivia, node.nt, pos, pos,
            ));
        }}
        if visited_eps[idx] {{
            return None;
        }}
        visited_eps[idx] = true;
        if node.families_len == 1 {{
            let fam = EPS_FAMILIES[node.families_start as usize];
            let start = fam.children_start as usize;
            let end = start + fam.children_len as usize;
            for &child_eps in &EPS_CHILD_POOL[start..end] {{
                if let Some(err) = find_ambiguity_eps(
                    child_eps,
                    pos,
                    source,
                    tokens,
                    non_trivia,
                    visited_eps,
                ) {{
                    return Some(err);
                }}
            }}
        }}
        None
    }}

    fn compute_best_families(sppf: &[SppfNode]) -> Vec<Option<(u32, usize)>> {{
        let mut best: Vec<Option<(u32, usize)>> = vec![None; sppf.len()];
        for (id, node) in sppf.iter().enumerate() {{
            if matches!(node, SppfNode::Token {{ .. }} | SppfNode::Eps {{ .. }}) {{
                best[id] = Some((1, 0));
            }}
        }}

        loop {{
            let mut changed = false;
            for (id, node) in sppf.iter().enumerate() {{
                let SppfNode::NonTerm {{ families, .. }} = node else {{
                    continue;
                }};
                for (fam_idx, fam) in families.iter().enumerate() {{
                    let mut max_child_h = 0u32;
                    let mut all_ready = true;
                    for &c in &fam.children {{
                        if let Some((ch, _)) = best[c as usize] {{
                            max_child_h = max_child_h.max(ch);
                        }} else {{
                            all_ready = false;
                            break;
                        }}
                    }}
                    if !all_ready {{
                        continue;
                    }}
                    let cand_h = max_child_h.saturating_add(1);
                    let is_better = match best[id] {{
                        None => true,
                        Some((cur_h, cur_fam)) => {{
                            cand_h < cur_h
                                || (cand_h == cur_h && fam.prod_id < families[cur_fam].prod_id)
                        }}
                    }};
                    if is_better {{
                        best[id] = Some((cand_h, fam_idx));
                        changed = true;
                    }}
                }}
            }}
            if !changed {{
                break;
            }}
        }}

        best
    }}

    fn collect_partial_derivations(gss: &[GssNode], frontier: &[u32]) -> Vec<u32> {{
        let Some(&best_w) = frontier
            .iter()
            .max_by_key(|&&w| (gss[w as usize].pos, gss[w as usize].edges.len(), w))
        else {{
            return Vec::new();
        }};
        if best_w == 0 {{
            return Vec::new();
        }}

        let mut seen = vec![false; gss.len()];
        let mut next_towards_w: Vec<Option<(u32, u32)>> = vec![None; gss.len()];
        let mut q = VecDeque::new();
        seen[best_w as usize] = true;
        q.push_back(best_w);

        let mut reached_zero = false;
        while let Some(u) = q.pop_front() {{
            if u == 0 {{
                reached_zero = true;
                break;
            }}
            for edge in &gss[u as usize].edges {{
                let v = edge.to;
                if !seen[v as usize] {{
                    seen[v as usize] = true;
                    next_towards_w[v as usize] = Some((u, edge.sppf));
                    q.push_back(v);
                }}
            }}
        }}

        if !reached_zero {{
            return Vec::new();
        }}

        let mut sppfs = Vec::new();
        let mut cur = 0u32;
        while cur != best_w {{
            let Some((next, sppf_id)) = next_towards_w[cur as usize] else {{
                break;
            }};
            sppfs.push(sppf_id);
            cur = next;
        }}
        sppfs
    }}

    fn materialize_sppf(
        sppf_id: u32,
        sppf: &[SppfNode],
        best_fam: Option<&[Option<(u32, usize)>]>,
        builder: &mut TreeBuilder<'_>,
    ) {{
        match &sppf[sppf_id as usize] {{
            SppfNode::Token {{ tok_idx }} => {{
                builder.push_token(*tok_idx, FieldId::{none_fld});
            }}
            SppfNode::Eps {{ eps_id, .. }} => {{
                materialize_eps(*eps_id, builder);
            }}
            SppfNode::NonTerm {{ families, .. }} => {{
                let fam_idx = match best_fam {{
                    Some(best) => match best[sppf_id as usize] {{
                        Some((_, idx)) => idx,
                        None => return,
                    }},
                    None => 0,
                }};
                let Some(fam) = families.get(fam_idx) else {{
                    return;
                }};
                let prod = PRODS[fam.prod_id as usize];
                let lhs_mark = builder.mark();
                let mut slot_marks = Vec::with_capacity(fam.children.len());
                for &child in &fam.children {{
                    slot_marks.push(builder.mark());
                    materialize_sppf(child, sppf, best_fam, builder);
                }}
                apply_prod_recipe(prod, lhs_mark, &slot_marks, builder);
            }}
        }}
    }}

    fn materialize_eps(eps_id: u32, builder: &mut TreeBuilder<'_>) {{
        let node = EPS_NODES[eps_id as usize];
        if node.families_len == 0 {{
            return;
        }}
        let fam = EPS_FAMILIES[node.families_start as usize];
        let prod = PRODS[fam.prod_id as usize];
        let lhs_mark = builder.mark();
        let start = fam.children_start as usize;
        let end = start + fam.children_len as usize;
        let children = &EPS_CHILD_POOL[start..end];
        let mut slot_marks = Vec::with_capacity(children.len());
        for &child_eps in children {{
            slot_marks.push(builder.mark());
            materialize_eps(child_eps, builder);
        }}
        apply_prod_recipe(prod, lhs_mark, &slot_marks, builder);
    }}

    fn apply_prod_recipe(
        prod: Prod,
        lhs_mark: u32,
        slot_marks: &[u32],
        builder: &mut TreeBuilder<'_>,
    ) {{
        if prod.slots_len > 0 {{
            let s_start = prod.slots_start as usize;
            let s_end = s_start + prod.slots_len as usize;
            let rhs_len = slot_marks.len();
            for &(slot_u16, field_raw) in &SLOTS[s_start..s_end] {{
                let slot_i = slot_u16 as usize;
                let start = if slot_i < rhs_len {{
                    slot_marks[slot_i]
                }} else {{
                    builder.pending_len() as u32
                }};
                let end = if slot_i + 1 < rhs_len {{
                    slot_marks[slot_i + 1]
                }} else {{
                    builder.pending_len() as u32
                }};
                builder.tag_range(start, end, FieldId::from_u32(field_raw));
            }}
        }}
        if prod.node_kind != u32::MAX {{
            builder.wrap(lhs_mark, NodeKind::from_u32(prod.node_kind));
        }}
    }}

    #[inline]
    fn col_at(tokens: &[Token], non_trivia: &[u32], pos: usize) -> u16 {{
        non_trivia
            .get(pos)
            .and_then(|&ti| tokens.get(ti as usize))
            .map_or(EOF_COL, |t| t.kind.as_u16())
    }}

    pub(super) fn parse_tokens<'src>(
        source: &'src str,
        tokens: Vec<Token>,
        trivia_mask: Vec<bool>,
        non_trivia: &[u32],
    ) -> Result<Tree<'src>, ParseError> {{
        let mut engine = GlrEngine::new();
        let mut pos = 0usize;
        let mut cur_col = col_at(&tokens, non_trivia, 0);
        engine.seed_node_all_edges(0, cur_col);

        loop {{
            engine.process_reductions(pos, cur_col);
            if pos >= non_trivia.len() {{
                break;
            }}

            engine.collect_shifts(cur_col);
            if engine.shift_queue.is_empty() {{
                return Err(make_unexpected_error(
                    source,
                    &tokens,
                    non_trivia,
                    pos,
                    &engine.gss,
                    &engine.frontier,
                ));
            }}

            let tok_idx = non_trivia[pos];
            let next_col = col_at(&tokens, non_trivia, pos + 1);
            engine.perform_shifts(pos, tok_idx, next_col);
            pos += 1;
            cur_col = next_col;
        }}

        if let Some(root_sppf) = engine.accepted_sppf {{
            if let Some(err) = find_ambiguity(source, &tokens, non_trivia, &engine.sppf, root_sppf)
            {{
                return Err(err);
            }}
            let mut builder = TreeBuilder::new(source, tokens, trivia_mask);
            materialize_sppf(root_sppf, &engine.sppf, None, &mut builder);
            return Ok(builder.finish_top());
        }}

        Err(make_unexpected_error(
            source,
            &tokens,
            non_trivia,
            pos,
            &engine.gss,
            &engine.frontier,
        ))
    }}

    pub(super) fn parse_tokens_recovering<'src>(
        source: &'src str,
        tokens: Vec<Token>,
        trivia_mask: Vec<bool>,
        non_trivia: &[u32],
        mut errors: Vec<ParseError>,
        max_errors: usize,
    ) -> ParseReport<'src> {{
        let mut engine = GlrEngine::new();
        let mut pos = 0usize;
        let mut cur_col = col_at(&tokens, non_trivia, 0);
        let mut skipped_tokens: Vec<u32> = Vec::new();
        engine.seed_node_all_edges(0, cur_col);

        loop {{
            engine.process_reductions(pos, cur_col);
            if pos >= non_trivia.len() {{
                break;
            }}

            engine.collect_shifts(cur_col);
            if engine.shift_queue.is_empty() {{
                if errors.len() >= max_errors {{
                    break;
                }}
                errors.push(make_unexpected_error(
                    source,
                    &tokens,
                    non_trivia,
                    pos,
                    &engine.gss,
                    &engine.frontier,
                ));
                skipped_tokens.push(non_trivia[pos]);
                pos += 1;
                cur_col = col_at(&tokens, non_trivia, pos);
                engine.reseed_for_recovery(cur_col);
                continue;
            }}

            let tok_idx = non_trivia[pos];
            let next_col = col_at(&tokens, non_trivia, pos + 1);
            engine.perform_shifts(pos, tok_idx, next_col);
            pos += 1;
            cur_col = next_col;
        }}

        if pos >= non_trivia.len() {{
            if let Some(root_sppf) = engine.accepted_sppf {{
                if let Some(err) =
                    find_ambiguity(source, &tokens, non_trivia, &engine.sppf, root_sppf)
                {{
                    if errors.len() < max_errors {{
                        errors.push(err);
                    }}
                }}
                let best_fam = compute_best_families(&engine.sppf);
                let mut builder = TreeBuilder::new(source, tokens, trivia_mask);
                for &tok_idx in &skipped_tokens {{
                    let m = builder.mark();
                    builder.push_token(tok_idx, FieldId::{none_fld});
                    builder.wrap(m, NodeKind::{err_nk});
                }}
                materialize_sppf(root_sppf, &engine.sppf, Some(&best_fam), &mut builder);
                return ParseReport {{
                    tree: builder.finish_top(),
                    errors,
                }};
            }}
        }}

        if errors.len() < max_errors {{
            errors.push(make_unexpected_error(
                source,
                &tokens,
                non_trivia,
                pos,
                &engine.gss,
                &engine.frontier,
            ));
        }}

        let best_fam = compute_best_families(&engine.sppf);
        let mut builder = TreeBuilder::new(source, tokens, trivia_mask);
        for sppf_id in collect_partial_derivations(&engine.gss, &engine.frontier) {{
            materialize_sppf(sppf_id, &engine.sppf, Some(&best_fam), &mut builder);
        }}
        for &tok_idx in &skipped_tokens {{
            let m = builder.mark();
            builder.push_token(tok_idx, FieldId::{none_fld});
            builder.wrap(m, NodeKind::{err_nk});
        }}
        if pos < non_trivia.len() {{
            let err_mark = builder.mark();
            while pos < non_trivia.len() {{
                builder.push_token(non_trivia[pos], FieldId::{none_fld});
                pos += 1;
            }}
            builder.wrap(err_mark, NodeKind::{err_nk});
        }}
        builder.wrap(0, NodeKind::{err_nk});
        ParseReport {{
            tree: builder.finish_top(),
            errors,
        }}
    }}
}}"
    )
    .ok();

    let init_nt = if has_trivia {
        "    let mut non_trivia = Vec::with_capacity(tokens.len());
    for (i, &is_t) in trivia_mask.iter().enumerate() {
        if !is_t {
            non_trivia.push(i as u32);
        }
    }"
    } else {
        "    let non_trivia: Vec<u32> = (0..tokens.len() as u32).collect();"
    };

    writeln!(
        out,
        "#[allow(dead_code)]
pub fn parse<'src>(source: &'src str) -> Result<Parsed<'src>, ParseError> {{
    let (tokens, trivia_mask) = Lexer::tokenize(source)?;
{init_nt}
    let tree = glr_rt::parse_tokens(source, tokens, trivia_mask, &non_trivia)?;
    Ok(Parsed {{ tree }})
}}

#[allow(dead_code)]
pub fn parse_recovering<'src>(
    source: &'src str,
    options: RecoveryOptions,
) -> ParseReport<'src> {{
    let (tokens, trivia_mask, errors) =
        Lexer::tokenize_recovering(source, options.max_errors);
{init_nt}
    glr_rt::parse_tokens_recovering(
        source,
        tokens,
        trivia_mask,
        &non_trivia,
        errors,
        options.max_errors,
    )
}}"
    )
    .ok();
}

fn emit_u32_array(out: &mut String, name: &str, values: &[u32]) {
    write!(out, "    const {name}: &[u32] = &[").ok();
    for (i, &v) in values.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        write!(out, "{v}").ok();
    }
    writeln!(out, "];").ok();
}

#[cfg(test)]
mod tests {
    use std::path::Path;
    use std::process::Command;

    use crate::cst::format_sexpr;
    use crate::interpret::parse as interp_parse;
    use crate::plan::EngineKind;
    use crate::span::MemorySourceProvider;
    use crate::{compile_source, emit_rust};

    fn compile_and_emit(src: &str, engine: EngineKind) -> (crate::CompiledGrammar, String) {
        let compiled = compile_source(
            "test",
            "test.ehwaz",
            src,
            engine,
            &MemorySourceProvider::new(),
        )
        .unwrap_or_else(|(files, diags)| {
            panic!(
                "compile failed for {engine:?}:\n{}",
                diags.render_human(&files, false)
            )
        });
        let emitted = emit_rust(&compiled).expect("emit_rust succeeds");
        syn::parse_file(&emitted).expect("syn parses generated Rust");
        (compiled, emitted)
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
        std::fs::write(&driver_rs, format!("{parser_src}\n{driver_body}"))
            .expect("write driver source");
        let exe = dir.join(format!("{tag}_driver"));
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

        let run_out = Command::new(&exe).output().expect("execute driver");
        assert!(
            run_out.status.success(),
            "driver binary failed for {tag}:\nstdout: {}\nstderr: {}",
            String::from_utf8_lossy(&run_out.stdout),
            String::from_utf8_lossy(&run_out.stderr)
        );
        String::from_utf8(run_out.stdout).expect("utf8 stdout")
    }

    #[test]
    fn emits_and_runs_unbounded_lookahead_and_ambiguity_handling() {
        let dir = tempfile::tempdir().expect("tempdir");

        // 1. Unbounded lookahead (arrow vs tuple) + sexpr parity with interpret::glr
        let ts_arrow = r#"
            use std.ascii.IDENT
            use std.ws.WHITESPACE
            skip WHITESPACE

            start expr = "(" params ")" "=>" body:expr -> Arrow
                       | "(" group ")"                 -> Paren
                       | IDENT                         -> Var ;
            params = args:IDENT ("," args:IDENT)* ;
            group = items:expr ("," items:expr)* ;
        "#;
        let (compiled_glr, emitted_glr) = compile_and_emit(ts_arrow, EngineKind::Glr);
        rustc_check_lib_and_empty_bin(dir.path(), &emitted_glr, "glr_arrow");
        let arrow_stdout = run_driver(
            dir.path(),
            &emitted_glr,
            r#"
fn main() {
    let p1 = parse("(a, b, c) => a").expect("arrow parses");
    println!("{}", p1.tree().format_sexpr());
    let p2 = parse("(a, b, c)").expect("tuple parses");
    println!("{}", p2.tree().format_sexpr());

    let err = parse("(a, b =>").expect_err("syntax error");
    assert_eq!(err.code, "E_PARSE_UNEXPECTED");
    assert!(!err.expected.is_empty());
    assert!(!err.rules.is_empty());

    let rep = parse_recovering("(a, , b)", RecoveryOptions::default());
    assert!(rep.has_errors());
    assert!(rep.tree().format_sexpr().contains("Error"));
}
"#,
            "glr_arrow",
        );
        let lines: Vec<&str> = arrow_stdout.lines().collect();
        assert_eq!(lines.len(), 2);
        assert_eq!(
            lines[0],
            format_sexpr(
                &interp_parse(&compiled_glr, "(a, b, c) => a").unwrap(),
                &compiled_glr.hir,
                &compiled_glr.schema
            )
        );
        assert_eq!(
            lines[1],
            format_sexpr(
                &interp_parse(&compiled_glr, "(a, b, c)").unwrap(),
                &compiled_glr.hir,
                &compiled_glr.schema
            )
        );

        // 2. Unit cycle & cyclic nullable ambiguity strict + recovering fallback + empty grammar
        let unit_cycle = r#"
            start a = b ;
            b = a | "x" ;
        "#;
        let (_uc_compiled, uc_emitted) = compile_and_emit(unit_cycle, EngineKind::Glr);
        rustc_check_lib_and_empty_bin(dir.path(), &uc_emitted, "glr_unit_cycle");
        run_driver(
            dir.path(),
            &uc_emitted,
            r#"
fn main() {
    let err = parse("x").expect_err("unit cycle is ambiguous");
    assert_eq!(err.code, "E_PARSE_AMBIGUOUS");

    let rep = parse_recovering("x", RecoveryOptions::default());
    assert_eq!(rep.errors().len(), 1);
    assert_eq!(rep.errors()[0].code, "E_PARSE_AMBIGUOUS");
    assert_eq!(rep.tree().format_sexpr(), "(A (B \"x\"))");

    let rep0 = parse_recovering("x", RecoveryOptions { max_errors: 0 });
    assert!(!rep0.has_errors());
}
"#,
            "glr_unit_cycle",
        );

        let (_cyc_compiled, cyc_emitted) = compile_and_emit("start s = s | () ;", EngineKind::Glr);
        rustc_check_lib_and_empty_bin(dir.path(), &cyc_emitted, "glr_cyc_eps");
        run_driver(
            dir.path(),
            &cyc_emitted,
            r#"
fn main() {
    let err = parse("").expect_err("cyclic nullable is ambiguous");
    assert_eq!(err.code, "E_PARSE_AMBIGUOUS");
    assert_eq!(err.rules, vec!["s".to_string()]);

    let rep = parse_recovering("", RecoveryOptions::default());
    assert_eq!(rep.errors().len(), 1);
    assert_eq!(rep.errors()[0].code, "E_PARSE_AMBIGUOUS");
    assert_eq!(rep.tree().format_sexpr(), "(S)");
}
"#,
            "glr_cyc_eps",
        );

        // 3. Minimal empty grammar
        let (_empty_compiled, empty_emitted) = compile_and_emit("start empty = ;", EngineKind::Glr);
        rustc_check_lib_and_empty_bin(dir.path(), &empty_emitted, "glr_empty");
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
            "glr_empty",
        );
    }

    #[test]
    fn emits_and_runs_parity_across_ll_lalr_and_glr() {
        let dir = tempfile::tempdir().expect("tempdir");

        // Precedence + trivia + C_LINE + Pratt
        let prec_grammar = r#"
            use std.num.UINT
            use std.ws.WHITESPACE
            use std.comment.C_LINE

            skip WHITESPACE
            trivia C_LINE

            start program = stmts:stmt* ;

            stmt = "let" name:IDENT "=" value:expr ";" -> Let
                 | value:expr ";" -> Expr ;

            expr = val:UINT -> Lit
                 | paren -> Paren
                 > postfix operand:expr "!" -> Fact
                 > right lhs:expr op:"^" rhs:expr -> Pow
                 > prefix op:"-" operand:expr -> Neg
                 > left lhs:expr op:("+" | "-") rhs:expr -> Add
                 > nonassoc lhs:expr op:"==" rhs:expr -> Eq
                 > right test:expr "?" mid:expr ":" rhs:expr -> Cond ;

            paren = "(" inner:expr ")" ;

            IDENT = /[a-zA-Z_][a-zA-Z0-9_]*/ ;
        "#;

        let input = "/* wait */ // comment\nlet x = -2^2 + 3!; 1 == 2 ? (1 + 2) : 3^4;";
        let clean_input = "// comment\nlet x = -2^2 + 3!; 1 == 2 ? (1 + 2) : 3^4;";
        let _ = input;

        let mut sexprs = Vec::new();
        for (engine, tag) in [
            (EngineKind::Ll, "parity_ll"),
            (EngineKind::Lalr, "parity_lr"),
            (EngineKind::Glr, "parity_glr"),
        ] {
            let (compiled, emitted) = compile_and_emit(prec_grammar, engine);
            rustc_check_lib_and_empty_bin(dir.path(), &emitted, tag);
            let driver = format!(
                r#"
fn main() {{
    let p = parse({:?}).expect("parses");
    println!("{{}}", p.tree().format_sexpr());
    let rep_zero = parse_recovering("let x = 🚀 ;", RecoveryOptions {{ max_errors: 0 }});
    assert!(!rep_zero.has_errors());
}}
"#,
                clean_input
            );
            let out = run_driver(dir.path(), &emitted, &driver, tag);
            let interp_s = format_sexpr(
                &interp_parse(&compiled, clean_input).unwrap(),
                &compiled.hir,
                &compiled.schema,
            );
            assert_eq!(out.trim(), interp_s);
            sexprs.push(out);
        }
        assert_eq!(sexprs[0], sexprs[1]);
        assert_eq!(sexprs[1], sexprs[2]);

        // Keyword hygiene + raw S-expr names parity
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
        let (_kw_compiled, kw_emitted) = compile_and_emit(kw_grammar, EngineKind::Glr);
        rustc_check_lib_and_empty_bin(dir.path(), &kw_emitted, "kw_glr");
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
}
"#,
            "kw_glr",
        );

        // Hidden left recursion + right-nullable chain in generated Rust
        let rnr_grammar = r#"
            use std.ws.WHITESPACE
            skip WHITESPACE
            start top = hidden | rn ;
            hidden = a hidden "b" | "x" ;
            a = ;
            rn = head:"a" bf:b cf:c ;
            b = ;
            c = ;
        "#;
        let (rnr_compiled, rnr_emitted) = compile_and_emit(rnr_grammar, EngineKind::Glr);
        rustc_check_lib_and_empty_bin(dir.path(), &rnr_emitted, "rnr_glr");
        let rnr_out = run_driver(
            dir.path(),
            &rnr_emitted,
            r#"
fn main() {
    println!("{}", parse("x b b").unwrap().tree().format_sexpr());
    println!("{}", parse("a").unwrap().tree().format_sexpr());
}
"#,
            "rnr_glr",
        );
        let rnr_lines: Vec<&str> = rnr_out.lines().collect();
        assert_eq!(
            rnr_lines[0],
            format_sexpr(
                &interp_parse(&rnr_compiled, "x b b").unwrap(),
                &rnr_compiled.hir,
                &rnr_compiled.schema
            )
        );
        assert_eq!(
            rnr_lines[1],
            format_sexpr(
                &interp_parse(&rnr_compiled, "a").unwrap(),
                &rnr_compiled.hir,
                &rnr_compiled.schema
            )
        );
    }
}
