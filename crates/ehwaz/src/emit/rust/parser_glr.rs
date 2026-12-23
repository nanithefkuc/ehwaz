use std::fmt::Write;

use crate::arena::Idx;
use crate::emit::symbols::{Language, string_literal};
use crate::plan::{
    CompiledGrammar, GLR_ACTION_ERROR, GLR_ACTION_PAYLOAD_MASK, GLR_ACTION_TAG_SHIFT, GlrPlan,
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
    let has_ambiguous_eps = plan.eps_nodes.iter().any(|en| en.families_len > 1);
    let has_conflicts = !plan.conflict_ranges.is_empty();

    let is_unit_rn: Vec<bool> = plan
        .rn_reductions
        .iter()
        .map(|rn| {
            rn.pop_len == 1
                && rn.eps_tail_len == 0
                && plan.productions.get(rn.prod_id as usize).is_some_and(
                    |p| matches!(&p.recipe, TreeRecipe::Transparent { slots } if slots.is_empty()),
                )
        })
        .collect();

    let use_u16_action = plan.num_states < (1 << 13)
        && plan.rn_reductions.len() < (1 << 13)
        && plan.conflict_ranges.len() < (1 << 13);
    let use_u16_goto = plan.num_states < u16::MAX as u32;

    let state_stride = (plan.num_states as usize).next_power_of_two().max(1);
    let act_stride = (plan.num_terminals as usize).next_power_of_two().max(1);
    let goto_stride = (plan.num_nonterminals as usize).next_power_of_two().max(1);
    let use_2d_tables = use_u16_action
        && use_u16_goto
        && state_stride.saturating_mul(act_stride) <= 65_536
        && state_stride.saturating_mul(goto_stride) <= 65_536;

    writeln!(
        out,
        "#[allow(dead_code)]
mod glr_rt {{
    use std::collections::VecDeque;
    use super::{{FieldId, NodeKind, ParseError, ParseReport, Token, TokenKind, Tree, TreeBuilder}};"
    )
    .ok();

    if use_u16_action {
        writeln!(
            out,
            "    const ACTION_PAYLOAD_MASK: u16 = 0x1FFF;
    const ACTION_ERROR: u16 = 0;
    const ACTION_SHIFT: u16 = 1 << 13;
    const ACTION_REDUCE: u16 = 2 << 13;
    const ACTION_ACCEPT: u16 = 3 << 13;
    const ACTION_MULTI: u16 = 4 << 13;
    const ACTION_UNIT: u16 = 5 << 13;"
        )
        .ok();
    } else {
        writeln!(
            out,
            "    const ACTION_PAYLOAD_MASK: u32 = {GLR_ACTION_PAYLOAD_MASK};
    const ACTION_ERROR: u32 = {GLR_ACTION_ERROR};
    const ACTION_SHIFT: u32 = 1 << {GLR_ACTION_TAG_SHIFT};
    const ACTION_REDUCE: u32 = 2 << {GLR_ACTION_TAG_SHIFT};
    const ACTION_ACCEPT: u32 = 3 << {GLR_ACTION_TAG_SHIFT};
    const ACTION_MULTI: u32 = 4 << {GLR_ACTION_TAG_SHIFT};
    const ACTION_UNIT: u32 = 5 << {GLR_ACTION_TAG_SHIFT};"
        )
        .ok();
    }

    writeln!(
        out,
        "    const NUM_STATES: usize = {};
    const NUM_TERMINALS: usize = {};
    const NUM_NONTERMINALS: usize = {};
    const EOF_COL: u16 = {};
    const HAS_AMBIGUOUS_EPS: bool = {};
    const HAS_CONFLICTS: bool = {};
    const HAS_TRIVIA: bool = {};
    const NONE: u32 = u32::MAX;",
        plan.num_states,
        plan.num_terminals,
        plan.num_nonterminals,
        eof_col,
        has_ambiguous_eps,
        has_conflicts,
        has_trivia,
    )
    .ok();

    let encode_action_tag = |raw: u32| -> (u32, u32) {
        let tag = raw >> GLR_ACTION_TAG_SHIFT;
        let payload = raw & GLR_ACTION_PAYLOAD_MASK;
        if tag == 2 && is_unit_rn.get(payload as usize).copied().unwrap_or(false) {
            (5, payload)
        } else {
            (tag, payload)
        }
    };

    if use_2d_tables {
        let packed_action: Vec<u16> = plan
            .action
            .iter()
            .map(|&raw| {
                let (tag, payload) = encode_action_tag(raw);
                ((tag as u16) << 13) | (payload as u16)
            })
            .collect();
        emit_u16_array(out, "ACTION_RAW", &packed_action);

        let packed_goto: Vec<u16> = plan
            .goto
            .iter()
            .map(|&v| if v == u32::MAX { u16::MAX } else { v as u16 })
            .collect();
        emit_u16_array(out, "GOTO_RAW", &packed_goto);

        let state_mask = state_stride - 1;
        let act_mask = act_stride - 1;
        let goto_mask = goto_stride - 1;
        writeln!(
            out,
            "    const STATE_MASK: usize = {state_mask};
    const ACT_MASK: usize = {act_mask};
    const GOTO_MASK: usize = {goto_mask};
    const ACTION: [[u16; {act_stride}]; {state_stride}] = {{
        let mut table = [[0u16; {act_stride}]; {state_stride}];
        let mut s = 0usize;
        while s < NUM_STATES {{
            let mut c = 0usize;
            while c < NUM_TERMINALS {{
                table[s][c] = ACTION_RAW[s * NUM_TERMINALS + c];
                c += 1;
            }}
            s += 1;
        }}
        table
    }};
    const GOTO: [[u16; {goto_stride}]; {state_stride}] = {{
        let mut table = [[u16::MAX; {goto_stride}]; {state_stride}];
        let mut s = 0usize;
        while s < NUM_STATES {{
            let mut n = 0usize;
            while n < NUM_NONTERMINALS {{
                table[s][n] = GOTO_RAW[s * NUM_NONTERMINALS + n];
                n += 1;
            }}
            s += 1;
        }}
        table
    }};"
        )
        .ok();
    } else {
        if use_u16_action {
            let packed_action: Vec<u16> = plan
                .action
                .iter()
                .map(|&raw| {
                    let (tag, payload) = encode_action_tag(raw);
                    ((tag as u16) << 13) | (payload as u16)
                })
                .collect();
            emit_u16_array(out, "ACTION", &packed_action);
        } else {
            let packed_action: Vec<u32> = plan
                .action
                .iter()
                .map(|&raw| {
                    let (tag, payload) = encode_action_tag(raw);
                    (tag << GLR_ACTION_TAG_SHIFT) | payload
                })
                .collect();
            emit_u32_array(out, "ACTION", &packed_action);
        }

        if use_u16_goto {
            let packed_goto: Vec<u16> = plan
                .goto
                .iter()
                .map(|&v| if v == u32::MAX { u16::MAX } else { v as u16 })
                .collect();
            emit_u16_array(out, "GOTO", &packed_goto);
        } else {
            emit_u32_array(out, "GOTO", &plan.goto);
        }
    }

    if plan.conflict_ranges.is_empty() {
        writeln!(out, "    const CONFLICT_RANGES: &[(u32, u16)] = &[];").ok();
    } else {
        writeln!(out, "    const CONFLICT_RANGES: &[(u32, u16)] = &[").ok();
        for (i, &(start, len)) in plan.conflict_ranges.iter().enumerate() {
            if i % 16 == 0 {
                out.push_str("        ");
            }
            write!(out, "({start}, {len}),").ok();
            if i % 16 == 15 || i + 1 == plan.conflict_ranges.len() {
                out.push('\n');
            } else {
                out.push(' ');
            }
        }
        writeln!(out, "    ];").ok();
    }

    if use_u16_action {
        let packed_conflicts: Vec<u16> = plan
            .conflict_actions
            .iter()
            .map(|&raw| {
                let tag = ((raw >> GLR_ACTION_TAG_SHIFT) as u16) << 13;
                let payload = (raw & GLR_ACTION_PAYLOAD_MASK) as u16;
                tag | payload
            })
            .collect();
        emit_u16_array(out, "CONFLICT_ACTIONS", &packed_conflicts);
    } else {
        emit_u32_array(out, "CONFLICT_ACTIONS", &plan.conflict_actions);
    }

    writeln!(
        out,
        "    #[derive(Clone, Copy)]
    struct Prod {{
        node_kind: Option<NodeKind>,
        slots_start: u32,
        slots_len: u16,
    }}"
    )
    .ok();

    let mut flat_slots: Vec<(u16, String)> = Vec::new();
    if plan.productions.is_empty() {
        writeln!(out, "    const PRODS: &[Prod] = &[];").ok();
    } else {
        writeln!(out, "    const PRODS: &[Prod] = &[").ok();
        for p in &plan.productions {
            let nk_expr = match p.recipe {
                TreeRecipe::Transparent { .. } => "None".to_string(),
                TreeRecipe::Construct { kind, .. } => {
                    let var = names.node_kind_variant(kind).expect("valid NodeKindId");
                    format!("Some(NodeKind::{var})")
                }
            };
            let slots = match &p.recipe {
                TreeRecipe::Transparent { slots } | TreeRecipe::Construct { slots, .. } => slots,
            };
            let s_start = flat_slots.len() as u32;
            let s_len = slots.len() as u16;
            for sr in slots {
                flat_slots.push((sr.slot, names.field_variant(sr.field).to_string()));
            }
            writeln!(
                out,
                "        Prod {{ node_kind: {nk_expr}, slots_start: {s_start}, slots_len: {s_len} }},"
            )
            .ok();
        }
        writeln!(out, "    ];").ok();
    }

    if flat_slots.is_empty() {
        writeln!(out, "    const SLOTS: &[(u16, FieldId)] = &[];").ok();
    } else {
        writeln!(out, "    const SLOTS: &[(u16, FieldId)] = &[").ok();
        for (i, (slot, field_var)) in flat_slots.iter().enumerate() {
            if i % 6 == 0 {
                out.push_str("        ");
            }
            write!(out, "({slot}, FieldId::{field_var}),").ok();
            if i % 6 == 5 || i + 1 == flat_slots.len() {
                out.push('\n');
            } else {
                out.push(' ');
            }
        }
        writeln!(out, "    ];").ok();
    }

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

    if plan.rn_reductions.is_empty() {
        writeln!(out, "    const RN_REDUCTIONS: &[RnReduction] = &[];").ok();
    } else {
        writeln!(out, "    const RN_REDUCTIONS: &[RnReduction] = &[").ok();
        for rn in &plan.rn_reductions {
            writeln!(
                out,
                "        RnReduction {{ prod_id: {}, lhs: {}, pop_len: {}, eps_tail_start: {}, eps_tail_len: {} }},",
                rn.prod_id, rn.lhs, rn.pop_len, rn.eps_tail_start, rn.eps_tail_len
            )
            .ok();
        }
        writeln!(out, "    ];").ok();
    }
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

    if plan.eps_nodes.is_empty() {
        writeln!(out, "    const EPS_NODES: &[EpsNode] = &[];").ok();
    } else {
        writeln!(out, "    const EPS_NODES: &[EpsNode] = &[").ok();
        for en in &plan.eps_nodes {
            writeln!(
                out,
                "        EpsNode {{ nt: {}, families_start: {}, families_len: {} }},",
                en.nt, en.families_start, en.families_len
            )
            .ok();
        }
        writeln!(out, "    ];").ok();
    }

    if plan.eps_families.is_empty() {
        writeln!(out, "    const EPS_FAMILIES: &[EpsFamily] = &[];").ok();
    } else {
        writeln!(out, "    const EPS_FAMILIES: &[EpsFamily] = &[").ok();
        for ef in &plan.eps_families {
            writeln!(
                out,
                "        EpsFamily {{ prod_id: {}, children_start: {}, children_len: {} }},",
                ef.prod_id, ef.children_start, ef.children_len
            )
            .ok();
        }
        writeln!(out, "    ];").ok();
    }
    emit_u32_array(out, "EPS_CHILD_POOL", &plan.eps_child_pool);

    write!(out, "    const RULE_NAMES: &[&str] = &[").ok();
    for (i, rule) in compiled.hir.rules.values().iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        out.push_str(&string_literal(Language::Rust, &rule.name));
    }
    writeln!(out, "];").ok();

    write!(out, "    const NT_NAMES: &[&str] = &[").ok();
    for (i, name) in plan.nt_names.iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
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

    let action_ty = if use_u16_action { "u16" } else { "u32" };
    let (action_fn_body, goto_fn_body, err_row_loop) = if use_2d_tables {
        (
            "        ACTION[(state as usize) & STATE_MASK][(col as usize) & ACT_MASK]".to_string(),
            "        let v = GOTO[(state as usize) & STATE_MASK][(nt as usize) & GOTO_MASK];
        if v != u16::MAX {
            Some(v as u32)
        } else {
            None
        }"
            .to_string(),
            "            if (state as usize) < NUM_STATES {
                for (col, &raw) in ACTION[state as usize][..NUM_TERMINALS].iter().enumerate() {
                    if (raw & !ACTION_PAYLOAD_MASK) != ACTION_ERROR && !seen_cols[col] {
                        seen_cols[col] = true;
                        expected_cols.push(col as u16);
                    }
                }
            }"
            .to_string(),
        )
    } else {
        let goto_body = if use_u16_goto {
            "        let n = nt as usize;
        if n >= NUM_NONTERMINALS {
            return None;
        }
        let idx = state as usize * NUM_NONTERMINALS + n;
        match GOTO.get(idx).copied() {
            Some(v) if v != u16::MAX => Some(v as u32),
            _ => None,
        }"
        } else {
            "        let n = nt as usize;
        if n >= NUM_NONTERMINALS {
            return None;
        }
        let idx = state as usize * NUM_NONTERMINALS + n;
        match GOTO.get(idx).copied() {
            Some(v) if v != u32::MAX => Some(v),
            _ => None,
        }"
        };
        (
            "        let c = col as usize;
        if c >= NUM_TERMINALS {
            return ACTION_ERROR;
        }
        let idx = state as usize * NUM_TERMINALS + c;
        ACTION.get(idx).copied().unwrap_or(ACTION_ERROR)"
                .to_string(),
            goto_body.to_string(),
            "            let row_start = state as usize * NUM_TERMINALS;
            let row_end = row_start + NUM_TERMINALS;
            if let Some(row) = ACTION.get(row_start..row_end) {
                for (col, &raw) in row.iter().enumerate() {
                    if (raw & !ACTION_PAYLOAD_MASK) != ACTION_ERROR && !seen_cols[col] {
                        seen_cols[col] = true;
                        expected_cols.push(col as u16);
                    }
                }
            }"
            .to_string(),
        )
    };

    writeln!(
        out,
        "    #[inline(always)]
    fn action_raw(state: u32, col: u16) -> {action_ty} {{
{action_fn_body}
    }}

    #[inline(always)]
    fn goto(state: u32, nt: u32) -> Option<u32> {{
{goto_fn_body}
    }}

    #[inline(always)]
    fn conflict_slice(range_idx: u32) -> &'static [{action_ty}] {{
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
    struct GssEdgeEntry {{
        to: u32,
        sppf: u32,
        next: u32,
    }}

    struct GssNode {{
        state: u32,
        pos: u32,
        first_edge: u32,
        last_edge: u32,
        edge_count: u32,
        cont_epoch: u32,
        first_cont: u32,
    }}

    #[derive(Clone, Copy)]
    struct SppfFamilyEntry {{
        prod_id: u32,
        children_start: u32,
        children_len: u16,
        next: u32,
    }}

    enum SppfNode {{
        Token {{
            tok_idx: u32,
        }},
        Eps {{
            eps_id: u32,
            pos: u32,
        }},
        NonTerm {{
            nt: u32,
            left: u32,
            right: u32,
            first_family: u32,
            last_family: u32,
            family_count: u16,
        }},
    }}

    #[derive(Clone)]
    enum SmallPrefix {{
        Inline {{ buf: [u32; 8], len: u8 }},
        Heap(Vec<u32>),
    }}

    impl SmallPrefix {{
        #[inline]
        fn empty() -> Self {{
            Self::Inline {{ buf: [0; 8], len: 0 }}
        }}

        #[inline]
        fn from_one(v: u32) -> Self {{
            let mut buf = [0; 8];
            buf[0] = v;
            Self::Inline {{ buf, len: 1 }}
        }}

        #[inline]
        fn as_slice(&self) -> &[u32] {{
            match self {{
                Self::Inline {{ buf, len }} => &buf[..*len as usize],
                Self::Heap(v) => v.as_slice(),
            }}
        }}

        #[inline]
        fn push_in_place(&mut self, v: u32) {{
            match self {{
                Self::Inline {{ buf, len }} => {{
                    let l = *len as usize;
                    if l < 8 {{
                        buf[l] = v;
                        *len = (l + 1) as u8;
                    }} else {{
                        let mut hv = Vec::with_capacity(l + 1);
                        hv.extend_from_slice(&buf[..l]);
                        hv.push(v);
                        *self = Self::Heap(hv);
                    }}
                }}
                Self::Heap(hv) => {{
                    hv.push(v);
                }}
            }}
        }}

        #[inline]
        fn pushed(&self, v: u32) -> Self {{
            match self {{
                Self::Inline {{ buf, len }} => {{
                    let l = *len as usize;
                    if l < 8 {{
                        let mut nb = *buf;
                        nb[l] = v;
                        Self::Inline {{ buf: nb, len: (l + 1) as u8 }}
                    }} else {{
                        let mut hv = Vec::with_capacity(l + 1);
                        hv.extend_from_slice(&buf[..l]);
                        hv.push(v);
                        Self::Heap(hv)
                    }}
                }}
                Self::Heap(hv) => {{
                    let mut nh = Vec::with_capacity(hv.len() + 1);
                    nh.extend_from_slice(hv);
                    nh.push(v);
                    Self::Heap(nh)
                }}
            }}
        }}
    }}

    impl PartialEq for SmallPrefix {{
        #[inline]
        fn eq(&self, other: &Self) -> bool {{
            self.as_slice() == other.as_slice()
        }}
    }}

    impl Eq for SmallPrefix {{}}

    struct ReductionTask {{
        rn_id: u32,
        node: u32,
        rem: u16,
        prefix: SmallPrefix,
    }}

    struct ContEntry {{
        rn_id: u32,
        rem: u16,
        next: u32,
        prefix: SmallPrefix,
    }}

    #[derive(Clone, Copy)]
    struct NtCacheSlot {{
        epoch: u32,
        nt: u32,
        left: u32,
        sppf: u32,
    }}

    impl NtCacheSlot {{
        const EMPTY: Self = Self {{
            epoch: 0,
            nt: 0,
            left: 0,
            sppf: NONE,
        }};
    }}

    struct GlrEngine {{
        gss: Vec<GssNode>,
        gss_edges: Vec<GssEdgeEntry>,
        sppf: Vec<SppfNode>,
        sppf_families: Vec<SppfFamilyEntry>,
        sppf_children: Vec<u32>,
        frontier: Vec<u32>,
        next_frontier: Vec<u32>,
        state_to_gss: Vec<u32>,
        step_gen: u32,
        cur_eps_gen: Vec<u32>,
        cur_eps_val: Vec<u32>,
        cur_nt_table: Vec<NtCacheSlot>,
        cur_nt_len: usize,
        cont_pool: Vec<ContEntry>,
        reduction_queue: VecDeque<ReductionTask>,
        shift_queue: Vec<(u32, u32)>,
        children_buf: Vec<u32>,
        accepted_sppf: Option<u32>,
        any_ambiguous_family: bool,
    }}

    impl GlrEngine {{
        fn new(token_hint: usize) -> Self {{
            let mut gss = Vec::with_capacity(token_hint.saturating_mul(2).max(16));
            gss.push(GssNode {{
                state: 0,
                pos: 0,
                first_edge: NONE,
                last_edge: NONE,
                edge_count: 0,
                cont_epoch: 0,
                first_cont: NONE,
            }});
            let mut state_to_gss = vec![NONE; NUM_STATES];
            if !state_to_gss.is_empty() {{
                state_to_gss[0] = 0;
            }}
            Self {{
                gss,
                gss_edges: Vec::with_capacity(token_hint.saturating_mul(2).max(16)),
                sppf: Vec::with_capacity(token_hint.saturating_mul(4).max(32)),
                sppf_families: Vec::with_capacity(token_hint.saturating_mul(2).max(16)),
                sppf_children: Vec::with_capacity(token_hint.saturating_mul(4).max(32)),
                frontier: vec![0],
                next_frontier: Vec::with_capacity(16),
                state_to_gss,
                step_gen: 1,
                cur_eps_gen: vec![0; EPS_NODES.len()],
                cur_eps_val: vec![NONE; EPS_NODES.len()],
                cur_nt_table: vec![NtCacheSlot::EMPTY; 128],
                cur_nt_len: 0,
                cont_pool: Vec::with_capacity(64),
                reduction_queue: VecDeque::with_capacity(32),
                shift_queue: Vec::with_capacity(16),
                children_buf: Vec::with_capacity(16),
                accepted_sppf: None,
                any_ambiguous_family: false,
            }}
        }}

        #[inline]
        fn reset_step_caches(&mut self) {{
            self.step_gen = self.step_gen.wrapping_add(1);
            if self.step_gen == 0 {{
                self.step_gen = 1;
                self.cur_eps_gen.fill(0);
                for slot in &mut self.cur_nt_table {{
                    slot.epoch = 0;
                }}
                for node in &mut self.gss {{
                    node.cont_epoch = 0;
                }}
            }}
            self.cur_nt_len = 0;
            self.cont_pool.clear();
        }}

        #[inline]
        fn intern_eps(&mut self, eps_id: u32, pos: u32) -> u32 {{
            let idx = eps_id as usize;
            if self.cur_eps_gen[idx] == self.step_gen {{
                return self.cur_eps_val[idx];
            }}
            let id = self.sppf.len() as u32;
            self.sppf.push(SppfNode::Eps {{ eps_id, pos }});
            self.cur_eps_gen[idx] = self.step_gen;
            self.cur_eps_val[idx] = id;
            id
        }}

        #[inline]
        fn nt_hash(nt: u32, left: u32) -> usize {{
            let h = (nt as usize)
                .wrapping_mul(0x9e37_79b9)
                .wrapping_add((left as usize).wrapping_mul(0x517c_c1b7));
            h ^ (h >> 16)
        }}

        #[cold]
        fn grow_nt_table(&mut self) {{
            let new_cap = (self.cur_nt_table.len() * 2).max(128);
            let old = std::mem::replace(&mut self.cur_nt_table, vec![NtCacheSlot::EMPTY; new_cap]);
            let mask = new_cap - 1;
            let epoch_now = self.step_gen;
            for slot in old {{
                if slot.epoch != epoch_now {{
                    continue;
                }}
                let mut idx = Self::nt_hash(slot.nt, slot.left) & mask;
                while self.cur_nt_table[idx].epoch == epoch_now {{
                    idx = (idx + 1) & mask;
                }}
                self.cur_nt_table[idx] = slot;
            }}
        }}

        fn intern_nonterm_from_buf(
            &mut self,
            nt: u32,
            left: u32,
            right: u32,
            prod_id: u32,
        ) -> u32 {{
            if (self.cur_nt_len + 1) * 10 >= self.cur_nt_table.len() * 6 {{
                self.grow_nt_table();
            }}
            let epoch_now = self.step_gen;
            let mask = self.cur_nt_table.len() - 1;
            let mut idx = Self::nt_hash(nt, left) & mask;
            let id = loop {{
                let slot = self.cur_nt_table[idx];
                if slot.epoch != epoch_now {{
                    let cand = self.children_buf.as_slice();
                    let children_start = self.sppf_children.len() as u32;
                    let children_len = cand.len() as u16;
                    self.sppf_children.extend_from_slice(cand);
                    let fam_id = self.sppf_families.len() as u32;
                    self.sppf_families.push(SppfFamilyEntry {{
                        prod_id,
                        children_start,
                        children_len,
                        next: NONE,
                    }});
                    let new_id = self.sppf.len() as u32;
                    self.sppf.push(SppfNode::NonTerm {{
                        nt,
                        left,
                        right,
                        first_family: fam_id,
                        last_family: fam_id,
                        family_count: 1,
                    }});
                    self.cur_nt_table[idx] = NtCacheSlot {{
                        epoch: epoch_now,
                        nt,
                        left,
                        sppf: new_id,
                    }};
                    self.cur_nt_len += 1;
                    return new_id;
                }}
                if slot.nt == nt && slot.left == left {{
                    break slot.sppf;
                }}
                idx = (idx + 1) & mask;
            }};

            let SppfNode::NonTerm {{
                first_family,
                last_family,
                family_count,
                ..
            }} = self.sppf[id as usize] else {{
                return id;
            }};

            let cand = self.children_buf.as_slice();
            let mut f = first_family;
            while f != NONE {{
                let entry = self.sppf_families[f as usize];
                if entry.prod_id == prod_id {{
                    let s = entry.children_start as usize;
                    let e = s + entry.children_len as usize;
                    if &self.sppf_children[s..e] == cand {{
                        return id;
                    }}
                }}
                f = entry.next;
            }}

            let children_start = self.sppf_children.len() as u32;
            let children_len = cand.len() as u16;
            self.sppf_children.extend_from_slice(cand);
            let fam_id = self.sppf_families.len() as u32;
            self.sppf_families.push(SppfFamilyEntry {{
                prod_id,
                children_start,
                children_len,
                next: NONE,
            }});
            let new_first = if first_family == NONE {{
                fam_id
            }} else {{
                self.any_ambiguous_family = true;
                self.sppf_families[last_family as usize].next = fam_id;
                first_family
            }};
            if let SppfNode::NonTerm {{
                first_family: ref mut ff,
                last_family: ref mut lf,
                family_count: ref mut fc,
                ..
            }} = self.sppf[id as usize]
            {{
                *ff = new_first;
                *lf = fam_id;
                *fc = family_count.saturating_add(1);
            }}
            id
        }}

        #[inline]
        fn alloc_token(&mut self, tok_idx: u32) -> u32 {{
            let id = self.sppf.len() as u32;
            self.sppf.push(SppfNode::Token {{ tok_idx }});
            id
        }}

        #[inline]
        fn add_edge_if_absent(&mut self, from: u32, to: u32, sppf: u32) -> bool {{
            let mut e = self.gss[from as usize].first_edge;
            while e != NONE {{
                let entry = self.gss_edges[e as usize];
                if entry.to == to {{
                    return false;
                }}
                e = entry.next;
            }}
            let eid = self.gss_edges.len() as u32;
            self.gss_edges.push(GssEdgeEntry {{
                to,
                sppf,
                next: NONE,
            }});
            let node = &mut self.gss[from as usize];
            if node.first_edge == NONE {{
                node.first_edge = eid;
            }} else {{
                self.gss_edges[node.last_edge as usize].next = eid;
            }}
            node.last_edge = eid;
            node.edge_count += 1;
            true
        }}

        fn seed_node_all_edges(&mut self, w: u32, cur_col: u16) {{
            let node = &self.gss[w as usize];
            let state = node.state;
            let first_edge = node.first_edge;
            let edge_count = node.edge_count;
            let raw = action_raw(state, cur_col);
            let tag = raw & !ACTION_PAYLOAD_MASK;
            let payload = (raw & ACTION_PAYLOAD_MASK) as u32;
            match tag {{
                ACTION_ACCEPT => {{
                    if self.accepted_sppf.is_none() && first_edge != NONE {{
                        self.accepted_sppf = Some(self.gss_edges[first_edge as usize].sppf);
                    }}
                }}
                ACTION_REDUCE | ACTION_UNIT => {{
                    self.enqueue_node_reduction(w, payload, first_edge, edge_count);
                }}
                ACTION_MULTI => {{
                    for &sub_raw in conflict_slice(payload) {{
                        let sub_tag = sub_raw & !ACTION_PAYLOAD_MASK;
                        let sub_payload = (sub_raw & ACTION_PAYLOAD_MASK) as u32;
                        match sub_tag {{
                            ACTION_ACCEPT => {{
                                if self.accepted_sppf.is_none() && first_edge != NONE {{
                                    self.accepted_sppf =
                                        Some(self.gss_edges[first_edge as usize].sppf);
                                }}
                            }}
                            ACTION_REDUCE | ACTION_UNIT => {{
                                self.enqueue_node_reduction(w, sub_payload, first_edge, edge_count);
                            }}
                            _ => {{}}
                        }}
                    }}
                }}
                _ => {{}}
            }}
        }}

        fn enqueue_node_reduction(
            &mut self,
            w: u32,
            rn_id: u32,
            first_edge: u32,
            edge_count: u32,
        ) {{
            let pop_len = RN_REDUCTIONS[rn_id as usize].pop_len;
            if pop_len == 0 {{
                self.reduction_queue.push_back(ReductionTask {{
                    rn_id,
                    node: w,
                    rem: 0,
                    prefix: SmallPrefix::empty(),
                }});
            }} else {{
                let mut e = first_edge;
                for _ in 0..edge_count {{
                    let edge = self.gss_edges[e as usize];
                    e = edge.next;
                    self.reduction_queue.push_back(ReductionTask {{
                        rn_id,
                        node: edge.to,
                        rem: pop_len - 1,
                        prefix: SmallPrefix::from_one(edge.sppf),
                    }});
                }}
            }}
        }}

        fn seed_new_edge(&mut self, w: u32, base: u32, sppf: u32, cur_col: u16) {{
            let state = self.gss[w as usize].state;
            let raw = action_raw(state, cur_col);
            let tag = raw & !ACTION_PAYLOAD_MASK;
            let payload = (raw & ACTION_PAYLOAD_MASK) as u32;
            match tag {{
                ACTION_ACCEPT => {{
                    if self.accepted_sppf.is_none() {{
                        self.accepted_sppf = Some(sppf);
                    }}
                }}
                ACTION_REDUCE | ACTION_UNIT => {{
                    let pop_len = RN_REDUCTIONS[payload as usize].pop_len;
                    if pop_len > 0 {{
                        self.reduction_queue.push_back(ReductionTask {{
                            rn_id: payload,
                            node: base,
                            rem: pop_len - 1,
                            prefix: SmallPrefix::from_one(sppf),
                        }});
                    }}
                }}
                ACTION_MULTI => {{
                    for &sub_raw in conflict_slice(payload) {{
                        let sub_tag = sub_raw & !ACTION_PAYLOAD_MASK;
                        let sub_payload = (sub_raw & ACTION_PAYLOAD_MASK) as u32;
                        match sub_tag {{
                            ACTION_ACCEPT => {{
                                if self.accepted_sppf.is_none() {{
                                    self.accepted_sppf = Some(sppf);
                                }}
                            }}
                            ACTION_REDUCE | ACTION_UNIT => {{
                                let pop_len = RN_REDUCTIONS[sub_payload as usize].pop_len;
                                if pop_len > 0 {{
                                    self.reduction_queue.push_back(ReductionTask {{
                                        rn_id: sub_payload,
                                        node: base,
                                        rem: pop_len - 1,
                                        prefix: SmallPrefix::from_one(sppf),
                                    }});
                                }}
                            }}
                            _ => {{}}
                        }}
                    }}
                }}
                _ => {{}}
            }}

            if self.gss[w as usize].cont_epoch == self.step_gen {{
                let mut c = self.gss[w as usize].first_cont;
                while c != NONE {{
                    let entry = &self.cont_pool[c as usize];
                    let rn_id = entry.rn_id;
                    let rem = entry.rem;
                    let prefix = entry.prefix.pushed(sppf);
                    c = entry.next;
                    self.reduction_queue.push_back(ReductionTask {{
                        rn_id,
                        node: base,
                        rem: rem - 1,
                        prefix,
                    }});
                }}
            }}
        }}

        #[inline]
        fn record_continuation(
            &mut self,
            node: u32,
            rn_id: u32,
            rem: u16,
            prefix: &SmallPrefix,
        ) -> bool {{
            let epoch = self.step_gen;
            let next = if self.gss[node as usize].cont_epoch == epoch {{
                let first = self.gss[node as usize].first_cont;
                let mut c = first;
                while c != NONE {{
                    let entry = &self.cont_pool[c as usize];
                    if entry.rn_id == rn_id && entry.rem == rem && entry.prefix == *prefix {{
                        return false;
                    }}
                    c = entry.next;
                }}
                first
            }} else {{
                self.gss[node as usize].cont_epoch = epoch;
                NONE
            }};
            let cid = self.cont_pool.len() as u32;
            self.cont_pool.push(ContEntry {{
                rn_id,
                rem,
                next,
                prefix: prefix.clone(),
            }});
            self.gss[node as usize].first_cont = cid;
            true
        }}

        fn process_reductions(&mut self, cur_step: usize, cur_col: u16) {{
            let cur_step_u32 = cur_step as u32;
            while let Some(mut task) = self.reduction_queue.pop_front() {{
                let mut skip = false;
                while task.rem > 0 {{
                    let curr = task.node;
                    let (curr_pos, first_edge, edge_count) = {{
                        let n = &self.gss[curr as usize];
                        (n.pos, n.first_edge, n.edge_count)
                    }};
                    if curr_pos == cur_step_u32
                        && !self.record_continuation(curr, task.rn_id, task.rem, &task.prefix)
                    {{
                        skip = true;
                        break;
                    }}
                    if edge_count == 1 {{
                        let edge = self.gss_edges[first_edge as usize];
                        task.prefix.push_in_place(edge.sppf);
                        task.node = edge.to;
                        task.rem -= 1;
                    }} else {{
                        let mut e = first_edge;
                        for _ in 0..edge_count {{
                            let edge = self.gss_edges[e as usize];
                            e = edge.next;
                            self.reduction_queue.push_back(ReductionTask {{
                                rn_id: task.rn_id,
                                node: edge.to,
                                rem: task.rem - 1,
                                prefix: task.prefix.pushed(edge.sppf),
                            }});
                        }}
                        skip = true;
                        break;
                    }}
                }}
                if skip {{
                    continue;
                }}

                let rn = RN_REDUCTIONS[task.rn_id as usize];
                let base = task.node;
                let left = if rn.pop_len == 0 {{
                    cur_step_u32
                }} else {{
                    self.gss[base as usize].pos
                }};

                let sppf_id = if left == cur_step_u32 {{
                    let eps_id = NT_TO_EPS[rn.lhs as usize];
                    self.intern_eps(eps_id, cur_step_u32)
                }} else {{
                    self.children_buf.clear();
                    self.children_buf
                        .extend(task.prefix.as_slice().iter().rev().copied());
                    if rn.eps_tail_len > 0 {{
                        let tail_start = rn.eps_tail_start as usize;
                        let tail_end = tail_start + rn.eps_tail_len as usize;
                        for idx in tail_start..tail_end {{
                            let eps_id = EPS_TAIL_POOL[idx];
                            let eps_sppf = self.intern_eps(eps_id, cur_step_u32);
                            self.children_buf.push(eps_sppf);
                        }}
                    }}
                    self.intern_nonterm_from_buf(rn.lhs, left, cur_step_u32, rn.prod_id)
                }};

                let base_state = self.gss[base as usize].state;
                let Some(goto_state) = goto(base_state, rn.lhs) else {{
                    continue;
                }};

                let existing_w = self.state_to_gss[goto_state as usize];
                if existing_w == NONE {{
                    let w = self.gss.len() as u32;
                    let eid = self.gss_edges.len() as u32;
                    self.gss_edges.push(GssEdgeEntry {{
                        to: base,
                        sppf: sppf_id,
                        next: NONE,
                    }});
                    self.gss.push(GssNode {{
                        state: goto_state,
                        pos: cur_step_u32,
                        first_edge: eid,
                        last_edge: eid,
                        edge_count: 1,
                        cont_epoch: 0,
                        first_cont: NONE,
                    }});
                    self.state_to_gss[goto_state as usize] = w;
                    self.frontier.push(w);
                    self.seed_node_all_edges(w, cur_col);
                }} else if self.add_edge_if_absent(existing_w, base, sppf_id) {{
                    self.seed_new_edge(existing_w, base, sppf_id, cur_col);
                }}
            }}
        }}

        fn collect_shifts(&mut self, cur_col: u16) {{
            self.shift_queue.clear();
            for &w in &self.frontier {{
                let state = self.gss[w as usize].state;
                let raw = action_raw(state, cur_col);
                let tag = raw & !ACTION_PAYLOAD_MASK;
                let payload = (raw & ACTION_PAYLOAD_MASK) as u32;
                match tag {{
                    ACTION_SHIFT => {{
                        self.shift_queue.push((w, payload));
                    }}
                    ACTION_MULTI => {{
                        for &sub_raw in conflict_slice(payload) {{
                            if (sub_raw & !ACTION_PAYLOAD_MASK) == ACTION_SHIFT {{
                                self.shift_queue
                                    .push((w, (sub_raw & ACTION_PAYLOAD_MASK) as u32));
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
                self.state_to_gss[st] = NONE;
            }}
            let next_step = (cur_step + 1) as u32;
            self.next_frontier.clear();
            for i in 0..self.shift_queue.len() {{
                let (from_gss, target_state) = self.shift_queue[i];
                let existing = self.state_to_gss[target_state as usize];
                if existing == NONE {{
                    let nid = self.gss.len() as u32;
                    let eid = self.gss_edges.len() as u32;
                    self.gss_edges.push(GssEdgeEntry {{
                        to: from_gss,
                        sppf: tok_sppf,
                        next: NONE,
                    }});
                    self.gss.push(GssNode {{
                        state: target_state,
                        pos: next_step,
                        first_edge: eid,
                        last_edge: eid,
                        edge_count: 1,
                        cont_epoch: 0,
                        first_cont: NONE,
                    }});
                    self.state_to_gss[target_state as usize] = nid;
                    self.next_frontier.push(nid);
                }} else {{
                    self.add_edge_if_absent(existing, from_gss, tok_sppf);
                }}
            }}
            std::mem::swap(&mut self.frontier, &mut self.next_frontier);
            self.reset_step_caches();
            for i in 0..self.frontier.len() {{
                let w = self.frontier[i];
                self.seed_node_all_edges(w, next_col);
            }}
        }}

        fn reseed_for_recovery(&mut self, cur_col: u16) {{
            for &w in &self.frontier {{
                let st = self.gss[w as usize].state as usize;
                self.state_to_gss[st] = NONE;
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
        let (start, end, found_disp) = if let Some(tok_idx) = nt_get(tokens, non_trivia, pos) {{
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
{err_row_loop}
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
            let s = nt_get(tokens, non_trivia, left)
                .and_then(|ti| tokens.get(ti as usize))
                .map_or(source.len() as u32, |t| t.start);
            let e = nt_get(tokens, non_trivia, right - 1)
                .and_then(|ti| tokens.get(ti as usize))
                .map_or(s, |t| t.end);
            (s, e.max(s))
        }} else {{
            let pos_byte = nt_get(tokens, non_trivia, left)
                .and_then(|ti| tokens.get(ti as usize))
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
        sppf_families: &[SppfFamilyEntry],
        sppf_children: &[u32],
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
            sppf_families,
            sppf_children,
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
        sppf_families: &[SppfFamilyEntry],
        sppf_children: &[u32],
        visited: &mut [bool],
        visiting: &mut [bool],
        visited_eps: &mut [bool],
    ) -> Option<ParseError> {{
        let idx = sppf_id as usize;
        if visiting[idx] {{
            if let SppfNode::NonTerm {{ nt, left, right, .. }} = &sppf[idx] {{
                return Some(make_ambiguous_error(
                    source,
                    tokens,
                    non_trivia,
                    *nt,
                    *left as usize,
                    *right as usize,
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
                if let Some(err) = find_ambiguity_eps(
                    *eps_id,
                    *pos as usize,
                    source,
                    tokens,
                    non_trivia,
                    visited_eps,
                ) {{
                    return Some(err);
                }}
            }}
            SppfNode::NonTerm {{
                nt,
                left,
                right,
                first_family,
                family_count,
                ..
            }} => {{
                if *family_count > 1 {{
                    return Some(make_ambiguous_error(
                        source,
                        tokens,
                        non_trivia,
                        *nt,
                        *left as usize,
                        *right as usize,
                    ));
                }}
                if *first_family != NONE {{
                    let fam = sppf_families[*first_family as usize];
                    let s = fam.children_start as usize;
                    let e = s + fam.children_len as usize;
                    for &child in &sppf_children[s..e] {{
                        if let Some(err) = find_ambiguity_sppf(
                            child,
                            source,
                            tokens,
                            non_trivia,
                            sppf,
                            sppf_families,
                            sppf_children,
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

    fn compute_best_families(
        sppf: &[SppfNode],
        sppf_families: &[SppfFamilyEntry],
        sppf_children: &[u32],
    ) -> Vec<Option<(u32, u32)>> {{
        let mut best: Vec<Option<(u32, u32)>> = vec![None; sppf.len()];
        for (id, node) in sppf.iter().enumerate() {{
            if matches!(node, SppfNode::Token {{ .. }} | SppfNode::Eps {{ .. }}) {{
                best[id] = Some((1, 0));
            }}
        }}

        loop {{
            let mut changed = false;
            for (id, node) in sppf.iter().enumerate() {{
                let SppfNode::NonTerm {{ first_family, .. }} = node else {{
                    continue;
                }};
                let mut f = *first_family;
                while f != NONE {{
                    let fam = sppf_families[f as usize];
                    let s = fam.children_start as usize;
                    let e = s + fam.children_len as usize;
                    let mut max_child_h = 0u32;
                    let mut all_ready = true;
                    for &c in &sppf_children[s..e] {{
                        if let Some((ch, _)) = best[c as usize] {{
                            max_child_h = max_child_h.max(ch);
                        }} else {{
                            all_ready = false;
                            break;
                        }}
                    }}
                    if all_ready {{
                        let cand_h = max_child_h.saturating_add(1);
                        let is_better = match best[id] {{
                            None => true,
                            Some((cur_h, cur_fam)) => {{
                                cand_h < cur_h
                                    || (cand_h == cur_h
                                        && fam.prod_id < sppf_families[cur_fam as usize].prod_id)
                            }}
                        }};
                        if is_better {{
                            best[id] = Some((cand_h, f));
                            changed = true;
                        }}
                    }}
                    f = fam.next;
                }}
            }}
            if !changed {{
                break;
            }}
        }}

        best
    }}

    fn collect_partial_derivations(
        gss: &[GssNode],
        gss_edges: &[GssEdgeEntry],
        frontier: &[u32],
    ) -> Vec<u32> {{
        let Some(&best_w) = frontier
            .iter()
            .max_by_key(|&&w| (gss[w as usize].pos, gss[w as usize].edge_count, w))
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
            let mut e = gss[u as usize].first_edge;
            while e != NONE {{
                let edge = gss_edges[e as usize];
                let v = edge.to;
                if !seen[v as usize] {{
                    seen[v as usize] = true;
                    next_towards_w[v as usize] = Some((u, edge.sppf));
                    q.push_back(v);
                }}
                e = edge.next;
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

    fn materialize_sppf_unambiguous(
        sppf_id: u32,
        sppf: &[SppfNode],
        sppf_families: &[SppfFamilyEntry],
        sppf_children: &[u32],
        mark_stack: &mut Vec<u32>,
        builder: &mut TreeBuilder<'_>,
    ) {{
        match &sppf[sppf_id as usize] {{
            SppfNode::Token {{ tok_idx }} => {{
                builder.push_token(*tok_idx, FieldId::{none_fld});
            }}
            SppfNode::Eps {{ eps_id, .. }} => {{
                materialize_eps(*eps_id, mark_stack, builder);
            }}
            SppfNode::NonTerm {{ first_family, .. }} => {{
                let fam_id = *first_family;
                if fam_id == NONE {{
                    return;
                }}
                let fam = sppf_families[fam_id as usize];
                let prod = PRODS[fam.prod_id as usize];
                let lhs_mark = builder.mark();
                let c_start = fam.children_start as usize;
                let c_len = fam.children_len as usize;
                if prod.slots_len == 0 {{
                    for i in 0..c_len {{
                        let child = sppf_children[c_start + i];
                        materialize_sppf_unambiguous(
                            child,
                            sppf,
                            sppf_families,
                            sppf_children,
                            mark_stack,
                            builder,
                        );
                    }}
                    if let Some(nk) = prod.node_kind {{
                        builder.wrap(lhs_mark, nk);
                    }}
                }} else {{
                    let base = mark_stack.len();
                    for i in 0..c_len {{
                        mark_stack.push(builder.mark());
                        let child = sppf_children[c_start + i];
                        materialize_sppf_unambiguous(
                            child,
                            sppf,
                            sppf_families,
                            sppf_children,
                            mark_stack,
                            builder,
                        );
                    }}
                    apply_prod_recipe(prod, lhs_mark, &mark_stack[base..], builder);
                    mark_stack.truncate(base);
                }}
            }}
        }}
    }}

    fn materialize_sppf(
        sppf_id: u32,
        sppf: &[SppfNode],
        sppf_families: &[SppfFamilyEntry],
        sppf_children: &[u32],
        best_fam: Option<&[Option<(u32, u32)>]>,
        mark_stack: &mut Vec<u32>,
        builder: &mut TreeBuilder<'_>,
    ) {{
        match &sppf[sppf_id as usize] {{
            SppfNode::Token {{ tok_idx }} => {{
                builder.push_token(*tok_idx, FieldId::{none_fld});
            }}
            SppfNode::Eps {{ eps_id, .. }} => {{
                materialize_eps(*eps_id, mark_stack, builder);
            }}
            SppfNode::NonTerm {{ first_family, .. }} => {{
                let fam_id = match best_fam {{
                    Some(best) => match best[sppf_id as usize] {{
                        Some((_, idx)) => idx,
                        None => return,
                    }},
                    None => *first_family,
                }};
                if fam_id == NONE {{
                    return;
                }}
                let fam = sppf_families[fam_id as usize];
                let prod = PRODS[fam.prod_id as usize];
                let lhs_mark = builder.mark();
                let c_start = fam.children_start as usize;
                let c_len = fam.children_len as usize;
                if prod.slots_len == 0 {{
                    for i in 0..c_len {{
                        let child = sppf_children[c_start + i];
                        materialize_sppf(
                            child,
                            sppf,
                            sppf_families,
                            sppf_children,
                            best_fam,
                            mark_stack,
                            builder,
                        );
                    }}
                    if let Some(nk) = prod.node_kind {{
                        builder.wrap(lhs_mark, nk);
                    }}
                }} else {{
                    let base = mark_stack.len();
                    for i in 0..c_len {{
                        mark_stack.push(builder.mark());
                        let child = sppf_children[c_start + i];
                        materialize_sppf(
                            child,
                            sppf,
                            sppf_families,
                            sppf_children,
                            best_fam,
                            mark_stack,
                            builder,
                        );
                    }}
                    apply_prod_recipe(prod, lhs_mark, &mark_stack[base..], builder);
                    mark_stack.truncate(base);
                }}
            }}
        }}
    }}

    fn materialize_eps(
        eps_id: u32,
        mark_stack: &mut Vec<u32>,
        builder: &mut TreeBuilder<'_>,
    ) {{
        let node = EPS_NODES[eps_id as usize];
        if node.families_len == 0 {{
            return;
        }}
        let fam = EPS_FAMILIES[node.families_start as usize];
        let prod = PRODS[fam.prod_id as usize];
        let lhs_mark = builder.mark();
        let start = fam.children_start as usize;
        let len = fam.children_len as usize;
        if prod.slots_len == 0 {{
            for i in 0..len {{
                let child_eps = EPS_CHILD_POOL[start + i];
                materialize_eps(child_eps, mark_stack, builder);
            }}
            if let Some(nk) = prod.node_kind {{
                builder.wrap(lhs_mark, nk);
            }}
        }} else {{
            let base = mark_stack.len();
            for i in 0..len {{
                mark_stack.push(builder.mark());
                let child_eps = EPS_CHILD_POOL[start + i];
                materialize_eps(child_eps, mark_stack, builder);
            }}
            apply_prod_recipe(prod, lhs_mark, &mark_stack[base..], builder);
            mark_stack.truncate(base);
        }}
    }}

    #[inline(always)]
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
            for &(slot_u16, field) in &SLOTS[s_start..s_end] {{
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
                builder.tag_range(start, end, field);
            }}
        }}
        if let Some(nk) = prod.node_kind {{
            builder.wrap(lhs_mark, nk);
        }}
    }}

    #[inline(always)]
    fn nt_len(tokens: &[Token], non_trivia: &[u32]) -> usize {{
        if HAS_TRIVIA {{
            non_trivia.len().saturating_sub(1)
        }} else {{
            tokens.len().saturating_sub(1)
        }}
    }}

    #[inline(always)]
    fn nt_at(non_trivia: &[u32], pos: usize) -> u32 {{
        if HAS_TRIVIA {{
            non_trivia[pos]
        }} else {{
            pos as u32
        }}
    }}

    #[inline(always)]
    fn nt_get(tokens: &[Token], non_trivia: &[u32], pos: usize) -> Option<u32> {{
        let len = nt_len(tokens, non_trivia);
        if pos < len {{
            Some(nt_at(non_trivia, pos))
        }} else {{
            None
        }}
    }}

    #[inline(always)]
    fn col_at(tokens: &[Token], non_trivia: &[u32], pos: usize) -> u16 {{
        let ti = nt_at(non_trivia, pos) as usize;
        tokens[ti].kind.as_u16()
    }}

    enum DetResult<'src> {{
        Done(Tree<'src>),
        Fallback(Vec<Token>, Vec<bool>),
    }}

    fn try_parse_deterministic<'src>(
        source: &'src str,
        tokens: Vec<Token>,
        trivia_mask: Vec<bool>,
        non_trivia: &[u32],
    ) -> DetResult<'src> {{
        let len = nt_len(&tokens, non_trivia);
        let mut builder = if HAS_CONFLICTS {{
            TreeBuilder::new_with_cap_and_sentinels(source, tokens, trivia_mask, 64, 1)
        }} else {{
            TreeBuilder::new_with_sentinels(source, tokens, trivia_mask, 1)
        }};
        let mut stack: Vec<(u32, u32)> = Vec::with_capacity(64);
        stack.push((0, 0));
        let mut det_marks: Vec<u32> = Vec::new();
        let mut eps_marks: Vec<u32> = Vec::new();
        let mut pos = 0usize;
        let mut state = 0u32;
        let mut reduce_streak = 0usize;
        let max_streak = PRODS.len().saturating_add(16);
        let mut col = builder.token(nt_at(non_trivia, 0)).kind.as_u16();
        let mut raw = action_raw(state, col);

        loop {{
            let tag = raw & !ACTION_PAYLOAD_MASK;
            let payload = (raw & ACTION_PAYLOAD_MASK) as u32;
            match tag {{
                ACTION_SHIFT => {{
                    if pos >= len {{
                        let (t, m) = builder.into_tokens();
                        return DetResult::Fallback(t, m);
                    }}
                    let mark = builder.mark();
                    builder.push_token(nt_at(non_trivia, pos), FieldId::{none_fld});
                    stack.push((payload, mark));
                    state = payload;
                    pos += 1;
                    reduce_streak = 0;
                    col = builder.token(nt_at(non_trivia, pos)).kind.as_u16();
                    raw = action_raw(state, col);
                }}
                ACTION_UNIT => {{
                    let slen = stack.len();
                    if slen < 2 {{
                        let (t, m) = builder.into_tokens();
                        return DetResult::Fallback(t, m);
                    }}
                    let base_state = stack[slen - 2].0;
                    let mut rn_id = payload;
                    loop {{
                        reduce_streak += 1;
                        if reduce_streak > max_streak {{
                            let (t, m) = builder.into_tokens();
                            return DetResult::Fallback(t, m);
                        }}
                        let lhs = RN_REDUCTIONS[rn_id as usize].lhs;
                        let Some(goto_state) = goto(base_state, lhs) else {{
                            let (t, m) = builder.into_tokens();
                            return DetResult::Fallback(t, m);
                        }};
                        state = goto_state;
                        raw = action_raw(state, col);
                        if (raw & !ACTION_PAYLOAD_MASK) != ACTION_UNIT {{
                            break;
                        }}
                        rn_id = (raw & ACTION_PAYLOAD_MASK) as u32;
                    }}
                    stack[slen - 1].0 = state;
                }}
                ACTION_REDUCE => {{
                    reduce_streak += 1;
                    if reduce_streak > max_streak {{
                        let (t, m) = builder.into_tokens();
                        return DetResult::Fallback(t, m);
                    }}
                    let rn = RN_REDUCTIONS[payload as usize];
                    let prod = PRODS[rn.prod_id as usize];
                    if rn.pop_len == 1 && rn.eps_tail_len == 0 && prod.slots_len == 0 {{
                        let slen = stack.len();
                        if slen < 2 {{
                            let (t, m) = builder.into_tokens();
                            return DetResult::Fallback(t, m);
                        }}
                        if let Some(nk) = prod.node_kind {{
                            builder.wrap(stack[slen - 1].1, nk);
                        }}
                        let Some(goto_state) = goto(stack[slen - 2].0, rn.lhs) else {{
                            let (t, m) = builder.into_tokens();
                            return DetResult::Fallback(t, m);
                        }};
                        stack[slen - 1].0 = goto_state;
                        state = goto_state;
                        raw = action_raw(state, col);
                    }} else {{
                        let pop_len = rn.pop_len as usize;
                        if stack.len() <= pop_len {{
                            let (t, m) = builder.into_tokens();
                            return DetResult::Fallback(t, m);
                        }}
                        let base = stack.len() - pop_len;
                        let lhs_mark = if pop_len > 0 {{
                            stack[base].1
                        }} else {{
                            builder.mark()
                        }};
                        if prod.slots_len == 0 && rn.eps_tail_len == 0 {{
                            if let Some(nk) = prod.node_kind {{
                                builder.wrap(lhs_mark, nk);
                            }}
                        }} else if rn.eps_tail_len == 0 {{
                            let s_start = prod.slots_start as usize;
                            let s_end = s_start + prod.slots_len as usize;
                            for &(slot_u16, field) in &SLOTS[s_start..s_end] {{
                                let slot_i = slot_u16 as usize;
                                let start = if slot_i < pop_len {{
                                    stack[base + slot_i].1
                                }} else {{
                                    builder.pending_len() as u32
                                }};
                                let end = if slot_i + 1 < pop_len {{
                                    stack[base + slot_i + 1].1
                                }} else {{
                                    builder.pending_len() as u32
                                }};
                                builder.tag_range(start, end, field);
                            }}
                            if let Some(nk) = prod.node_kind {{
                                builder.wrap(lhs_mark, nk);
                            }}
                        }} else {{
                            det_marks.clear();
                            for item in &stack[base..] {{
                                det_marks.push(item.1);
                            }}
                            let t_start = rn.eps_tail_start as usize;
                            let t_end = t_start + rn.eps_tail_len as usize;
                            for &eps_id in &EPS_TAIL_POOL[t_start..t_end] {{
                                det_marks.push(builder.mark());
                                materialize_eps(eps_id, &mut eps_marks, &mut builder);
                            }}
                            apply_prod_recipe(prod, lhs_mark, &det_marks, &mut builder);
                        }}
                        stack.truncate(base);
                        let top_state = stack.last().map_or(0, |&(s, _)| s);
                        let Some(goto_state) = goto(top_state, rn.lhs) else {{
                            let (t, m) = builder.into_tokens();
                            return DetResult::Fallback(t, m);
                        }};
                        stack.push((goto_state, lhs_mark));
                        state = goto_state;
                        raw = action_raw(state, col);
                    }}
                }}
                ACTION_ACCEPT => {{
                    return DetResult::Done(builder.finish_top());
                }}
                _ => {{
                    let (t, m) = builder.into_tokens();
                    return DetResult::Fallback(t, m);
                }}
            }}
        }}
    }}

    pub(super) fn parse_tokens<'src>(
        source: &'src str,
        mut tokens: Vec<Token>,
        mut trivia_mask: Vec<bool>,
        non_trivia: &[u32],
    ) -> Result<Tree<'src>, ParseError> {{
        if !HAS_AMBIGUOUS_EPS {{
            match try_parse_deterministic(source, tokens, trivia_mask, non_trivia) {{
                DetResult::Done(tree) => return Ok(tree),
                DetResult::Fallback(t, m) => {{
                    tokens = t;
                    trivia_mask = m;
                }}
            }}
        }}

        let total_toks = nt_len(&tokens, non_trivia);
        let mut engine = GlrEngine::new(total_toks);
        let mut pos = 0usize;
        let mut cur_col = col_at(&tokens, non_trivia, 0);
        engine.seed_node_all_edges(0, cur_col);

        loop {{
            engine.process_reductions(pos, cur_col);
            if pos >= total_toks {{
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

            let tok_idx = nt_at(non_trivia, pos);
            let next_col = col_at(&tokens, non_trivia, pos + 1);
            engine.perform_shifts(pos, tok_idx, next_col);
            pos += 1;
            cur_col = next_col;
        }}

        if let Some(root_sppf) = engine.accepted_sppf {{
            if (HAS_AMBIGUOUS_EPS || engine.any_ambiguous_family)
                && let Some(err) = find_ambiguity(
                    source,
                    &tokens,
                    non_trivia,
                    &engine.sppf,
                    &engine.sppf_families,
                    &engine.sppf_children,
                    root_sppf,
                )
            {{
                return Err(err);
            }}
            let mut builder = TreeBuilder::new_with_sentinels(source, tokens, trivia_mask, 1);
            let mut mark_stack = Vec::with_capacity(16);
            materialize_sppf_unambiguous(
                root_sppf,
                &engine.sppf,
                &engine.sppf_families,
                &engine.sppf_children,
                &mut mark_stack,
                &mut builder,
            );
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
        let total_toks = nt_len(&tokens, non_trivia);
        let mut engine = GlrEngine::new(total_toks);
        let mut pos = 0usize;
        let mut cur_col = col_at(&tokens, non_trivia, 0);
        let mut skipped_tokens: Vec<u32> = Vec::new();
        engine.seed_node_all_edges(0, cur_col);

        loop {{
            engine.process_reductions(pos, cur_col);
            if pos >= total_toks {{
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
                skipped_tokens.push(nt_at(non_trivia, pos));
                pos += 1;
                cur_col = col_at(&tokens, non_trivia, pos);
                engine.reseed_for_recovery(cur_col);
                continue;
            }}

            let tok_idx = nt_at(non_trivia, pos);
            let next_col = col_at(&tokens, non_trivia, pos + 1);
            engine.perform_shifts(pos, tok_idx, next_col);
            pos += 1;
            cur_col = next_col;
        }}

        if pos >= total_toks {{
            if let Some(root_sppf) = engine.accepted_sppf {{
                let maybe_ambig = HAS_AMBIGUOUS_EPS || engine.any_ambiguous_family;
                if maybe_ambig {{
                    if let Some(err) = find_ambiguity(
                        source,
                        &tokens,
                        non_trivia,
                        &engine.sppf,
                        &engine.sppf_families,
                        &engine.sppf_children,
                        root_sppf,
                    ) {{
                        if errors.len() < max_errors {{
                            errors.push(err);
                        }}
                    }}
                }}
                let best_fam = if maybe_ambig {{
                    Some(compute_best_families(
                        &engine.sppf,
                        &engine.sppf_families,
                        &engine.sppf_children,
                    ))
                }} else {{
                    None
                }};
                let mut builder = TreeBuilder::new_with_sentinels(source, tokens, trivia_mask, 1);
                let mut mark_stack = Vec::with_capacity(16);
                for &tok_idx in &skipped_tokens {{
                    let m = builder.mark();
                    builder.push_token(tok_idx, FieldId::{none_fld});
                    builder.wrap(m, NodeKind::{err_nk});
                }}
                materialize_sppf(
                    root_sppf,
                    &engine.sppf,
                    &engine.sppf_families,
                    &engine.sppf_children,
                    best_fam.as_deref(),
                    &mut mark_stack,
                    &mut builder,
                );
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

        let best_fam = if HAS_AMBIGUOUS_EPS || engine.any_ambiguous_family {{
            Some(compute_best_families(
                &engine.sppf,
                &engine.sppf_families,
                &engine.sppf_children,
            ))
        }} else {{
            None
        }};
        let mut builder = TreeBuilder::new_with_sentinels(source, tokens, trivia_mask, 1);
        let mut mark_stack = Vec::with_capacity(16);
        for sppf_id in collect_partial_derivations(&engine.gss, &engine.gss_edges, &engine.frontier) {{
            materialize_sppf(
                sppf_id,
                &engine.sppf,
                &engine.sppf_families,
                &engine.sppf_children,
                best_fam.as_deref(),
                &mut mark_stack,
                &mut builder,
            );
        }}
        for &tok_idx in &skipped_tokens {{
            let m = builder.mark();
            builder.push_token(tok_idx, FieldId::{none_fld});
            builder.wrap(m, NodeKind::{err_nk});
        }}
        if pos < total_toks {{
            let err_mark = builder.mark();
            while pos < total_toks {{
                builder.push_token(nt_at(non_trivia, pos), FieldId::{none_fld});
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
        "    let mut non_trivia = Vec::with_capacity(trivia_mask.len() + 1);
    for (i, &is_t) in trivia_mask.iter().enumerate() {
        if !is_t {
            non_trivia.push(i as u32);
        }
    }
    non_trivia.push((tokens.len() - 1) as u32);"
    } else {
        "    let non_trivia: [u32; 0] = [];"
    };

    writeln!(
        out,
        "#[allow(dead_code)]
pub fn parse<'src>(source: &'src str) -> Result<Parsed<'src>, ParseError> {{
    let (tokens, trivia_mask) = Lexer::tokenize_with_sentinels::<1>(source)?;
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
        Lexer::tokenize_recovering_with_sentinels::<1>(source, options.max_errors);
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
    if values.is_empty() {
        writeln!(out, "    const {name}: &[u32] = &[];").ok();
        return;
    }
    writeln!(out, "    const {name}: &[u32] = &[").ok();
    for (i, &v) in values.iter().enumerate() {
        if i % 20 == 0 {
            out.push_str("        ");
        }
        write!(out, "{v},").ok();
        if i % 20 == 19 || i + 1 == values.len() {
            out.push('\n');
        } else {
            out.push(' ');
        }
    }
    writeln!(out, "    ];").ok();
}

fn emit_u16_array(out: &mut String, name: &str, values: &[u16]) {
    if values.is_empty() {
        writeln!(out, "    const {name}: &[u16] = &[];").ok();
        return;
    }
    writeln!(out, "    const {name}: &[u16] = &[").ok();
    for (i, &v) in values.iter().enumerate() {
        if i % 20 == 0 {
            out.push_str("        ");
        }
        write!(out, "{v},").ok();
        if i % 20 == 19 || i + 1 == values.len() {
            out.push('\n');
        } else {
            out.push(' ');
        }
    }
    writeln!(out, "    ];").ok();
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

    #[test]
    fn emits_empty_grammar_and_long_rhs_conflict_glr_heap_prefix() {
        let dir = tempfile::tempdir().expect("tempdir");

        // 1. Minimal empty grammar compiles cleanly under -D warnings and parses "".
        let (empty_compiled, empty_emitted) = compile_and_emit("start empty = ;", EngineKind::Glr);
        rustc_check_lib_and_empty_bin(dir.path(), &empty_emitted, "glr_empty");
        let empty_out = run_driver(
            dir.path(),
            &empty_emitted,
            r#"
fn main() {
    let p = parse("").expect("empty parses");
    assert_eq!(p.tree().format_sexpr(), "(Empty)");
    assert!(parse("x").is_err());
    println!("{}", p.tree().format_sexpr());
}
"#,
            "glr_empty",
        );
        assert_eq!(
            empty_out.trim(),
            format_sexpr(
                &interp_parse(&empty_compiled, "").unwrap(),
                &empty_compiled.hir,
                &empty_compiled.schema
            )
        );

        // 2. Grammar with an IELR shift/reduce conflict (`ACTION_MULTI` after "a" "b") that forces
        // deterministic fast-path bailout via `into_tokens()` into `GlrEngine`, combined with a
        // 10-symbol RHS (`pop_len == 10 > 8`) exercising `SmallPrefix::Heap`.
        let long_conflict_grammar = r#"
            use std.ws.WHITESPACE
            skip WHITESPACE

            start doc = "a" p:"b" "z" "1" tail:long -> One
                      | "a" q     "z" "2" tail:long -> Two ;
            q = "b" ;
            long = "1" "2" "3" "4" "5" "6" "7" "8" "9" "10" ;
        "#;
        let (lc_compiled, lc_emitted) = compile_and_emit(long_conflict_grammar, EngineKind::Glr);
        rustc_check_lib_and_empty_bin(dir.path(), &lc_emitted, "glr_long_heap");
        let input_one = "a b z 1 1 2 3 4 5 6 7 8 9 10";
        let input_two = "a b z 2 1 2 3 4 5 6 7 8 9 10";
        let expected_one = format_sexpr(
            &interp_parse(&lc_compiled, input_one).unwrap(),
            &lc_compiled.hir,
            &lc_compiled.schema,
        );
        let expected_two = format_sexpr(
            &interp_parse(&lc_compiled, input_two).unwrap(),
            &lc_compiled.hir,
            &lc_compiled.schema,
        );
        let driver = format!(
            r#"
fn main() {{
    let p1 = parse({input_one:?}).expect("branch one parses");
    assert_eq!(p1.tree().format_sexpr(), {expected_one:?});
    let p2 = parse({input_two:?}).expect("branch two parses");
    assert_eq!(p2.tree().format_sexpr(), {expected_two:?});
    let err = parse("a b z 9").unwrap_err();
    assert_eq!(err.code, "E_PARSE_UNEXPECTED");
}}
"#
        );
        run_driver(dir.path(), &lc_emitted, &driver, "glr_long_heap");
    }
}
