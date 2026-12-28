use std::fmt::Write;

use crate::arena::Idx;
use crate::emit::symbols::{Language, string_literal};
use crate::hir::ExtentDir;
use crate::plan::{
    CompiledGrammar, GLR_ACTION_ERROR, GLR_ACTION_PAYLOAD_MASK, GLR_ACTION_TAG_SHIFT,
    GlrEpsResolution, GlrPlan,
};
use crate::schema::TreeRecipe;

use super::lr_compress::CombTable;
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
    let has_ambiguous_eps = plan.has_unresolved_eps;
    let has_disambig = plan.has_disambig;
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
    use super::{{Builder, Edge, FieldId, NodeKind, ParseError, ParseReport, Reducer, Token, TokenKind, TreeBuilder}};"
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
    const HAS_DISAMBIG: bool = {};
    const HAS_CONFLICTS: bool = {};
    const HAS_TRIVIA: bool = {};
    const NONE: u32 = u32::MAX;",
        plan.num_states,
        plan.num_terminals,
        plan.num_nonterminals,
        eof_col,
        has_ambiguous_eps,
        has_disambig,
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
        let flat_action: Vec<u32> = if use_u16_action {
            plan.action
                .iter()
                .map(|&raw| {
                    let (tag, payload) = encode_action_tag(raw);
                    (tag << 13) | payload
                })
                .collect()
        } else {
            plan.action
                .iter()
                .map(|&raw| {
                    let (tag, payload) = encode_action_tag(raw);
                    (tag << GLR_ACTION_TAG_SHIFT) | payload
                })
                .collect()
        };
        let act_comb = CombTable::build(
            &flat_action,
            plan.num_states as usize,
            plan.num_terminals as usize,
            0,
        );
        act_comb.emit_consts(out, "    ", "ACT", use_u16_action);

        let goto_default = if use_u16_goto {
            u16::MAX as u32
        } else {
            u32::MAX
        };
        let flat_goto: Vec<u32> = if use_u16_goto {
            plan.goto
                .iter()
                .map(|&v| if v == u32::MAX { goto_default } else { v })
                .collect()
        } else {
            plan.goto.clone()
        };
        let goto_comb = CombTable::build(
            &flat_goto,
            plan.num_states as usize,
            plan.num_nonterminals as usize,
            goto_default,
        );
        goto_comb.emit_consts(out, "    ", "GOTO", use_u16_goto);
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

    let mut col_has_multi = vec![false; plan.num_terminals as usize];
    if has_conflicts {
        let num_terms = plan.num_terminals as usize;
        for s in 0..plan.num_states as usize {
            let row = s * num_terms;
            for (c, has_m) in col_has_multi.iter_mut().enumerate() {
                if !*has_m && (plan.action[row + c] >> GLR_ACTION_TAG_SHIFT) == 4 {
                    *has_m = true;
                }
            }
        }
    }
    write!(out, "    const COL_HAS_MULTI: &[bool] = &[").ok();
    for (i, &b) in col_has_multi.iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        out.push_str(if b { "true" } else { "false" });
    }
    writeln!(out, "];").ok();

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

    if has_disambig {
        write!(out, "    const PROD_RANK: &[i8] = &[").ok();
        for (i, &r) in plan.prod_rank.iter().enumerate() {
            if i > 0 {
                out.push_str(", ");
            }
            write!(out, "{r}").ok();
        }
        writeln!(out, "];").ok();

        write!(out, "    const PROD_EXTENT: &[(u16, u8, u32)] = &[").ok();
        for (i, ext) in plan.prod_extent.iter().enumerate() {
            if i > 0 {
                out.push_str(", ");
            }
            match ext {
                None => out.push_str("(0, 0, 0)"),
                Some(e) => {
                    let dir_u8 = match e.dir {
                        ExtentDir::Longest => 1u8,
                        ExtentDir::Shortest => 2u8,
                    };
                    write!(out, "({}, {dir_u8}, {})", e.slot, e.field.as_u32()).ok();
                }
            }
        }
        writeln!(out, "];").ok();
    } else {
        writeln!(out, "    const PROD_RANK: &[i8] = &[];").ok();
        writeln!(out, "    const PROD_EXTENT: &[(u16, u8, u32)] = &[];").ok();
    }

    write!(out, "    const EPS_AMBIGUOUS: &[bool] = &[").ok();
    for (i, res) in plan.eps_resolution.iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        out.push_str(if matches!(res, GlrEpsResolution::Ambiguous) {
            "true"
        } else {
            "false"
        });
    }
    writeln!(out, "];").ok();
    emit_u16_array(out, "EPS_CHOICE", &plan.eps_recovery_choice);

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
        (
            "        let s = state as usize;
        let c = col as usize;
        if s >= NUM_STATES || c >= NUM_TERMINALS {
            return ACTION_ERROR;
        }
        let row = ACT_ROW[s] as usize;
        let idx = (ACT_BASE[row] as isize + c as isize) as usize;
        if idx < ACT_CHECK.len() && ACT_CHECK[idx] as usize == row {
            ACT_DATA[idx]
        } else {
            ACTION_ERROR
        }"
            .to_string(),
            "        let s = state as usize;
        let n = nt as usize;
        if s >= NUM_STATES || n >= NUM_NONTERMINALS {
            return None;
        }
        let row = GOTO_ROW[s] as usize;
        let idx = (GOTO_BASE[row] as isize + n as isize) as usize;
        if idx < GOTO_CHECK.len() && GOTO_CHECK[idx] as usize == row {
            Some(GOTO_DATA[idx] as u32)
        } else {
            None
        }"
            .to_string(),
            "            if (state as usize) < NUM_STATES {
                for col in 0..NUM_TERMINALS {
                    let raw = action_raw(state, col as u16);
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
        non_linear: bool,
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
            pos: u32,
        }},
        Eps {{
            eps_id: u32,
            pos: u32,
        }},
        DetSlice {{
            start: u32,
            end: u32,
            left: u32,
            right: u32,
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

    #[derive(Clone, Copy)]
    struct DetFrame {{
        state: u32,
        mark: u32,
        tok_pos: u32,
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
        fn reverse(&mut self) {{
            match self {{
                Self::Inline {{ buf, len }} => buf[..*len as usize].reverse(),
                Self::Heap(v) => v.reverse(),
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
        accepted_sppf: Option<u32>,
        any_ambiguous_family: bool,
        det_base_len: usize,
        det_base_gss: u32,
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
                non_linear: false,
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
                accepted_sppf: None,
                any_ambiguous_family: false,
                det_base_len: 0,
                det_base_gss: NONE,
            }}
        }}

        #[inline]
        fn reset_step_caches(&mut self) {{
            self.shift_queue.clear();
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

        fn intern_nonterm(
            &mut self,
            nt: u32,
            left: u32,
            right: u32,
            prod_id: u32,
            cand: &[u32],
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
        fn alloc_token(&mut self, tok_idx: u32, pos: u32) -> u32 {{
            let id = self.sppf.len() as u32;
            self.sppf.push(SppfNode::Token {{ tok_idx, pos }});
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

        #[inline]
        fn ensure_det_edge(&mut self, node: u32, det_stack: &[DetFrame], orig_pending_len: u32) {{
            if node == self.det_base_gss && self.det_base_len > 0 {{
                self.pull_det_frame(det_stack, orig_pending_len);
            }}
        }}

        #[cold]
        fn pull_det_frame(&mut self, det_stack: &[DetFrame], orig_pending_len: u32) {{
            let cur_idx = self.det_base_len;
            let prev_idx = cur_idx - 1;
            let cur_frame = det_stack[cur_idx];
            let prev_frame = det_stack[prev_idx];
            let start = cur_frame.mark;
            let end = if cur_idx + 1 < det_stack.len() {{
                det_stack[cur_idx + 1].mark
            }} else {{
                orig_pending_len
            }};
            let sppf_id = self.sppf.len() as u32;
            self.sppf.push(SppfNode::DetSlice {{
                start,
                end,
                left: prev_frame.tok_pos,
                right: cur_frame.tok_pos,
            }});
            let prev_gss = self.gss.len() as u32;
            self.gss.push(GssNode {{
                state: prev_frame.state,
                pos: prev_frame.tok_pos,
                first_edge: NONE,
                last_edge: NONE,
                edge_count: 0,
                cont_epoch: 0,
                first_cont: NONE,
                non_linear: false,
            }});
            let anchor_gss = self.det_base_gss;
            let eid = self.gss_edges.len() as u32;
            self.gss_edges.push(GssEdgeEntry {{
                to: prev_gss,
                sppf: sppf_id,
                next: NONE,
            }});
            let anchor = &mut self.gss[anchor_gss as usize];
            if anchor.first_edge == NONE {{
                anchor.first_edge = eid;
            }} else {{
                self.gss_edges[anchor.last_edge as usize].next = eid;
            }}
            anchor.last_edge = eid;
            anchor.edge_count += 1;
            self.det_base_len = prev_idx;
            self.det_base_gss = prev_gss;
        }}

        // Nodes are seeded once, in frontier order. Later edges can enable
        // reductions, but the shift targets depend on the state alone.
        fn seed_node_all_edges(
            &mut self,
            w: u32,
            raw: {action_ty},
            det_stack: &[DetFrame],
            orig_pending_len: u32,
        ) {{
            let tag = raw & !ACTION_PAYLOAD_MASK;
            let payload = (raw & ACTION_PAYLOAD_MASK) as u32;
            match tag {{
                ACTION_SHIFT => self.shift_queue.push((w, payload)),
                ACTION_ACCEPT => {{
                    self.ensure_det_edge(w, det_stack, orig_pending_len);
                    let first_edge = self.gss[w as usize].first_edge;
                    if self.accepted_sppf.is_none() && first_edge != NONE {{
                        self.accepted_sppf = Some(self.gss_edges[first_edge as usize].sppf);
                    }}
                }}
                ACTION_REDUCE | ACTION_UNIT => {{
                    if RN_REDUCTIONS[payload as usize].pop_len > 0 {{
                        self.ensure_det_edge(w, det_stack, orig_pending_len);
                    }}
                    let node = &self.gss[w as usize];
                    let first_edge = node.first_edge;
                    let edge_count = node.edge_count;
                    self.enqueue_node_reduction(w, payload, first_edge, edge_count);
                }}
                ACTION_MULTI => {{
                    for &sub_raw in conflict_slice(payload) {{
                        let sub_tag = sub_raw & !ACTION_PAYLOAD_MASK;
                        let sub_payload = (sub_raw & ACTION_PAYLOAD_MASK) as u32;
                        match sub_tag {{
                            ACTION_SHIFT => self.shift_queue.push((w, sub_payload)),
                            ACTION_ACCEPT => {{
                                self.ensure_det_edge(w, det_stack, orig_pending_len);
                                let first_edge = self.gss[w as usize].first_edge;
                                if self.accepted_sppf.is_none() && first_edge != NONE {{
                                    self.accepted_sppf =
                                        Some(self.gss_edges[first_edge as usize].sppf);
                                }}
                            }}
                            ACTION_REDUCE | ACTION_UNIT => {{
                                if RN_REDUCTIONS[sub_payload as usize].pop_len > 0 {{
                                    self.ensure_det_edge(w, det_stack, orig_pending_len);
                                }}
                                let node = &self.gss[w as usize];
                                let first_edge = node.first_edge;
                                let edge_count = node.edge_count;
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

        fn process_reductions(
            &mut self,
            cur_step: usize,
            cur_col: u16,
            det_stack: &[DetFrame],
            orig_pending_len: u32,
        ) {{
            let cur_step_u32 = cur_step as u32;
            while let Some(mut task) = self.reduction_queue.pop_front() {{
                let mut skip = false;
                while task.rem > 0 {{
                    let curr = task.node;
                    self.ensure_det_edge(curr, det_stack, orig_pending_len);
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

                let mut sppf_id = if left == cur_step_u32 {{
                    let eps_id = NT_TO_EPS[rn.lhs as usize];
                    self.intern_eps(eps_id, cur_step_u32)
                }} else {{
                    // The finished task owns its prefix. Put its children in
                    // grammar order in place, then borrow them for interning.
                    if rn.pop_len > 1 {{
                        task.prefix.reverse();
                    }}
                    if rn.eps_tail_len > 0 {{
                        let tail_start = rn.eps_tail_start as usize;
                        let tail_end = tail_start + rn.eps_tail_len as usize;
                        for idx in tail_start..tail_end {{
                            let eps_id = EPS_TAIL_POOL[idx];
                            let eps_sppf = self.intern_eps(eps_id, cur_step_u32);
                            task.prefix.push_in_place(eps_sppf);
                        }}
                    }}
                    self.intern_nonterm(rn.lhs, left, cur_step_u32, rn.prod_id, task.prefix.as_slice())
                }};

                let base_state = self.gss[base as usize].state;
                let mut lhs = rn.lhs;
                while let Some(goto_state) = goto(base_state, lhs) {{
                    let existing = self.state_to_gss[goto_state as usize];
                    if existing != NONE {{
                        if self.add_edge_if_absent(existing, base, sppf_id) {{
                            self.seed_new_edge(existing, base, sppf_id, cur_col);
                        }}
                        break;
                    }}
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
                        non_linear: false,
                    }});
                    self.state_to_gss[goto_state as usize] = w;
                    self.frontier.push(w);
                    let raw = action_raw(goto_state, cur_col);
                    // A fresh node has exactly one edge. Its sole unary
                    // reduction uses the same base and extent. Forward it
                    // only if it is FIFO-next, keeping every GSS node and
                    // forest family in case a later path merges here.
                    if matches!(raw & !ACTION_PAYLOAD_MASK, ACTION_REDUCE | ACTION_UNIT)
                        && self.reduction_queue.is_empty()
                        && left != cur_step_u32
                    {{
                        let next = RN_REDUCTIONS[(raw & ACTION_PAYLOAD_MASK) as usize];
                        if next.pop_len == 1 && next.eps_tail_len == 0 {{
                            lhs = next.lhs;
                            sppf_id = self.intern_nonterm(
                                lhs, left, cur_step_u32, next.prod_id, &[sppf_id],
                            );
                            continue;
                        }}
                    }}
                    self.seed_node_all_edges(w, raw, det_stack, orig_pending_len);
                    break;
                }}
            }}
        }}

        fn perform_shifts(&mut self, cur_step: usize, tok_idx: u32, next_col: u16) {{
            self.perform_shifts_no_seed(cur_step, tok_idx);
            self.seed_frontier(next_col, &[], 0);
        }}

        fn perform_shifts_no_seed(&mut self, cur_step: usize, tok_idx: u32) {{
            let tok_sppf = self.alloc_token(tok_idx, cur_step as u32);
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
                        non_linear: false,
                    }});
                    self.state_to_gss[target_state as usize] = nid;
                    self.next_frontier.push(nid);
                }} else {{
                    self.add_edge_if_absent(existing, from_gss, tok_sppf);
                }}
            }}
            std::mem::swap(&mut self.frontier, &mut self.next_frontier);
            self.reset_step_caches();
        }}

        #[inline]
        fn seed_frontier(
            &mut self,
            cur_col: u16,
            det_stack: &[DetFrame],
            orig_pending_len: u32,
        ) {{
            for i in 0..self.frontier.len() {{
                let w = self.frontier[i];
                let raw = action_raw(self.gss[w as usize].state, cur_col);
                self.seed_node_all_edges(w, raw, det_stack, orig_pending_len);
            }}
        }}

        fn reset_from_det_stack(
            &mut self,
            stack: &[DetFrame],
            orig_pending_len: u32,
            cur_col: u16,
        ) {{
            for &w in &self.frontier {{
                let st = self.gss[w as usize].state as usize;
                self.state_to_gss[st] = NONE;
            }}
            self.gss.clear();
            self.gss_edges.clear();
            self.sppf.clear();
            self.sppf_families.clear();
            self.sppf_children.clear();
            self.frontier.clear();
            self.next_frontier.clear();
            self.reduction_queue.clear();
            self.accepted_sppf = None;
            self.any_ambiguous_family = false;
            self.reset_step_caches();

            let top_idx = stack.len() - 1;
            let top_frame = stack[top_idx];
            self.gss.push(GssNode {{
                state: top_frame.state,
                pos: top_frame.tok_pos,
                first_edge: NONE,
                last_edge: NONE,
                edge_count: 0,
                cont_epoch: 0,
                first_cont: NONE,
                non_linear: false,
            }});
            self.det_base_len = top_idx;
            self.det_base_gss = 0;

            self.state_to_gss[top_frame.state as usize] = 0;
            self.frontier.push(0);
            self.seed_node_all_edges(0, action_raw(top_frame.state, cur_col), stack, orig_pending_len);
        }}

        fn extract_linear_chain(&mut self, start: u32, out: &mut Vec<(u32, u32, u32)>) -> bool {{
            out.clear();
            let stop_at = if self.det_base_gss == NONE {{
                0
            }} else {{
                self.det_base_gss
            }};
            let mut cur = start;
            let max_len = self.gss.len();
            while cur != stop_at {{
                let node = &self.gss[cur as usize];
                if node.non_linear || node.edge_count != 1 || out.len() >= max_len {{
                    self.gss[cur as usize].non_linear = true;
                    let mut mark = start;
                    for _ in 0..out.len() {{
                        self.gss[mark as usize].non_linear = true;
                        let eid = self.gss[mark as usize].first_edge;
                        mark = self.gss_edges[eid as usize].to;
                    }}
                    return false;
                }}
                let edge = self.gss_edges[node.first_edge as usize];
                out.push((node.state, node.pos, edge.sppf));
                cur = edge.to;
            }}
            out.reverse();
            true
        }}

        fn reseed_for_recovery(&mut self, cur_col: u16) {{
            for &w in &self.frontier {{
                let st = self.gss[w as usize].state as usize;
                self.state_to_gss[st] = NONE;
            }}
            self.reset_step_caches();
            self.reduction_queue.clear();
            self.accepted_sppf = None;
            self.seed_frontier(cur_col, &[], 0);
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

    #[inline]
    fn sppf_span(node: &SppfNode) -> (u32, u32) {{
        match node {{
            SppfNode::Token {{ pos, .. }} => (*pos, *pos + 1),
            SppfNode::Eps {{ pos, .. }} => (*pos, *pos),
            SppfNode::DetSlice {{ left, right, .. }} => (*left, *right),
            SppfNode::NonTerm {{ left, right, .. }} => (*left, *right),
        }}
    }}

    fn select_optimal_families(
        first_family: u32,
        family_count: u16,
        sppf: &[SppfNode],
        sppf_families: &[SppfFamilyEntry],
        sppf_children: &[u32],
        out: &mut Vec<u32>,
    ) {{
        out.clear();
        if first_family == NONE {{
            return;
        }}
        if family_count <= 1 || !HAS_DISAMBIG {{
            let mut f = first_family;
            while f != NONE {{
                out.push(f);
                f = sppf_families[f as usize].next;
            }}
            return;
        }}

        let mut max_rank = i8::MIN;
        let mut f = first_family;
        while f != NONE {{
            let fam = sppf_families[f as usize];
            let r = PROD_RANK[fam.prod_id as usize];
            if r > max_rank {{
                max_rank = r;
            }}
            f = fam.next;
        }}
        f = first_family;
        while f != NONE {{
            let fam = sppf_families[f as usize];
            if PROD_RANK[fam.prod_id as usize] == max_rank {{
                out.push(f);
            }}
            f = fam.next;
        }}
        if out.len() <= 1 {{
            return;
        }}

        let first_ext = PROD_EXTENT[sppf_families[out[0] as usize].prod_id as usize];
        if first_ext.1 == 0 {{
            return;
        }}
        let mut common_left = NONE;
        let mut best_len = if first_ext.1 == 1 {{ 0u32 }} else {{ u32::MAX }};
        for &fid in out.iter() {{
            let fam = sppf_families[fid as usize];
            let ext = PROD_EXTENT[fam.prod_id as usize];
            if ext.1 != first_ext.1 || ext.2 != first_ext.2 || ext.0 >= fam.children_len {{
                return;
            }}
            let child_id = sppf_children[fam.children_start as usize + ext.0 as usize];
            let (cl, cr) = sppf_span(&sppf[child_id as usize]);
            if common_left == NONE {{
                common_left = cl;
            }} else if common_left != cl {{
                return;
            }}
            let len = cr.saturating_sub(cl);
            if first_ext.1 == 1 {{
                if len > best_len {{
                    best_len = len;
                }}
            }} else if len < best_len {{
                best_len = len;
            }}
        }}

        let mut write = 0usize;
        for read in 0..out.len() {{
            let fid = out[read];
            let fam = sppf_families[fid as usize];
            let ext = PROD_EXTENT[fam.prod_id as usize];
            let child_id = sppf_children[fam.children_start as usize + ext.0 as usize];
            let (cl, cr) = sppf_span(&sppf[child_id as usize]);
            if cr.saturating_sub(cl) == best_len {{
                out[write] = fid;
                write += 1;
            }}
        }}
        out.truncate(write);
    }}

    #[allow(clippy::too_many_arguments)]
    fn resolve_strict_sppf(
        source: &str,
        tokens: &[Token],
        non_trivia: &[u32],
        sppf: &[SppfNode],
        sppf_families: &[SppfFamilyEntry],
        sppf_children: &[u32],
        root_sppf: u32,
    ) -> Result<Vec<u32>, ParseError> {{
        let mut state = vec![0u8; sppf.len()];
        let mut chosen = vec![NONE; sppf.len()];
        let mut stack: Vec<(u32, u32, usize)> = Vec::with_capacity(64);
        let mut winners: Vec<u32> = Vec::with_capacity(8);

        let mut push_node = |id: u32,
                             state: &mut [u8],
                             chosen: &mut [u32],
                             stack: &mut Vec<(u32, u32, usize)>|
         -> Result<(), ParseError> {{
            let idx = id as usize;
            match state[idx] {{
                2 => return Ok(()),
                1 => {{
                    if let SppfNode::NonTerm {{ nt, left, right, .. }} = &sppf[idx] {{
                        return Err(make_ambiguous_error(
                            source,
                            tokens,
                            non_trivia,
                            *nt,
                            *left as usize,
                            *right as usize,
                        ));
                    }}
                    return Ok(());
                }}
                _ => {{}}
            }}
            match &sppf[idx] {{
                SppfNode::Token {{ .. }} | SppfNode::DetSlice {{ .. }} => {{
                    state[idx] = 2;
                }}
                SppfNode::Eps {{ eps_id, pos }} => {{
                    let e_idx = *eps_id as usize;
                    if EPS_AMBIGUOUS[e_idx] {{
                        let node = EPS_NODES[e_idx];
                        return Err(make_ambiguous_error(
                            source,
                            tokens,
                            non_trivia,
                            node.nt,
                            *pos as usize,
                            *pos as usize,
                        ));
                    }}
                    state[idx] = 2;
                }}
                SppfNode::NonTerm {{
                    nt,
                    left,
                    right,
                    first_family,
                    family_count,
                    ..
                }} => {{
                    select_optimal_families(
                        *first_family,
                        *family_count,
                        sppf,
                        sppf_families,
                        sppf_children,
                        &mut winners,
                    );
                    if winners.len() != 1 {{
                        return Err(make_ambiguous_error(
                            source,
                            tokens,
                            non_trivia,
                            *nt,
                            *left as usize,
                            *right as usize,
                        ));
                    }}
                    let fam_id = winners[0];
                    chosen[idx] = fam_id;
                    state[idx] = 1;
                    stack.push((id, fam_id, 0));
                }}
            }}
            Ok(())
        }};

        push_node(root_sppf, &mut state, &mut chosen, &mut stack)?;
        while let Some((nid, fam_id, child_i)) = stack.pop() {{
            let fam = sppf_families[fam_id as usize];
            if child_i < fam.children_len as usize {{
                stack.push((nid, fam_id, child_i + 1));
                let child = sppf_children[fam.children_start as usize + child_i];
                push_node(child, &mut state, &mut chosen, &mut stack)?;
            }} else {{
                state[nid as usize] = 2;
            }}
        }}
        Ok(chosen)
    }}

    #[allow(clippy::too_many_arguments)]
    fn resolve_strict_chain(
        chain: &[(u32, u32, u32)],
        sppf: &[SppfNode],
        sppf_families: &[SppfFamilyEntry],
        sppf_children: &[u32],
        state: &mut Vec<u8>,
        chosen: &mut Vec<u32>,
        stack: &mut Vec<(u32, u32, usize)>,
        winners: &mut Vec<u32>,
    ) -> bool {{
        if state.len() < sppf.len() {{
            state.resize(sppf.len(), 0);
            chosen.resize(sppf.len(), NONE);
        }}
        stack.clear();
        for &(_, _, root_id) in chain {{
            let mut fail = false;
            match state[root_id as usize] {{
                2 => continue,
                3 => return false,
                _ => {{}}
            }}
            let mut cur_id = root_id;
            loop {{
                let idx = cur_id as usize;
                let push_ok = match state[idx] {{
                    2 => true,
                    1 | 3 => false,
                    _ => match &sppf[idx] {{
                        SppfNode::Token {{ .. }} | SppfNode::DetSlice {{ .. }} => {{
                            state[idx] = 2;
                            true
                        }}
                        SppfNode::Eps {{ eps_id, .. }} => {{
                            if EPS_AMBIGUOUS[*eps_id as usize] {{
                                state[idx] = 3;
                                false
                            }} else {{
                                state[idx] = 2;
                                true
                            }}
                        }}
                        SppfNode::NonTerm {{
                            first_family,
                            family_count,
                            ..
                        }} => {{
                            select_optimal_families(
                                *first_family,
                                *family_count,
                                sppf,
                                sppf_families,
                                sppf_children,
                                winners,
                            );
                            if winners.len() != 1 {{
                                state[idx] = 3;
                                false
                            }} else {{
                                let fam_id = winners[0];
                                chosen[idx] = fam_id;
                                state[idx] = 1;
                                stack.push((cur_id, fam_id, 0));
                                true
                            }}
                        }}
                    }},
                }};
                if !push_ok {{
                    fail = true;
                    break;
                }}
                let mut next_child = None;
                while let Some((nid, fam_id, ci)) = stack.pop() {{
                    let fam = sppf_families[fam_id as usize];
                    if ci < fam.children_len as usize {{
                        stack.push((nid, fam_id, ci + 1));
                        next_child = Some(sppf_children[fam.children_start as usize + ci]);
                        break;
                    }} else {{
                        state[nid as usize] = 2;
                    }}
                }}
                if let Some(nc) = next_child {{
                    cur_id = nc;
                }} else {{
                    break;
                }}
            }}
            if fail {{
                // Mark every active DFS ancestor as blocked (`3`) so future shift
                // checks reject in O(1) without leaving any node stuck in `visiting (1)`.
                while let Some((nid, _, _)) = stack.pop() {{
                    state[nid as usize] = 3;
                }}
                return false;
            }}
        }}
        true
    }}

    fn family_better_tiebreak(
        sppf: &[SppfNode],
        sppf_children: &[u32],
        cand_h: u32,
        cand_fam: SppfFamilyEntry,
        cur_h: u32,
        cur_fam: SppfFamilyEntry,
    ) -> bool {{
        if cand_h != cur_h {{
            return cand_h < cur_h;
        }}
        if cand_fam.prod_id != cur_fam.prod_id {{
            return cand_fam.prod_id < cur_fam.prod_id;
        }}
        let ca_s = cand_fam.children_start as usize;
        let cb_s = cur_fam.children_start as usize;
        let n = cand_fam.children_len.min(cur_fam.children_len) as usize;
        for i in 0..n {{
            let ra = sppf_span(&sppf[sppf_children[ca_s + i] as usize]).1;
            let rb = sppf_span(&sppf[sppf_children[cb_s + i] as usize]).1;
            if ra != rb {{
                return ra < rb;
            }}
        }}
        false
    }}

    fn compute_best_families(
        sppf: &[SppfNode],
        sppf_families: &[SppfFamilyEntry],
        sppf_children: &[u32],
    ) -> Vec<Option<(u32, u32)>> {{
        let mut best: Vec<Option<(u32, u32)>> = vec![None; sppf.len()];
        let mut is_opt_fam = vec![false; sppf_families.len()];
        let mut winners: Vec<u32> = Vec::with_capacity(8);
        for (id, node) in sppf.iter().enumerate() {{
            match node {{
                SppfNode::Token {{ .. }} | SppfNode::Eps {{ .. }} | SppfNode::DetSlice {{ .. }} => {{
                    best[id] = Some((1, 0));
                }}
                SppfNode::NonTerm {{
                    first_family,
                    family_count,
                    ..
                }} => {{
                    select_optimal_families(
                        *first_family,
                        *family_count,
                        sppf,
                        sppf_families,
                        sppf_children,
                        &mut winners,
                    );
                    for &fid in &winners {{
                        is_opt_fam[fid as usize] = true;
                    }}
                }}
            }}
        }}

        for pass in 0..2 {{
            loop {{
                let mut changed = false;
                for (id, node) in sppf.iter().enumerate() {{
                    if pass == 1 && best[id].is_some() {{
                        continue;
                    }}
                    let SppfNode::NonTerm {{ first_family, .. }} = node else {{
                        continue;
                    }};
                    let mut f = *first_family;
                    while f != NONE {{
                        let fam = sppf_families[f as usize];
                        if pass == 0 && !is_opt_fam[f as usize] {{
                            f = fam.next;
                            continue;
                        }}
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
                                Some((cur_h, cur_fam)) => family_better_tiebreak(
                                    sppf,
                                    sppf_children,
                                    cand_h,
                                    fam,
                                    cur_h,
                                    sppf_families[cur_fam as usize],
                                ),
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
        chosen_fam: Option<&[u32]>,
        mark_stack: &mut Vec<u32>,
        builder: &mut Builder<'_, impl Reducer>,
    ) {{
        // Iterative explicit stack avoids call-stack overflow on deep left-recursive chains.
        // Frame: (prod_id, lhs_mark, mark_base, next_c, c_end)
        let mut frames: Vec<(u32, u32, usize, usize, usize)> = Vec::new();
        let mut cur = Some(sppf_id);
        loop {{
            if let Some(id) = cur.take() {{
                match &sppf[id as usize] {{
                    SppfNode::Token {{ tok_idx, .. }} => {{
                        builder.push_token(*tok_idx, FieldId::{none_fld});
                    }}
                    SppfNode::DetSlice {{ .. }} => {{}}
                    SppfNode::Eps {{ eps_id, .. }} => {{
                        materialize_eps(*eps_id, mark_stack, builder);
                    }}
                    SppfNode::NonTerm {{ first_family, .. }} => {{
                        let fam_id = match chosen_fam {{
                            Some(cf) if cf[id as usize] != NONE => cf[id as usize],
                            _ => *first_family,
                        }};
                        if fam_id != NONE {{
                            let fam = sppf_families[fam_id as usize];
                            let lhs_mark = builder.mark();
                            let mark_base = mark_stack.len();
                            let c_start = fam.children_start as usize;
                            let c_end = c_start + fam.children_len as usize;
                            frames.push((fam.prod_id, lhs_mark, mark_base, c_start, c_end));
                        }}
                    }}
                }}
            }}
            let Some(top) = frames.last_mut() else {{
                break;
            }};
            if top.3 < top.4 {{
                let child = sppf_children[top.3];
                top.3 += 1;
                if PRODS[top.0 as usize].slots_len > 0 {{
                    mark_stack.push(builder.mark());
                }}
                cur = Some(child);
            }} else {{
                let (prod_id, lhs_mark, mark_base, _, _) = frames.pop().unwrap();
                let prod = PRODS[prod_id as usize];
                if prod.slots_len == 0 {{
                    if let Some(nk) = prod.node_kind {{
                        builder.wrap(lhs_mark, nk);
                    }}
                }} else {{
                    apply_prod_recipe(prod, lhs_mark, &mark_stack[mark_base..], builder);
                    mark_stack.truncate(mark_base);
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
        builder: &mut Builder<'_, impl Reducer>,
    ) {{
        // Iterative explicit stack avoids call-stack overflow on deep left-recursive chains.
        let mut frames: Vec<(u32, u32, usize, usize, usize)> = Vec::new();
        let mut cur = Some(sppf_id);
        loop {{
            if let Some(id) = cur.take() {{
                match &sppf[id as usize] {{
                    SppfNode::Token {{ tok_idx, .. }} => {{
                        builder.push_token(*tok_idx, FieldId::{none_fld});
                    }}
                    SppfNode::DetSlice {{ .. }} => {{}}
                    SppfNode::Eps {{ eps_id, .. }} => {{
                        materialize_eps(*eps_id, mark_stack, builder);
                    }}
                    SppfNode::NonTerm {{ first_family, .. }} => {{
                        let fam_id = match best_fam {{
                            Some(best) => match best[id as usize] {{
                                Some((_, idx)) => idx,
                                None => NONE,
                            }},
                            None => *first_family,
                        }};
                        if fam_id != NONE {{
                            let fam = sppf_families[fam_id as usize];
                            let lhs_mark = builder.mark();
                            let mark_base = mark_stack.len();
                            let c_start = fam.children_start as usize;
                            let c_end = c_start + fam.children_len as usize;
                            frames.push((fam.prod_id, lhs_mark, mark_base, c_start, c_end));
                        }}
                    }}
                }}
            }}
            let Some(top) = frames.last_mut() else {{
                break;
            }};
            if top.3 < top.4 {{
                let child = sppf_children[top.3];
                top.3 += 1;
                if PRODS[top.0 as usize].slots_len > 0 {{
                    mark_stack.push(builder.mark());
                }}
                cur = Some(child);
            }} else {{
                let (prod_id, lhs_mark, mark_base, _, _) = frames.pop().unwrap();
                let prod = PRODS[prod_id as usize];
                if prod.slots_len == 0 {{
                    if let Some(nk) = prod.node_kind {{
                        builder.wrap(lhs_mark, nk);
                    }}
                }} else {{
                    apply_prod_recipe(prod, lhs_mark, &mark_stack[mark_base..], builder);
                    mark_stack.truncate(mark_base);
                }}
            }}
        }}
    }}

    fn materialize_eps(
        eps_id: u32,
        mark_stack: &mut Vec<u32>,
        builder: &mut Builder<'_, impl Reducer>,
    ) {{
        let mut frames: Vec<(u32, u32, usize, usize, usize)> = Vec::new();
        let mut cur = Some(eps_id);
        loop {{
            if let Some(id) = cur.take() {{
                let node = EPS_NODES[id as usize];
                if node.families_len > 0 {{
                    let rel = EPS_CHOICE[id as usize] as usize;
                    let fam = EPS_FAMILIES[node.families_start as usize + rel];
                    let lhs_mark = builder.mark();
                    if fam.children_len == 0 {{
                        apply_prod_recipe(PRODS[fam.prod_id as usize], lhs_mark, &[], builder);
                    }} else {{
                        let mark_base = mark_stack.len();
                        let start = fam.children_start as usize;
                        let end = start + fam.children_len as usize;
                        frames.push((fam.prod_id, lhs_mark, mark_base, start, end));
                    }}
                }}
            }}
            let Some(top) = frames.last_mut() else {{
                break;
            }};
            if top.3 < top.4 {{
                let child_eps = EPS_CHILD_POOL[top.3];
                top.3 += 1;
                if PRODS[top.0 as usize].slots_len > 0 {{
                    mark_stack.push(builder.mark());
                }}
                cur = Some(child_eps);
            }} else {{
                let (prod_id, lhs_mark, mark_base, _, _) = frames.pop().unwrap();
                let prod = PRODS[prod_id as usize];
                if prod.slots_len == 0 {{
                    if let Some(nk) = prod.node_kind {{
                        builder.wrap(lhs_mark, nk);
                    }}
                }} else {{
                    apply_prod_recipe(prod, lhs_mark, &mark_stack[mark_base..], builder);
                    mark_stack.truncate(mark_base);
                }}
            }}
        }}
    }}

    #[inline(always)]
    fn apply_prod_recipe(
        prod: Prod,
        lhs_mark: u32,
        slot_marks: &[u32],
        builder: &mut Builder<'_, impl Reducer>,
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

    // Scanning and materializing never overlap. Reuse the mark stack as
    // scan scratch; a failed scan can leave unvisited siblings on it.
    #[derive(Default)]
    struct WalkScratch {{
        marks: Vec<u32>,
        frames: Vec<(u32, u32, usize, usize, usize)>,
    }}

    fn scan_in_place_sppf(
        sppf_id: u32,
        sppf: &[SppfNode],
        sppf_families: &[SppfFamilyEntry],
        sppf_children: &[u32],
        chosen_fam: Option<&[u32]>,
        cursor: &mut u32,
        work: &mut Vec<u32>,
    ) -> bool {{
        work.clear();
        work.push(sppf_id);
        while let Some(id) = work.pop() {{
            if id == NONE {{
                return false;
            }}
            match &sppf[id as usize] {{
                SppfNode::DetSlice {{ start, end, .. }} => {{
                    if *start == *cursor {{
                        *cursor = *end;
                    }} else {{
                        return false;
                    }}
                }}
                SppfNode::Token {{ .. }} | SppfNode::Eps {{ .. }} => return false,
                SppfNode::NonTerm {{ first_family, .. }} => {{
                    let fam_id = match chosen_fam {{
                        Some(cf) if cf[id as usize] != NONE => cf[id as usize],
                        _ => *first_family,
                    }};
                    if fam_id == NONE {{
                        return false;
                    }}
                    let fam = sppf_families[fam_id as usize];
                    let prod = PRODS[fam.prod_id as usize];
                    if prod.node_kind.is_some() || prod.slots_len != 0 {{
                        work.push(NONE);
                    }}
                    let c_start = fam.children_start as usize;
                    let c_len = fam.children_len as usize;
                    for i in (0..c_len).rev() {{
                        work.push(sppf_children[c_start + i]);
                    }}
                }}
            }}
        }}
        true
    }}

    #[allow(clippy::too_many_arguments)]
    fn materialize_sppf_hybrid(
        sppf_id: u32,
        sppf: &[SppfNode],
        sppf_families: &[SppfFamilyEntry],
        sppf_children: &[u32],
        chosen_fam: Option<&[u32]>,
        in_place_end: u32,
        saved_tail: &[Edge],
        live_cursor: &mut u32,
        walk: &mut WalkScratch,
        builder: &mut Builder<'_, impl Reducer>,
    ) {{
        let mark_stack = &mut walk.marks;
        mark_stack.clear();
        let frames = &mut walk.frames;
        debug_assert!(frames.is_empty());
        let mut cur = Some(sppf_id);
        loop {{
            if let Some(id) = cur.take() {{
                match &sppf[id as usize] {{
                    SppfNode::Token {{ tok_idx, .. }} => {{
                        debug_assert_eq!(*live_cursor, in_place_end);
                        builder.push_token(*tok_idx, FieldId::{none_fld});
                    }}
                    SppfNode::Eps {{ eps_id, .. }} => {{
                        debug_assert_eq!(*live_cursor, in_place_end);
                        materialize_eps(*eps_id, mark_stack, builder);
                    }}
                    SppfNode::DetSlice {{ start, end, .. }} => {{
                        let s = *start;
                        let e = *end;
                        if s < e {{
                            if *live_cursor < in_place_end && s == *live_cursor && e <= in_place_end
                            {{
                                *live_cursor = e;
                            }} else {{
                                debug_assert_eq!(*live_cursor, in_place_end);
                                debug_assert!(s >= in_place_end);
                                let ts = (s - in_place_end) as usize;
                                let te = (e - in_place_end) as usize;
                                for &edge in &saved_tail[ts..te] {{
                                    builder.push_edge(edge);
                                }}
                            }}
                        }}
                    }}
                    SppfNode::NonTerm {{ first_family, .. }} => {{
                        let fam_id = match chosen_fam {{
                            Some(cf) if cf[id as usize] != NONE => cf[id as usize],
                            _ => *first_family,
                        }};
                        if fam_id != NONE {{
                            let fam = sppf_families[fam_id as usize];
                            // Only bypass a transparent wrapper after the
                            // winning family has been selected.
                            let prod = PRODS[fam.prod_id as usize];
                            if fam.children_len == 1 && prod.slots_len == 0 && prod.node_kind.is_none() {{
                                cur = Some(sppf_children[fam.children_start as usize]);
                                continue;
                            }}
                            let lhs_mark = if *live_cursor < in_place_end {{
                                *live_cursor
                            }} else {{
                                builder.mark()
                            }};
                            let mark_base = mark_stack.len();
                            let c_start = fam.children_start as usize;
                            let c_end = c_start + fam.children_len as usize;
                            frames.push((fam.prod_id, lhs_mark, mark_base, c_start, c_end));
                        }}
                    }}
                }}
            }}
            let Some(top) = frames.last_mut() else {{
                break;
            }};
            if top.3 < top.4 {{
                let child = sppf_children[top.3];
                top.3 += 1;
                if PRODS[top.0 as usize].slots_len > 0 {{
                    let cm = if *live_cursor < in_place_end {{
                        *live_cursor
                    }} else {{
                        builder.mark()
                    }};
                    mark_stack.push(cm);
                }}
                cur = Some(child);
            }} else {{
                let (prod_id, lhs_mark, mark_base, _, _) = frames.pop().unwrap();
                let prod = PRODS[prod_id as usize];
                if prod.slots_len == 0 {{
                    if let Some(nk) = prod.node_kind {{
                        debug_assert_eq!(*live_cursor, in_place_end);
                        builder.wrap(lhs_mark, nk);
                    }}
                }} else {{
                    debug_assert_eq!(*live_cursor, in_place_end);
                    apply_prod_recipe(prod, lhs_mark, &mark_stack[mark_base..], builder);
                    mark_stack.truncate(mark_base);
                }}
            }}
        }}
    }}

    #[allow(clippy::too_many_arguments)]
    fn collapse_linear_chain_into_det(
        chain: &[(u32, u32, u32)],
        engine: &GlrEngine,
        chosen_fam: Option<&[u32]>,
        builder: &mut Builder<'_, impl Reducer>,
        stack: &mut Vec<DetFrame>,
        orig_pending_len: u32,
        saved_tail: &mut Vec<Edge>,
        walk: &mut WalkScratch,
    ) {{
        let det_pending_base = if engine.det_base_len + 1 < stack.len() {{
            stack[engine.det_base_len + 1].mark
        }} else {{
            orig_pending_len
        }};
        let mut cursor = det_pending_base;
        for &(_, _, sppf_id) in chain {{
            if !scan_in_place_sppf(
                sppf_id,
                &engine.sppf,
                &engine.sppf_families,
                &engine.sppf_children,
                chosen_fam,
                &mut cursor,
                &mut walk.marks,
            ) {{
                break;
            }}
        }}
        let in_place_end = cursor;
        saved_tail.clear();
        let saved_len = builder.pending_len() as u32;
        if in_place_end < saved_len {{
            saved_tail.extend_from_slice(builder.pending_slice(in_place_end, saved_len));
            builder.truncate_pending(in_place_end);
        }}
        let mut live_cursor = det_pending_base;
        stack.truncate(engine.det_base_len + 1);
        for &(st, tok_pos, sppf_id) in chain {{
            let frame_mark = if live_cursor < in_place_end {{
                live_cursor
            }} else {{
                builder.mark()
            }};
            materialize_sppf_hybrid(
                sppf_id,
                &engine.sppf,
                &engine.sppf_families,
                &engine.sppf_children,
                chosen_fam,
                in_place_end,
                saved_tail,
                &mut live_cursor,
                walk,
                builder,
            );
            stack.push(DetFrame {{
                state: st,
                mark: frame_mark,
                tok_pos,
            }});
        }}
        debug_assert_eq!(live_cursor, in_place_end);
    }}

    fn materialize_root_hybrid(
        root_sppf: u32,
        engine: &GlrEngine,
        chosen_fam: Option<&[u32]>,
        builder: &mut Builder<'_, impl Reducer>,
        saved_tail: &mut Vec<Edge>,
        walk: &mut WalkScratch,
    ) {{
        debug_assert_eq!(engine.det_base_len, 0);
        let mut cursor = 0u32;
        let _ = scan_in_place_sppf(
            root_sppf,
            &engine.sppf,
            &engine.sppf_families,
            &engine.sppf_children,
            chosen_fam,
            &mut cursor,
            &mut walk.marks,
        );
        let in_place_end = cursor;
        saved_tail.clear();
        let saved_len = builder.pending_len() as u32;
        if in_place_end < saved_len {{
            saved_tail.extend_from_slice(builder.pending_slice(in_place_end, saved_len));
            builder.truncate_pending(in_place_end);
        }}
        let mut live_cursor = 0u32;
        materialize_sppf_hybrid(
            root_sppf,
            &engine.sppf,
            &engine.sppf_families,
            &engine.sppf_children,
            chosen_fam,
            in_place_end,
            saved_tail,
            &mut live_cursor,
            walk,
            builder,
        );
        debug_assert_eq!(live_cursor, in_place_end);
    }}

    #[inline(always)]
    fn col_has_multi(col: u16) -> bool {{
        let c = col as usize;
        c < COL_HAS_MULTI.len() && COL_HAS_MULTI[c]
    }}

    // A conflict can often be proved spurious by the very next token.
    // Simulate only states: no reductions are emitted speculatively. A
    // second conflict, a limit, or multiple survivors defer to the forest.
    fn unique_action(
        stack: &[DetFrame],
        prefix: &[u32],
        choices: &[{action_ty}],
        col: u16,
        next: u16,
        scratch: &mut Vec<u32>,
    ) -> Option<{action_ty}> {{
        let mut winner = None;
        'branch: for &choice in choices {{
            scratch.clear();
            scratch.extend_from_slice(prefix);
            let mut base = stack.len();
            let mut shifted = false;
            let mut raw = choice;
            for _ in 0..32 {{
                let payload = (raw & ACTION_PAYLOAD_MASK) as u32;
                match raw & !ACTION_PAYLOAD_MASK {{
                    ACTION_ERROR => continue 'branch,
                    ACTION_SHIFT if !shifted => {{
                        shifted = true;
                        scratch.push(payload);
                        raw = action_raw(payload, next);
                    }}
                    ACTION_SHIFT | ACTION_ACCEPT => {{
                        if winner.replace(choice).is_some() {{
                            return None;
                        }}
                        continue 'branch;
                    }}
                    ACTION_REDUCE | ACTION_UNIT => {{
                        let rn = RN_REDUCTIONS[payload as usize];
                        let len = (base + scratch.len()).checked_sub(rn.pop_len as usize)?;
                        if len == 0 {{
                            return None;
                        }}
                        base = base.min(len);
                        scratch.truncate(len - base);
                        let top = scratch.last().copied().unwrap_or_else(|| stack[base - 1].state);
                        let state = goto(top, rn.lhs)?;
                        scratch.push(state);
                        raw = action_raw(state, if shifted {{ next }} else {{ col }});
                    }}
                    _ => return None,
                }}
            }}
            return None;
        }}
        winner
    }}

    fn dry_run_det_at_pos(
        stack: &[DetFrame],
        col: u16,
        max_streak: usize,
        sim_top: &mut Vec<u32>,
        mut conflict: impl FnMut(&[DetFrame], &[u32], u32) -> bool,
    ) -> bool {{
        sim_top.clear();
        let mut base_len = stack.len();
        let mut state = stack[base_len - 1].state;
        let mut streak = 0usize;
        loop {{
            let raw = action_raw(state, col);
            let tag = raw & !ACTION_PAYLOAD_MASK;
            let payload = (raw & ACTION_PAYLOAD_MASK) as u32;
            match tag {{
                ACTION_SHIFT | ACTION_ACCEPT => return true,
                ACTION_MULTI => return conflict(&stack[..base_len], sim_top, payload),
                ACTION_REDUCE | ACTION_UNIT => {{
                    streak += 1;
                    if streak > max_streak {{
                        return false;
                    }}
                    let rn = RN_REDUCTIONS[payload as usize];
                    let pop_len = rn.pop_len as usize;
                    let logical_len = base_len + sim_top.len();
                    if pop_len >= logical_len {{
                        return false;
                    }}
                    if pop_len <= sim_top.len() {{
                        sim_top.truncate(sim_top.len() - pop_len);
                    }} else {{
                        let rem = pop_len - sim_top.len();
                        sim_top.clear();
                        base_len -= rem;
                    }}
                    let top_state = sim_top
                        .last()
                        .copied()
                        .unwrap_or_else(|| stack[base_len - 1].state);
                    let Some(goto_state) = goto(top_state, rn.lhs) else {{
                        return false;
                    }};
                    sim_top.push(goto_state);
                    state = goto_state;
                }}
                _ => return false,
            }}
        }}
    }}

    enum HybridResult<T> {{
        Done(Result<T, ParseError>),
        Fallback(Vec<Token>, Vec<bool>),
    }}

    struct LocalGlrScratch {{
        engine: GlrEngine,
        linear_chain: Vec<(u32, u32, u32)>,
        saved_tail: Vec<Edge>,
        walk: WalkScratch,
        resolve_state: Vec<u8>,
        chosen_fam: Vec<u32>,
        resolve_stack: Vec<(u32, u32, usize)>,
        winners: Vec<u32>,
    }}

    impl LocalGlrScratch {{
        #[cold]
        #[inline(never)]
        fn new() -> Box<Self> {{
            Box::new(Self {{
                engine: GlrEngine::new(32),
                linear_chain: Vec::new(),
                saved_tail: Vec::new(),
                walk: WalkScratch::default(),
                resolve_state: Vec::new(),
                chosen_fam: Vec::new(),
                resolve_stack: Vec::new(),
                winners: Vec::new(),
            }})
        }}
    }}

    enum LocalGlrStep {{
        ResumedDet {{
            state: u32,
            col: u16,
            raw: {action_ty},
        }},
        Accepted(u32),
        Failed(ParseError),
    }}

    #[inline(never)]
    fn run_local_glr<'src>(
        source: &'src str,
        non_trivia: &[u32],
        len: usize,
        builder: &mut Builder<'src, impl Reducer>,
        stack: &mut Vec<DetFrame>,
        pos: &mut usize,
        col: u16,
        scratch: &mut LocalGlrScratch,
    ) -> LocalGlrStep {{
        let orig_pending_len = builder.pending_len() as u32;
        let engine = &mut scratch.engine;
        engine.reset_from_det_stack(stack, orig_pending_len, col);
        scratch.resolve_state.clear();
        scratch.chosen_fam.clear();
        let mut cur_col = col;
        loop {{
            engine.process_reductions(*pos, cur_col, stack, orig_pending_len);
            if *pos >= len {{
                if let Some(root_sppf) = engine.accepted_sppf {{
                    let chosen_opt = if engine.any_ambiguous_family {{
                        match resolve_strict_sppf(
                            source,
                            builder.tokens(),
                            non_trivia,
                            &engine.sppf,
                            &engine.sppf_families,
                            &engine.sppf_children,
                            root_sppf,
                        ) {{
                            Ok(cf) => Some(cf),
                            Err(err) => return LocalGlrStep::Failed(err),
                        }}
                    }} else {{
                        None
                    }};
                    materialize_root_hybrid(
                        root_sppf,
                        engine,
                        chosen_opt.as_deref(),
                        builder,
                        &mut scratch.saved_tail,
                        &mut scratch.walk,
                    );
                    return LocalGlrStep::Accepted(root_sppf);
                }}
                return LocalGlrStep::Failed(make_unexpected_error(
                    source,
                    builder.tokens(),
                    non_trivia,
                    *pos,
                    &engine.gss,
                    &engine.frontier,
                ));
            }}

            if engine.shift_queue.is_empty() {{
                return LocalGlrStep::Failed(make_unexpected_error(
                    source,
                    builder.tokens(),
                    non_trivia,
                    *pos,
                    &engine.gss,
                    &engine.frontier,
                ));
            }}

            let tok_idx = nt_at(non_trivia, *pos);
            let next_col = builder.token(nt_at(non_trivia, *pos + 1)).kind.as_u16();
            engine.perform_shifts_no_seed(*pos, tok_idx);
            *pos += 1;
            cur_col = next_col;

            if engine.frontier.len() == 1 && (HAS_DISAMBIG || !engine.any_ambiguous_family) {{
                let w = engine.frontier[0];
                let w_state = engine.gss[w as usize].state;
                let next_raw = action_raw(w_state, cur_col);
                let next_tag = next_raw & !ACTION_PAYLOAD_MASK;
                let can_resume_det = next_tag == ACTION_SHIFT
                    || next_tag == ACTION_ACCEPT
                    || ((next_tag == ACTION_REDUCE || next_tag == ACTION_UNIT)
                        && !col_has_multi(cur_col));
                if can_resume_det && engine.extract_linear_chain(w, &mut scratch.linear_chain) {{
                    let chain_resolved = if !engine.any_ambiguous_family {{
                        true
                    }} else {{
                        resolve_strict_chain(
                            &scratch.linear_chain,
                            &engine.sppf,
                            &engine.sppf_families,
                            &engine.sppf_children,
                            &mut scratch.resolve_state,
                            &mut scratch.chosen_fam,
                            &mut scratch.resolve_stack,
                            &mut scratch.winners,
                        )
                    }};
                    if chain_resolved {{
                        let cf_ref = if engine.any_ambiguous_family {{
                            Some(scratch.chosen_fam.as_slice())
                        }} else {{
                            None
                        }};
                        collapse_linear_chain_into_det(
                            &scratch.linear_chain,
                            engine,
                            cf_ref,
                            builder,
                            stack,
                            orig_pending_len,
                            &mut scratch.saved_tail,
                            &mut scratch.walk,
                        );
                        return LocalGlrStep::ResumedDet {{
                            state: w_state,
                            col: cur_col,
                            raw: next_raw,
                        }};
                    }}
                }}
            }}

            engine.seed_frontier(cur_col, stack, orig_pending_len);
        }}
    }}"
    )
    .ok();

    let hybrid_conflict_locals = if has_conflicts {
        "        let mut sim_top = Vec::new();
        let mut scratch_states = Vec::new();
        let mut forced = None;
        let mut local_scratch: Option<Box<LocalGlrScratch>> = None;\n"
    } else {
        ""
    };
    let hybrid_conflict_check = if has_conflicts {
        "            let tag = raw & !ACTION_PAYLOAD_MASK;
            let should_handoff = at_shift_boundary
                && (tag == ACTION_MULTI || ((tag == ACTION_REDUCE || tag == ACTION_UNIT) && col_has_multi(col)))
                && !dry_run_det_at_pos(&stack, col, max_streak, &mut sim_top, |base, prefix, index| {
                    if !R::LOOKAHEAD || pos == len {
                        return false;
                    }
                    let next = col_at(builder.tokens(), non_trivia, pos + 1);
                    forced = unique_action(base, prefix, conflict_slice(index), col, next, &mut scratch_states);
                    forced.is_some()
                });

            if should_handoff {
                let scratch = local_scratch.get_or_insert_with(LocalGlrScratch::new);
                match run_local_glr(
                    source,
                    non_trivia,
                    len,
                    &mut builder,
                    &mut stack,
                    &mut pos,
                    col,
                    scratch,
                ) {
                    LocalGlrStep::ResumedDet {
                        state: next_state,
                        col: next_col,
                        raw: next_raw,
                    } => {
                        state = next_state;
                        col = next_col;
                        raw = next_raw;
                        reduce_streak = 0;
                        at_shift_boundary = true;
                        continue;
                    }
                    LocalGlrStep::Accepted(_) => {
                        return HybridResult::Done(Ok(builder.finish_top()));
                    }
                    LocalGlrStep::Failed(err) => {
                        return HybridResult::Done(Err(err));
                    }
                }
            }
            if tag == ACTION_MULTI {
                if let Some(choice) = forced.take() {
                    raw = choice;
                } else {
                    let (t, m) = builder.into_tokens();
                    return HybridResult::Fallback(t, m);
                }
            }\n"
    } else {
        ""
    };

    writeln!(
        out,
        "
    fn parse_hybrid<'src, R: Reducer>(
        source: &'src str,
        tokens: Vec<Token>,
        trivia_mask: Vec<bool>,
        non_trivia: &[u32],
    ) -> HybridResult<R::Output<'src>> {{
        let len = nt_len(&tokens, non_trivia);
        let mut builder = Builder::<R>::new_with_sentinels(source, tokens, trivia_mask, 1);
        let mut stack: Vec<DetFrame> = Vec::with_capacity(64);
        stack.push(DetFrame {{
            state: 0,
            mark: 0,
            tok_pos: 0,
        }});
        let mut det_marks: Vec<u32> = Vec::new();
        let mut eps_marks: Vec<u32> = Vec::new();
{hybrid_conflict_locals}
        let mut pos = 0usize;
        let mut state = 0u32;
        let mut reduce_streak = 0usize;
        let mut at_shift_boundary = true;
        let max_streak = PRODS.len().saturating_add(16);
        let mut col = builder.token(nt_at(non_trivia, 0)).kind.as_u16();
        let mut raw = action_raw(state, col);

        loop {{
{hybrid_conflict_check}
            let tag = raw & !ACTION_PAYLOAD_MASK;
            let payload = (raw & ACTION_PAYLOAD_MASK) as u32;
            match tag {{
                ACTION_SHIFT => {{
                    if pos >= len {{
                        let (t, m) = builder.into_tokens();
                        return HybridResult::Fallback(t, m);
                    }}
                    let mark = builder.mark();
                    builder.push_token(nt_at(non_trivia, pos), FieldId::{none_fld});
                    pos += 1;
                    stack.push(DetFrame {{
                        state: payload,
                        mark,
                        tok_pos: pos as u32,
                    }});
                    state = payload;
                    reduce_streak = 0;
                    at_shift_boundary = true;
                    col = builder.token(nt_at(non_trivia, pos)).kind.as_u16();
                    raw = action_raw(state, col);
                }}
                ACTION_UNIT => {{
                    at_shift_boundary = false;
                    let slen = stack.len();
                    if slen < 2 {{
                        let (t, m) = builder.into_tokens();
                        return HybridResult::Fallback(t, m);
                    }}
                    let base_state = stack[slen - 2].state;
                    let mut rn_id = payload;
                    loop {{
                        reduce_streak += 1;
                        if reduce_streak > max_streak {{
                            let (t, m) = builder.into_tokens();
                            return HybridResult::Fallback(t, m);
                        }}
                        let lhs = RN_REDUCTIONS[rn_id as usize].lhs;
                        let Some(goto_state) = goto(base_state, lhs) else {{
                            let (t, m) = builder.into_tokens();
                            return HybridResult::Fallback(t, m);
                        }};
                        state = goto_state;
                        raw = action_raw(state, col);
                        if (raw & !ACTION_PAYLOAD_MASK) != ACTION_UNIT {{
                            break;
                        }}
                        rn_id = (raw & ACTION_PAYLOAD_MASK) as u32;
                    }}
                    stack[slen - 1].state = state;
                    stack[slen - 1].tok_pos = pos as u32;
                }}
                ACTION_REDUCE => {{
                    at_shift_boundary = false;
                    reduce_streak += 1;
                    if reduce_streak > max_streak {{
                        let (t, m) = builder.into_tokens();
                        return HybridResult::Fallback(t, m);
                    }}
                    let rn = RN_REDUCTIONS[payload as usize];
                    let prod = PRODS[rn.prod_id as usize];
                    if rn.pop_len == 1 && rn.eps_tail_len == 0 && prod.slots_len == 0 {{
                        let slen = stack.len();
                        if slen < 2 {{
                            let (t, m) = builder.into_tokens();
                            return HybridResult::Fallback(t, m);
                        }}
                        if let Some(nk) = prod.node_kind {{
                            builder.wrap(stack[slen - 1].mark, nk);
                        }}
                        let Some(goto_state) = goto(stack[slen - 2].state, rn.lhs) else {{
                            let (t, m) = builder.into_tokens();
                            return HybridResult::Fallback(t, m);
                        }};
                        stack[slen - 1].state = goto_state;
                        stack[slen - 1].tok_pos = pos as u32;
                        state = goto_state;
                        raw = action_raw(state, col);
                    }} else {{
                        let pop_len = rn.pop_len as usize;
                        if stack.len() <= pop_len {{
                            let (t, m) = builder.into_tokens();
                            return HybridResult::Fallback(t, m);
                        }}
                        let base = stack.len() - pop_len;
                        let lhs_mark = if pop_len > 0 {{
                            stack[base].mark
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
                                    stack[base + slot_i].mark
                                }} else {{
                                    builder.pending_len() as u32
                                }};
                                let end = if slot_i + 1 < pop_len {{
                                    stack[base + slot_i + 1].mark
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
                                det_marks.push(item.mark);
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
                        let top_state = stack.last().map_or(0, |f| f.state);
                        let Some(goto_state) = goto(top_state, rn.lhs) else {{
                            let (t, m) = builder.into_tokens();
                            return HybridResult::Fallback(t, m);
                        }};
                        stack.push(DetFrame {{
                            state: goto_state,
                            mark: lhs_mark,
                            tok_pos: pos as u32,
                        }});
                        state = goto_state;
                        raw = action_raw(state, col);
                    }}
                }}
                ACTION_ACCEPT => {{
                    return HybridResult::Done(Ok(builder.finish_top()));
                }}
                _ => {{
                    if at_shift_boundary {{
                        let single_gss = [GssNode {{
                            state,
                            pos: pos as u32,
                            first_edge: NONE,
                            last_edge: NONE,
                            edge_count: 0,
                            cont_epoch: 0,
                            first_cont: NONE,
                            non_linear: false,
                        }}];
                        let (tokens, _) = builder.into_tokens();
                        return HybridResult::Done(Err(make_unexpected_error(
                            source,
                            &tokens,
                            non_trivia,
                            pos,
                            &single_gss,
                            &[0],
                        )));
                    }}
                    let (t, m) = builder.into_tokens();
                    return HybridResult::Fallback(t, m);
                }}
            }}
        }}
    }}

    pub(super) fn parse_tokens<'src, R: Reducer>(
        source: &'src str,
        mut tokens: Vec<Token>,
        mut trivia_mask: Vec<bool>,
        non_trivia: &[u32],
    ) -> Result<R::Output<'src>, ParseError> {{
        if !HAS_AMBIGUOUS_EPS {{
            match parse_hybrid::<R>(source, tokens, trivia_mask, non_trivia) {{
                HybridResult::Done(res) => return res,
                HybridResult::Fallback(t, m) => {{
                    tokens = t;
                    trivia_mask = m;
                }}
            }}
        }}

        let total_toks = nt_len(&tokens, non_trivia);
        let mut engine = GlrEngine::new(total_toks);
        let mut pos = 0usize;
        let mut cur_col = col_at(&tokens, non_trivia, 0);
        engine.seed_node_all_edges(0, action_raw(0, cur_col), &[], 0);

        loop {{
            engine.process_reductions(pos, cur_col, &[], 0);
            if pos >= total_toks {{
                break;
            }}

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
            let chosen_opt = if HAS_AMBIGUOUS_EPS || engine.any_ambiguous_family {{
                match resolve_strict_sppf(
                    source,
                    &tokens,
                    non_trivia,
                    &engine.sppf,
                    &engine.sppf_families,
                    &engine.sppf_children,
                    root_sppf,
                ) {{
                    Ok(cf) => Some(cf),
                    Err(err) => return Err(err),
                }}
            }} else {{
                None
            }};
            let mut builder = Builder::<R>::new_with_sentinels(source, tokens, trivia_mask, 1);
            let mut mark_stack = Vec::with_capacity(16);
            materialize_sppf_unambiguous(
                root_sppf,
                &engine.sppf,
                &engine.sppf_families,
                &engine.sppf_children,
                chosen_opt.as_deref(),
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
        engine.seed_node_all_edges(0, action_raw(0, cur_col), &[], 0);

        loop {{
            engine.process_reductions(pos, cur_col, &[], 0);
            if pos >= total_toks {{
                break;
            }}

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
                    if let Err(err) = resolve_strict_sppf(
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
    Ok(Parsed {{ tree: parse_with::<Cst>(source)? }})
}}

#[allow(dead_code)]
pub fn parse_with<R: Reducer>(source: &str) -> Result<R::Output<'_>, ParseError> {{
    let (tokens, trivia_mask) = Lexer::tokenize_with_sentinels::<1>(source)?;
{init_nt}
    glr_rt::parse_tokens::<R>(source, tokens, trivia_mask, &non_trivia)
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

    #[test]
    fn hybrid_local_gss_collapse_in_place_prefix_and_ambiguity_soundness() {
        let dir = tempfile::tempdir().expect("tempdir");

        // 1. Repeated det -> glr -> det collapses across many statements, PLUS left-recursive
        //    reductions that pop & wrap pre-conflict `DetSlice`s with field tags.
        let hybrid_grammar = r#"
            use std.ascii.IDENT
            use std.ws.WHITESPACE
            skip WHITESPACE

            start program = items:stmt* ;
            stmt = value:expr ";" ;
            expr = lhs:expr "+" rhs:term -> Add
                 | term                  -> Term ;
            term = "(" params ")" "=>" body:term -> Arrow
                 | "(" group ")"                 -> Tuple
                 | name:IDENT                    -> Var ;
            params = args:IDENT ("," args:IDENT)* ;
            group = elems:expr ("," elems:expr)* ;
        "#;
        let (hyb_compiled, hyb_emitted) = compile_and_emit(hybrid_grammar, EngineKind::Glr);
        rustc_check_lib_and_empty_bin(dir.path(), &hyb_emitted, "glr_hybrid_chain");

        let mut medium_input = String::new();
        for i in 0..40 {
            medium_input.push_str(&format!(
                "x{i} + y{i} + (a{i}, b{i}, c{i}) => (a{i}, b{i}) + (d{i}, e{i}) + z{i};\n"
            ));
        }
        let expected_med = format_sexpr(
            &interp_parse(&hyb_compiled, &medium_input).unwrap(),
            &hyb_compiled.hir,
            &hyb_compiled.schema,
        );
        let err_shift_ref = interp_parse(&hyb_compiled, "x + ;").unwrap_err();
        let err_glr_ref = interp_parse(&hyb_compiled, "x + (a, b =>").unwrap_err();

        let mut big_input = String::new();
        for i in 0..300 {
            big_input.push_str(&format!("(a{i}, b{i}, c{i}) => a{i}; (d{i}, e{i});\n"));
        }

        let driver1 = format!(
            r#"
fn main() {{
    let p = parse({medium_input:?}).expect("40 mixed det/glr statements parse");
    assert_eq!(p.tree().format_sexpr(), {expected_med:?});

    let t0 = std::time::Instant::now();
    let p_big = parse({big_input:?}).expect("600 alternating statements parse");
    assert!(t0.elapsed().as_secs_f64() < 2.0, "hybrid GLR should scale linearly");
    assert_eq!(p_big.root().items().count(), 600);

    let e1 = parse("x + ;").unwrap_err();
    assert_eq!(e1.code, {c1:?});
    assert_eq!((e1.start, e1.end), ({s1}, {e1_end}));
    assert_eq!(e1.expected.iter().map(String::as_str).collect::<Vec<_>>(), {exp1:?});
    assert_eq!(e1.rules.iter().map(String::as_str).collect::<Vec<_>>(), {r1:?});

    let e2 = parse("x + (a, b =>").unwrap_err();
    assert_eq!(e2.code, {c2:?});
    assert_eq!((e2.start, e2.end), ({s2}, {e2_end}));
    assert_eq!(e2.expected.iter().map(String::as_str).collect::<Vec<_>>(), {exp2:?});
    assert_eq!(e2.rules.iter().map(String::as_str).collect::<Vec<_>>(), {r2:?});
}}
"#,
            c1 = err_shift_ref.code,
            s1 = err_shift_ref.start,
            e1_end = err_shift_ref.end,
            exp1 = err_shift_ref.expected,
            r1 = err_shift_ref.rules,
            c2 = err_glr_ref.code,
            s2 = err_glr_ref.start,
            e2_end = err_glr_ref.end,
            exp2 = err_glr_ref.expected,
            r2 = err_glr_ref.rules,
        );
        run_driver(dir.path(), &hyb_emitted, &driver1, "glr_hybrid_chain");

        // 2. Live ambiguity after deterministic prefix followed by deterministic suffix:
        //    must NOT drop ambiguity when frontier collapses to 1 after `;`!
        let mid_ambig = r#"
            use std.ws.WHITESPACE
            skip WHITESPACE

            start doc = ("ok" ";")* mid:ambig ";" ("ok" ";")* ;
            ambig = ambig "+" ambig | "x" ;
        "#;
        let (ma_compiled, ma_emitted) = compile_and_emit(mid_ambig, EngineKind::Glr);
        rustc_check_lib_and_empty_bin(dir.path(), &ma_emitted, "glr_mid_ambig");
        let ma_input = "ok; ok; x + x + x; ok; ok;";
        let ma_err = interp_parse(&ma_compiled, ma_input).unwrap_err();
        assert_eq!(ma_err.code, "E_PARSE_AMBIGUOUS");
        run_driver(
            dir.path(),
            &ma_emitted,
            &format!(
                r#"
fn main() {{
    let ok = parse("ok; x + x; ok;").expect("single + is unambiguous");
    assert!(ok.tree().format_sexpr().contains("Ambig"));
    let err = parse({ma_input:?}).unwrap_err();
    assert_eq!(err.code, {mc:?});
    assert_eq!((err.start, err.end), ({ms}, {me}));
    assert_eq!(err.rules.iter().map(String::as_str).collect::<Vec<_>>(), {mr:?});
}}
"#,
                mc = ma_err.code,
                ms = ma_err.start,
                me = ma_err.end,
                mr = ma_err.rules,
            ),
            "glr_mid_ambig",
        );

        // 3. Dead-branch ambiguity (`any_ambiguous_family == true` on pruned branch, unambiguous root):
        //    must verify ambiguity cleanly without consuming `builder` and materialize `root_sppf`.
        let dead_ambig = r#"
            use std.ws.WHITESPACE
            skip WHITESPACE

            start doc = ("p" ";")* body:choice ;
            choice = a "1" -> Amb | b "2" -> Clean ;
            a = a "+" a | "x" ;
            b = "x" "+" "x" "+" "x" ;
        "#;
        let (da_compiled, da_emitted) = compile_and_emit(dead_ambig, EngineKind::Glr);
        rustc_check_lib_and_empty_bin(dir.path(), &da_emitted, "glr_dead_ambig");
        let da_clean_input = "p; p; x + x + x 2";
        let da_clean_sexpr = format_sexpr(
            &interp_parse(&da_compiled, da_clean_input).unwrap(),
            &da_compiled.hir,
            &da_compiled.schema,
        );
        let da_amb_err = interp_parse(&da_compiled, "p; p; x + x + x 1").unwrap_err();
        assert_eq!(da_amb_err.code, "E_PARSE_AMBIGUOUS");
        run_driver(
            dir.path(),
            &da_emitted,
            &format!(
                r#"
fn main() {{
    let ok = parse({da_clean_input:?}).expect("dead-branch ambiguity must still accept");
    assert_eq!(ok.tree().format_sexpr(), {da_clean_sexpr:?});
    let err = parse("p; p; x + x + x 1").unwrap_err();
    assert_eq!(err.code, "E_PARSE_AMBIGUOUS");
    assert_eq!((err.start, err.end), ({ds}, {de}));
}}
"#,
                ds = da_amb_err.start,
                de = da_amb_err.end,
            ),
            "glr_dead_ambig",
        );

        // 4. Deterministic prefix followed by reduction-chain-into-unit-cycle conflict at EOF:
        //    dry-run must hand off at the shift boundary BEFORE reducing `b -> "x"` so `cur_nt_table`
        //    detects the `a <-> b` cycle and reports exact `E_PARSE_AMBIGUOUS`.
        let pre_cycle = r#"
            use std.ws.WHITESPACE
            skip WHITESPACE

            start doc = "k" a ;
            a = b ;
            b = a | "x" ;
        "#;
        let (pc_compiled, pc_emitted) = compile_and_emit(pre_cycle, EngineKind::Glr);
        rustc_check_lib_and_empty_bin(dir.path(), &pc_emitted, "glr_pre_cycle");
        let pc_err = interp_parse(&pc_compiled, "k x").unwrap_err();
        assert_eq!(pc_err.code, "E_PARSE_AMBIGUOUS");
        run_driver(
            dir.path(),
            &pc_emitted,
            &format!(
                r#"
fn main() {{
    let err = parse("k x").unwrap_err();
    assert_eq!(err.code, "E_PARSE_AMBIGUOUS");
    assert_eq!((err.start, err.end), ({ps}, {pe}));
    assert_eq!(err.rules.iter().map(String::as_str).collect::<Vec<_>>(), {pr:?});
}}
"#,
                ps = pc_err.start,
                pe = pc_err.end,
                pr = pc_err.rules,
            ),
            "glr_pre_cycle",
        );

        // 5. Deep right-recursive grammar with repeated local reduce/reduce conflicts:
        //    lazy-base GSS anchor must keep total work O(N) instead of O(N^2) and match
        //    interpret::glr CST identically.
        let deep_rrec = r#"
            start s = item s "!" | "z" ;
            item = first "b" "c" | second "b" "d" ;
            first = "a" ;
            second = "a" ;
        "#;
        let (dr_compiled, dr_emitted) = compile_and_emit(deep_rrec, EngineKind::Glr);
        rustc_check_lib_and_empty_bin(dir.path(), &dr_emitted, "glr_deep_rrec");
        let small_n = 15usize;
        let small_in = format!("{}z{}", "abc".repeat(small_n), "!".repeat(small_n));
        let small_sexpr = format_sexpr(
            &interp_parse(&dr_compiled, &small_in).unwrap(),
            &dr_compiled.hir,
            &dr_compiled.schema,
        );
        let deep_n = 2000usize;
        let deep_in = format!("{}z{}", "abc".repeat(deep_n), "!".repeat(deep_n));
        // Instrument `pull_det_frame` and `extract_linear_chain` in a test-only copy to prove
        // strictly linear promotion and extraction work independent of CPU speed.
        let dr_inst = dr_emitted
            .replacen(
                "fn pull_det_frame(&mut self, det_stack: &[DetFrame], orig_pending_len: u32) {",
                "fn pull_det_frame(&mut self, det_stack: &[DetFrame], orig_pending_len: u32) {\n            crate::PULL_COUNT.fetch_add(1, std::sync::atomic::Ordering::Relaxed);",
                1,
            )
            .replacen(
                "while cur != stop_at {",
                "while cur != stop_at {\n                crate::EXTRACT_STEPS.fetch_add(1, std::sync::atomic::Ordering::Relaxed);",
                1,
            );
        assert!(dr_inst.contains("PULL_COUNT") && dr_inst.contains("EXTRACT_STEPS"));
        run_driver(
            dir.path(),
            &dr_inst,
            &format!(
                r#"
static PULL_COUNT: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
static EXTRACT_STEPS: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
fn main() {{
    let p = parse({small_in:?}).expect("small right-recursive parses");
    assert_eq!(p.tree().format_sexpr(), {small_sexpr:?});
    PULL_COUNT.store(0, std::sync::atomic::Ordering::Relaxed);
    EXTRACT_STEPS.store(0, std::sync::atomic::Ordering::Relaxed);
    let big = parse({deep_in:?}).expect("deep right-recursive parses");
    let pulls = PULL_COUNT.load(std::sync::atomic::Ordering::Relaxed);
    let steps = EXTRACT_STEPS.load(std::sync::atomic::Ordering::Relaxed);
    assert!(
        pulls <= {deep_n} * 4,
        "expected linear lazy pulls for n={deep_n}, got {{pulls}}"
    );
    assert!(
        steps <= {deep_n} * 8,
        "expected linear chain extraction steps for n={deep_n}, got {{steps}}"
    );
    assert!(big.tree().format_sexpr().contains("First"));
}}
"#
            ),
            "glr_deep_rrec",
        );

        // 6. Dead-branch deep lazy pull + surviving shallow collapse + later deterministic use
        //    of preserved stack prefix: at lookahead `"y"`, `tail` pops 2 frames while `deep` pops
        //    4 frames (pulling `det_base_len` down to `"m"`), then `"1"` kills `deep` while `"2"`
        //    kills `tail`, exercising asymmetric `det_pending_base` + `in_place_end` collapse.
        let asym_pull = r#"
            use std.ws.WHITESPACE
            skip WHITESPACE

            start doc = "k" "m" inner "!" ;
            inner = "p" "q" tail "y" "1" -> One
                  | deep "y" "2"         -> Two ;
            deep = "p" "q" "a" "x" ;
            tail = "a" "x" ;
        "#;
        let (ap_compiled, ap_emitted) = compile_and_emit(asym_pull, EngineKind::Glr);
        rustc_check_lib_and_empty_bin(dir.path(), &ap_emitted, "glr_asym_pull");
        let ap_one = format_sexpr(
            &interp_parse(&ap_compiled, "k m p q a x y 1 !").unwrap(),
            &ap_compiled.hir,
            &ap_compiled.schema,
        );
        let ap_two = format_sexpr(
            &interp_parse(&ap_compiled, "k m p q a x y 2 !").unwrap(),
            &ap_compiled.hir,
            &ap_compiled.schema,
        );
        run_driver(
            dir.path(),
            &ap_emitted,
            &format!(
                r#"
fn main() {{
    assert_eq!(parse("k m p q a x y 1 !").unwrap().tree().format_sexpr(), {ap_one:?});
    assert_eq!(parse("k m p q a x y 2 !").unwrap().tree().format_sexpr(), {ap_two:?});
}}
"#
            ),
            "glr_asym_pull",
        );

        // 7. Growing single-predecessor GSS suffix above a merged 2-edge branch node:
        //    permanent `non_linear` memoization prevents O(N^2) failed `extract_linear_chain`
        //    walks while still allowing clean collapse once the branch resolves at `"c"` / `"d"`.
        let merged_suffix = r#"
            start s = f "b" tail "c" | g "b" tail "d" ;
            f = "a" ;
            g = "a" ;
            tail = "x" tail "!" | "z" ;
        "#;
        let (ms_compiled, ms_emitted) = compile_and_emit(merged_suffix, EngineKind::Glr);
        assert!(ms_emitted.contains("non_linear"));
        rustc_check_lib_and_empty_bin(dir.path(), &ms_emitted, "glr_merged_suffix");
        let ms_s1 = format!("ab{}z{}c", "x".repeat(8), "!".repeat(8));
        let ms_s2 = format!("ab{}z{}d", "x".repeat(8), "!".repeat(8));
        let ms_exp1 = format_sexpr(
            &interp_parse(&ms_compiled, &ms_s1).unwrap(),
            &ms_compiled.hir,
            &ms_compiled.schema,
        );
        let ms_exp2 = format_sexpr(
            &interp_parse(&ms_compiled, &ms_s2).unwrap(),
            &ms_compiled.hir,
            &ms_compiled.schema,
        );
        let ms_small_n = 500usize;
        let ms_small = format!("ab{}z{}c", "x".repeat(ms_small_n), "!".repeat(ms_small_n));
        let ms_n = 3000usize;
        let ms_big = format!("ab{}z{}c", "x".repeat(ms_n), "!".repeat(ms_n));
        // Instrument traversal & marking visits in a test-only copy to prove O(|GSS|)
        // amortized work independent of CPU speed (quadratic would exceed 4.5M visits).
        let ms_inst = ms_emitted
            .replacen(
                "while cur != stop_at {",
                "while cur != stop_at {\n                crate::VISIT_COUNT.fetch_add(1, std::sync::atomic::Ordering::Relaxed);",
                1,
            )
            .replacen(
                "for _ in 0..out.len() {",
                "for _ in 0..out.len() {\n                        crate::VISIT_COUNT.fetch_add(1, std::sync::atomic::Ordering::Relaxed);",
                1,
            );
        assert_eq!(ms_inst.matches("VISIT_COUNT").count(), 2);
        run_driver(
            dir.path(),
            &ms_inst,
            &format!(
                r#"
static VISIT_COUNT: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
fn main() {{
    assert_eq!(parse({ms_s1:?}).unwrap().tree().format_sexpr(), {ms_exp1:?});
    assert_eq!(parse({ms_s2:?}).unwrap().tree().format_sexpr(), {ms_exp2:?});
    VISIT_COUNT.store(0, std::sync::atomic::Ordering::Relaxed);
    let _ = parse({ms_small:?}).expect("medium merged suffix parses");
    let visits_small = VISIT_COUNT.load(std::sync::atomic::Ordering::Relaxed);
    VISIT_COUNT.store(0, std::sync::atomic::Ordering::Relaxed);
    let big = parse({ms_big:?}).expect("deep merged suffix parses");
    let visits = VISIT_COUNT.load(std::sync::atomic::Ordering::Relaxed);
    assert!(
        visits <= {ms_n} * 9,
        "expected linear non_linear-cached extraction visits for n={ms_n}, got {{visits}}"
    );
    assert!(
        visits <= visits_small * 7,
        "expected 6x input to scale linearly (small={{visits_small}}, big={{visits}})"
    );
    assert!(big.tree().format_sexpr().contains("F"));
}}
"#
            ),
            "glr_merged_suffix",
        );

        // 8. Zero-pop shift/reduce anchor conflict AND empty deterministic slice across conflict.
        let zpop_anchor = r#"
            start s = "k" choice "!" ;
            choice = a "x" "1" | "x" "2" ;
            a = () ;
        "#;
        let (zp_compiled, zp_emitted) = compile_and_emit(zpop_anchor, EngineKind::Glr);
        rustc_check_lib_and_empty_bin(dir.path(), &zp_emitted, "glr_zpop_anchor");
        let zp_1 = format_sexpr(
            &interp_parse(&zp_compiled, "kx1!").unwrap(),
            &zp_compiled.hir,
            &zp_compiled.schema,
        );
        let zp_2 = format_sexpr(
            &interp_parse(&zp_compiled, "kx2!").unwrap(),
            &zp_compiled.hir,
            &zp_compiled.schema,
        );
        run_driver(
            dir.path(),
            &zp_emitted,
            &format!(
                r#"
fn main() {{
    assert_eq!(parse("kx1!").unwrap().tree().format_sexpr(), {zp_1:?});
    assert_eq!(parse("kx2!").unwrap().tree().format_sexpr(), {zp_2:?});
}}
"#
            ),
            "glr_zpop_anchor",
        );

        let empty_slice = r#"
            start s = "k" opt body "!" ;
            opt = () ;
            body = first "b" "c" | second "b" "d" ;
            first = "a" ;
            second = "a" ;
        "#;
        let (es_compiled, es_emitted) = compile_and_emit(empty_slice, EngineKind::Glr);
        rustc_check_lib_and_empty_bin(dir.path(), &es_emitted, "glr_empty_slice");
        let es_1 = format_sexpr(
            &interp_parse(&es_compiled, "kabc!").unwrap(),
            &es_compiled.hir,
            &es_compiled.schema,
        );
        let es_2 = format_sexpr(
            &interp_parse(&es_compiled, "kabd!").unwrap(),
            &es_compiled.hir,
            &es_compiled.schema,
        );
        run_driver(
            dir.path(),
            &es_emitted,
            &format!(
                r#"
fn main() {{
    assert_eq!(parse("kabc!").unwrap().tree().format_sexpr(), {es_1:?});
    assert_eq!(parse("kabd!").unwrap().tree().format_sexpr(), {es_2:?});
}}
"#
            ),
            "glr_empty_slice",
        );
    }
}
