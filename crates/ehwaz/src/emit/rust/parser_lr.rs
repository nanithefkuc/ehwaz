use std::fmt::Write;

use crate::arena::Idx;
use crate::emit::symbols::{Language, string_literal};
use crate::plan::{
    ACTION_ACCEPT, ACTION_ERROR, ACTION_PAYLOAD_MASK, ACTION_REDUCE, ACTION_SHIFT,
    ACTION_TAG_SHIFT, CompiledGrammar, LrPlan,
};
use crate::schema::TreeRecipe;

use super::lr_compress::CombTable;
use super::names::RustNames;

const TAG_ERR: u8 = 0;
const TAG_SHIFT: u8 = 1;
const TAG_REDUCE: u8 = 2;
const TAG_ACCEPT: u8 = 3;
const TAG_UNIT: u8 = 4;

fn build_optimized_actions(plan: &LrPlan) -> Vec<(u8, u32)> {
    let num_states = plan.num_states as usize;
    let num_terms = plan.num_terminals as usize;
    let num_nts = plan.num_nonterminals as usize;

    // Identify transparent unit productions (rhs_len == 1, no slots, transparent).
    let unit_lhs: Vec<Option<u32>> = plan
        .productions
        .iter()
        .map(|p| {
            if p.rhs_len == 1
                && matches!(&p.recipe, TreeRecipe::Transparent { slots } if slots.is_empty())
            {
                Some(p.lhs)
            } else {
                None
            }
        })
        .collect();

    let mut actions: Vec<(u8, u32)> = Vec::with_capacity(plan.action.len());
    for &raw in &plan.action {
        let tag = raw & !ACTION_PAYLOAD_MASK;
        let payload = raw & ACTION_PAYLOAD_MASK;
        let entry = match tag {
            ACTION_SHIFT => (TAG_SHIFT, payload),
            ACTION_REDUCE => {
                if let Some(lhs) = unit_lhs.get(payload as usize).copied().flatten() {
                    (TAG_UNIT, lhs)
                } else {
                    (TAG_REDUCE, payload)
                }
            }
            ACTION_ACCEPT => (TAG_ACCEPT, 0),
            ACTION_ERROR => (TAG_ERR, 0),
            _ => (TAG_ERR, 0),
        };
        actions.push(entry);
    }

    // Build incoming predecessor list for every state so we can perform sound,
    // zero-state, unique-outcome unit-chain shortcutting.
    let mut preds: Vec<Vec<usize>> = vec![Vec::new(); num_states];
    for p in 0..num_states {
        let row = p * num_terms;
        for col in 0..num_terms {
            if actions[row + col].0 == TAG_SHIFT {
                let s = actions[row + col].1 as usize;
                if s < num_states && !preds[s].contains(&p) {
                    preds[s].push(p);
                }
            }
        }
        let grow = p * num_nts;
        for nt in 0..num_nts {
            let s = plan.goto[grow + nt];
            if s != u32::MAX {
                let su = s as usize;
                if su < num_states && !preds[su].contains(&p) {
                    preds[su].push(p);
                }
            }
        }
    }

    // Fixed-point closure: if ACTION[s, col] == UNIT(nt1) and for every predecessor p
    // of s, s2 = GOTO[p, nt1] exists and ACTION[s2, col] == UNIT(nt2) for the SAME
    // nt2 (!= nt1), rewrite ACTION[s, col] = UNIT(nt2).
    let max_passes = num_nts.clamp(1, 32);
    let mut next_actions = actions.clone();
    for _ in 0..max_passes {
        let mut changed = false;
        for (s, state_preds) in preds.iter().enumerate().take(num_states).skip(1) {
            if state_preds.is_empty() {
                continue;
            }
            let row = s * num_terms;
            for col in 0..num_terms {
                let (tag, nt1) = actions[row + col];
                if tag != TAG_UNIT {
                    continue;
                }
                let mut agreed_nt2: Option<u32> = None;
                let mut all_agree = true;
                for &p in state_preds {
                    let s2 = plan.goto[p * num_nts + nt1 as usize];
                    if s2 == u32::MAX || (s2 as usize) >= num_states {
                        all_agree = false;
                        break;
                    }
                    let (t2, nt2) = actions[s2 as usize * num_terms + col];
                    if t2 != TAG_UNIT || nt2 == nt1 {
                        all_agree = false;
                        break;
                    }
                    match agreed_nt2 {
                        None => agreed_nt2 = Some(nt2),
                        Some(prev) if prev == nt2 => {}
                        Some(_) => {
                            all_agree = false;
                            break;
                        }
                    }
                }
                if all_agree
                    && let Some(nt2) = agreed_nt2
                    && nt2 != nt1
                {
                    next_actions[row + col] = (TAG_UNIT, nt2);
                    changed = true;
                }
            }
        }
        actions.clone_from(&next_actions);
        if !changed {
            break;
        }
    }

    actions
}

pub(super) fn emit_lr_parser(
    out: &mut String,
    compiled: &CompiledGrammar,
    plan: &LrPlan,
    names: &RustNames,
) {
    let err_nk = &names.node_kind_variants[0];
    let none_fld = &names.field_none_variant;
    let has_trivia = !compiled.hir.trivia_terms.is_empty();

    let opt_actions = build_optimized_actions(plan);

    let use_u16_action = plan.num_states < (1 << 13)
        && plan.productions.len() < (1 << 13)
        && plan.num_nonterminals < (1 << 13);
    let use_u16_goto = plan.num_states < u16::MAX as u32;

    let state_stride = (plan.num_states as usize).next_power_of_two().max(1);
    let act_stride = (plan.num_terminals as usize).next_power_of_two().max(1);
    let goto_stride = (plan.num_nonterminals as usize).next_power_of_two().max(1);
    let use_2d_tables = use_u16_action
        && use_u16_goto
        && state_stride.saturating_mul(act_stride) <= 65_536
        && state_stride.saturating_mul(goto_stride) <= 65_536;

    if use_u16_action {
        writeln!(
            out,
            "#[allow(dead_code)]
const LR_ACTION_PAYLOAD_MASK: u16 = 0x1FFF;
#[allow(dead_code)]
const LR_ACTION_ERROR: u16 = 0;
#[allow(dead_code)]
const LR_ACTION_SHIFT: u16 = 1 << 13;
#[allow(dead_code)]
const LR_ACTION_REDUCE: u16 = 2 << 13;
#[allow(dead_code)]
const LR_ACTION_ACCEPT: u16 = 3 << 13;
#[allow(dead_code)]
const LR_ACTION_UNIT: u16 = 4 << 13;"
        )
        .ok();
    } else {
        let shift = 29u32;
        let mask = (1u32 << shift) - 1;
        writeln!(
            out,
            "#[allow(dead_code)]
const LR_ACTION_PAYLOAD_MASK: u32 = {mask};
#[allow(dead_code)]
const LR_ACTION_ERROR: u32 = 0;
#[allow(dead_code)]
const LR_ACTION_SHIFT: u32 = 1 << {shift};
#[allow(dead_code)]
const LR_ACTION_REDUCE: u32 = 2 << {shift};
#[allow(dead_code)]
const LR_ACTION_ACCEPT: u32 = 3 << {shift};
#[allow(dead_code)]
const LR_ACTION_UNIT: u32 = 4 << {shift};"
        )
        .ok();
        let _ = (ACTION_TAG_SHIFT, ACTION_PAYLOAD_MASK);
    }

    writeln!(
        out,
        "#[allow(dead_code)]
const LR_NUM_STATES: usize = {};
#[allow(dead_code)]
const LR_NUM_TERMINALS: usize = {};
#[allow(dead_code)]
const LR_NUM_NONTERMINALS: usize = {};
#[allow(dead_code)]
const LR_EOF_COL: u16 = {};",
        plan.num_states,
        plan.num_terminals,
        plan.num_nonterminals,
        plan.num_terminals.saturating_sub(1),
    )
    .ok();

    if use_2d_tables {
        let packed_action: Vec<u16> = opt_actions
            .iter()
            .map(|&(tag, payload)| ((tag as u16) << 13) | (payload as u16))
            .collect();
        emit_u16_array(out, "LR_ACTION_RAW", &packed_action);

        let packed_goto: Vec<u16> = plan
            .goto
            .iter()
            .map(|&v| if v == u32::MAX { u16::MAX } else { v as u16 })
            .collect();
        emit_u16_array(out, "LR_GOTO_RAW", &packed_goto);

        let state_mask = state_stride - 1;
        let act_mask = act_stride - 1;
        let goto_mask = goto_stride - 1;
        writeln!(
            out,
            "#[allow(dead_code)]
const LR_STATE_MASK: usize = {state_mask};
#[allow(dead_code)]
const LR_ACT_MASK: usize = {act_mask};
#[allow(dead_code)]
const LR_GOTO_MASK: usize = {goto_mask};
#[allow(dead_code)]
const LR_ACTION: [[u16; {act_stride}]; {state_stride}] = {{
    let mut table = [[0u16; {act_stride}]; {state_stride}];
    let mut s = 0usize;
    while s < LR_NUM_STATES {{
        let mut c = 0usize;
        while c < LR_NUM_TERMINALS {{
            table[s][c] = LR_ACTION_RAW[s * LR_NUM_TERMINALS + c];
            c += 1;
        }}
        s += 1;
    }}
    table
}};
#[allow(dead_code)]
const LR_GOTO: [[u16; {goto_stride}]; {state_stride}] = {{
    let mut table = [[u16::MAX; {goto_stride}]; {state_stride}];
    let mut s = 0usize;
    while s < LR_NUM_STATES {{
        let mut n = 0usize;
        while n < LR_NUM_NONTERMINALS {{
            table[s][n] = LR_GOTO_RAW[s * LR_NUM_NONTERMINALS + n];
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
            opt_actions
                .iter()
                .map(|&(tag, payload)| ((tag as u32) << 13) | payload)
                .collect()
        } else {
            opt_actions
                .iter()
                .map(|&(tag, payload)| ((tag as u32) << 29) | payload)
                .collect()
        };
        let act_comb = CombTable::build(
            &flat_action,
            plan.num_states as usize,
            plan.num_terminals as usize,
            0,
        );
        act_comb.emit_consts(out, "", "LR_ACT", use_u16_action);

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
        goto_comb.emit_consts(out, "", "LR_GOTO", use_u16_goto);
    }

    writeln!(
        out,
        "#[allow(dead_code)]
#[derive(Clone, Copy)]
struct LrProd {{
    lhs: u32,
    node_kind: Option<NodeKind>,
    slots_start: u32,
    rhs_len: u16,
    slots_len: u16,
}}"
    )
    .ok();

    let mut flat_slots: Vec<(u16, String)> = Vec::new();
    if plan.productions.is_empty() {
        writeln!(out, "#[allow(dead_code)]\nconst LR_PRODS: &[LrProd] = &[];").ok();
    } else {
        writeln!(out, "#[allow(dead_code)]\nconst LR_PRODS: &[LrProd] = &[").ok();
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
                let fld_var = names.field_variant(sr.field).to_string();
                flat_slots.push((sr.slot, fld_var));
            }
            writeln!(
                out,
                "    LrProd {{ lhs: {}, node_kind: {nk_expr}, slots_start: {s_start}, rhs_len: {}, slots_len: {s_len} }},",
                p.lhs, p.rhs_len
            )
            .ok();
        }
        writeln!(out, "];").ok();
    }

    if flat_slots.is_empty() {
        writeln!(
            out,
            "#[allow(dead_code)]\nconst LR_SLOTS: &[(u16, FieldId)] = &[];"
        )
        .ok();
    } else {
        writeln!(
            out,
            "#[allow(dead_code)]\nconst LR_SLOTS: &[(u16, FieldId)] = &["
        )
        .ok();
        for (i, (slot, fld_var)) in flat_slots.iter().enumerate() {
            if i % 6 == 0 {
                out.push_str("    ");
            }
            write!(out, "({slot}, FieldId::{fld_var}),").ok();
            if i % 6 == 5 || i + 1 == flat_slots.len() {
                out.push('\n');
            } else {
                out.push(' ');
            }
        }
        writeln!(out, "];").ok();
    }

    write!(
        out,
        "#[allow(dead_code)]\nconst LR_RULE_NAMES: &[&str] = &["
    )
    .ok();
    for (i, rule) in compiled.hir.rules.values().iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        out.push_str(&string_literal(Language::Rust, &rule.name));
    }
    writeln!(out, "];").ok();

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
    emit_u32_array(out, "LR_STATE_CTX_START", &ctx_start);
    emit_u32_array(out, "LR_STATE_CTX_LEN", &ctx_len);
    emit_u32_array(out, "LR_STATE_CTX_RULES", &ctx_rules);

    let action_ret_ty = if use_u16_action { "u16" } else { "u32" };

    if use_2d_tables {
        writeln!(
            out,
            "#[allow(dead_code)]
#[inline(always)]
fn lr_action_raw(state: u32, col: u16) -> u16 {{
    LR_ACTION[state as usize & LR_STATE_MASK][col as usize & LR_ACT_MASK]
}}

#[allow(dead_code)]
#[inline(always)]
fn lr_goto(state: u32, nt: u32) -> Option<u32> {{
    let v = LR_GOTO[state as usize & LR_STATE_MASK][nt as usize & LR_GOTO_MASK];
    if v != u16::MAX {{ Some(v as u32) }} else {{ None }}
}}

#[cold]
#[inline(never)]
#[allow(dead_code)]
fn lr_expected_terminals(state: u32) -> Vec<String> {{
    let mut expected = Vec::new();
    let s = state as usize;
    if s < LR_NUM_STATES {{
        let row = &LR_ACTION[s][..LR_NUM_TERMINALS];
        for (col, &raw) in row.iter().enumerate() {{
            if (raw & !LR_ACTION_PAYLOAD_MASK) != LR_ACTION_ERROR {{
                let disp = TokenKind::from_u16(col as u16)
                    .map_or(\"<EOF>\", TokenKind::display);
                expected.push(disp.to_string());
            }}
        }}
    }}
    expected
}}"
        )
        .ok();
    } else {
        writeln!(
            out,
            "#[allow(dead_code)]
#[inline(always)]
fn lr_action_raw(state: u32, col: u16) -> {action_ret_ty} {{
    let s = state as usize;
    let c = col as usize;
    if s >= LR_NUM_STATES || c >= LR_NUM_TERMINALS {{
        return LR_ACTION_ERROR;
    }}
    let row = LR_ACT_ROW[s] as usize;
    let idx = (LR_ACT_BASE[row] as isize + c as isize) as usize;
    if idx < LR_ACT_CHECK.len() && LR_ACT_CHECK[idx] as usize == row {{
        LR_ACT_DATA[idx]
    }} else {{
        LR_ACTION_ERROR
    }}
}}

#[allow(dead_code)]
#[inline(always)]
fn lr_goto(state: u32, nt: u32) -> Option<u32> {{
    let s = state as usize;
    let n = nt as usize;
    if s >= LR_NUM_STATES || n >= LR_NUM_NONTERMINALS {{
        return None;
    }}
    let row = LR_GOTO_ROW[s] as usize;
    let idx = (LR_GOTO_BASE[row] as isize + n as isize) as usize;
    if idx < LR_GOTO_CHECK.len() && LR_GOTO_CHECK[idx] as usize == row {{
        Some(LR_GOTO_DATA[idx] as u32)
    }} else {{
        None
    }}
}}

#[cold]
#[inline(never)]
#[allow(dead_code)]
fn lr_expected_terminals(state: u32) -> Vec<String> {{
    let mut expected = Vec::new();
    if (state as usize) < LR_NUM_STATES {{
        for col in 0..LR_NUM_TERMINALS {{
            let raw = lr_action_raw(state, col as u16);
            if (raw & !LR_ACTION_PAYLOAD_MASK) != LR_ACTION_ERROR {{
                let disp = TokenKind::from_u16(col as u16)
                    .map_or(\"<EOF>\", TokenKind::display);
                expected.push(disp.to_string());
            }}
        }}
    }}
    expected
}}"
        )
        .ok();
    }

    writeln!(
        out,
        "#[cold]
#[inline(never)]
#[allow(dead_code)]
fn lr_state_rules(state: u32) -> Vec<String> {{
    let s = state as usize;
    let Some(&start) = LR_STATE_CTX_START.get(s) else {{
        return Vec::new();
    }};
    let Some(&len) = LR_STATE_CTX_LEN.get(s) else {{
        return Vec::new();
    }};
    let start_i = start as usize;
    let end_i = start_i.saturating_add(len as usize).min(LR_STATE_CTX_RULES.len());
    if start_i >= end_i {{
        return Vec::new();
    }}
    LR_STATE_CTX_RULES[start_i..end_i]
        .iter()
        .filter_map(|&rid| LR_RULE_NAMES.get(rid as usize).map(|r| (*r).to_string()))
        .collect()
}}

#[cold]
#[inline(never)]
#[allow(dead_code)]
fn lr_build_error(
    source: &str,
    builder: &TreeBuilder<'_>,
    tok_idx_opt: Option<u32>,
    state: u32,
) -> ParseError {{
    let (start, end, found_disp) = match tok_idx_opt {{
        Some(tok_idx) => {{
            let tok = builder.token(tok_idx);
            (tok.start, tok.end, tok.kind.display())
        }}
        None => {{
            let eof = source.len() as u32;
            (eof, eof, \"<EOF>\")
        }}
    }};
    let expected = lr_expected_terminals(state);
    let rules = lr_state_rules(state);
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

#[allow(dead_code)]
#[inline(always)]
fn lr_reduce(
    prod: LrProd,
    builder: &mut TreeBuilder<'_>,
    stack: &mut Vec<(u32, u32)>,
) -> Option<u32> {{
    let rhs_len = prod.rhs_len as usize;
    let slen = stack.len();
    if slen <= rhs_len {{
        return None;
    }}
    if rhs_len == 1 && prod.slots_len == 0 {{
        let top_state = stack[slen - 2].0;
        if let Some(nk) = prod.node_kind {{
            let lhs_mark = stack[slen - 1].1;
            builder.wrap(lhs_mark, nk);
        }}
        let goto_state = lr_goto(top_state, prod.lhs)?;
        stack[slen - 1].0 = goto_state;
        return Some(goto_state);
    }}

    let base = slen - rhs_len;

    if prod.slots_len > 0 {{
        let slots_start = prod.slots_start as usize;
        let slots_end = slots_start + prod.slots_len as usize;
        for &(slot_u16, field) in &LR_SLOTS[slots_start..slots_end] {{
            let slot_i = slot_u16 as usize;
            let start = if slot_i < rhs_len {{
                stack[base + slot_i].1
            }} else {{
                builder.pending_len() as u32
            }};
            let end = if slot_i + 1 < rhs_len {{
                stack[base + slot_i + 1].1
            }} else {{
                builder.pending_len() as u32
            }};
            builder.tag_range(start, end, field);
        }}
    }}

    let lhs_mark = if rhs_len > 0 {{
        stack[base].1
    }} else {{
        builder.mark()
    }};

    if let Some(nk) = prod.node_kind {{
        builder.wrap(lhs_mark, nk);
    }}

    stack.truncate(base);
    let top_state = stack.last().map_or(0, |&(s, _)| s);
    let goto_state = lr_goto(top_state, prod.lhs)?;
    stack.push((goto_state, lhs_mark));
    Some(goto_state)
}}"
    )
    .ok();

    let (
        init_nt,
        load_col_init,
        load_col_next,
        shift_tok_idx,
        cur_tok_opt,
        tok_len_expr,
        tok_at_fn,
    ) = if has_trivia {
        (
            "    let mut non_trivia = Vec::with_capacity(trivia_mask.len() + 1);
    for (i, &is_t) in trivia_mask.iter().enumerate() {
        if !is_t {
            non_trivia.push(i as u32);
        }
    }
    let token_count = non_trivia.len();
    let eof_idx = (tokens.len() - 1) as u32;
    non_trivia.push(eof_idx);",
            "builder.token(non_trivia[0]).kind.as_u16()",
            "builder.token(non_trivia[pos]).kind.as_u16()",
            "non_trivia[pos]",
            "(pos < token_count).then(|| non_trivia[pos])",
            "token_count",
            "non_trivia[pos]",
        )
    } else {
        (
            "    let token_count = tokens.len() - 1;",
            "builder.tokens[0].kind.as_u16()",
            "builder.tokens[pos].kind.as_u16()",
            "pos as u32",
            "(pos < token_count).then_some(pos as u32)",
            "token_count",
            "pos as u32",
        )
    };

    writeln!(
        out,
        "#[allow(dead_code)]
pub fn parse<'src>(source: &'src str) -> Result<Parsed<'src>, ParseError> {{
    let (tokens, trivia_mask) = Lexer::tokenize_with_sentinels::<1>(source)?;
{init_nt}
    let mut builder = TreeBuilder::new_with_sentinels(source, tokens, trivia_mask, 1);
    let mut stack: Vec<(u32, u32)> = Vec::with_capacity(64);
    stack.push((0, 0));
    let mut pos = 0usize;
    let mut state = 0u32;
    let mut col = {load_col_init};
    let mut raw = lr_action_raw(state, col);

    loop {{
        let tag = raw & !LR_ACTION_PAYLOAD_MASK;
        let payload = (raw & LR_ACTION_PAYLOAD_MASK) as u32;

        match tag {{
            LR_ACTION_SHIFT => {{
                if pos >= token_count {{
                    return Err(lr_build_error(source, &builder, None, state));
                }}
                let mark = builder.mark();
                builder.push_token({shift_tok_idx}, FieldId::{none_fld});
                stack.push((payload, mark));
                state = payload;
                pos += 1;
                col = {load_col_next};
                raw = lr_action_raw(state, col);
            }}
            LR_ACTION_UNIT => {{
                let slen = stack.len();
                if slen < 2 {{
                    return Err(lr_build_error(source, &builder, {cur_tok_opt}, state));
                }}
                let top_state = stack[slen - 2].0;
                let mut nt = payload;
                loop {{
                    let Some(goto_state) = lr_goto(top_state, nt) else {{
                        return Err(lr_build_error(source, &builder, {cur_tok_opt}, state));
                    }};
                    state = goto_state;
                    raw = lr_action_raw(state, col);
                    if (raw & !LR_ACTION_PAYLOAD_MASK) != LR_ACTION_UNIT {{
                        break;
                    }}
                    nt = (raw & LR_ACTION_PAYLOAD_MASK) as u32;
                }}
                stack[slen - 1].0 = state;
            }}
            LR_ACTION_REDUCE => {{
                let prod = LR_PRODS[payload as usize];
                let Some(goto_state) = lr_reduce(prod, &mut builder, &mut stack) else {{
                    return Err(lr_build_error(source, &builder, {cur_tok_opt}, state));
                }};
                state = goto_state;
                raw = lr_action_raw(state, col);
            }}
            LR_ACTION_ACCEPT => {{
                let tree = builder.finish_top();
                return Ok(Parsed {{ tree }});
            }}
            _ => {{
                return Err(lr_build_error(source, &builder, {cur_tok_opt}, state));
            }}
        }}
    }}
}}

#[allow(dead_code)]
pub fn parse_recovering<'src>(
    source: &'src str,
    options: RecoveryOptions,
) -> ParseReport<'src> {{
    let (tokens, trivia_mask, mut errors) =
        Lexer::tokenize_recovering_with_sentinels::<1>(source, options.max_errors);
{init_nt}
    let mut builder = TreeBuilder::new_with_sentinels(source, tokens, trivia_mask, 1);
    let mut stack: Vec<(u32, u32)> = Vec::with_capacity(64);
    stack.push((0, 0));
    let mut pos = 0usize;
    let mut ops_without_advance = 0usize;

    loop {{
        let state = stack.last().map_or(0, |&(s, _)| s);
        let (col, tok_idx_opt) = if pos < {tok_len_expr} {{
            let tok_idx = {tok_at_fn};
            (builder.token(tok_idx).kind.as_u16(), Some(tok_idx))
        }} else {{
            (LR_EOF_COL, None)
        }};

        let raw = lr_action_raw(state, col);
        let tag = raw & !LR_ACTION_PAYLOAD_MASK;
        let payload = (raw & LR_ACTION_PAYLOAD_MASK) as u32;

        match tag {{
            LR_ACTION_SHIFT => {{
                if let Some(tok_idx) = tok_idx_opt {{
                    let mark = builder.mark();
                    builder.push_token(tok_idx, FieldId::{none_fld});
                    stack.push((payload, mark));
                    pos += 1;
                    ops_without_advance = 0;
                }} else {{
                    break;
                }}
            }}
            LR_ACTION_UNIT => {{
                ops_without_advance += 1;
                let slen = stack.len();
                let next_ok = if ops_without_advance <= slen + 64 && slen >= 2 {{
                    if let Some(goto_state) = lr_goto(stack[slen - 2].0, payload) {{
                        stack[slen - 1].0 = goto_state;
                        true
                    }} else {{
                        false
                    }}
                }} else {{
                    false
                }};
                if !next_ok {{
                    if let Some(tok_idx) = tok_idx_opt {{
                        let m = builder.mark();
                        builder.push_token(tok_idx, FieldId::{none_fld});
                        builder.wrap(m, NodeKind::{err_nk});
                        pos += 1;
                        ops_without_advance = 0;
                    }} else {{
                        break;
                    }}
                }}
            }}
            LR_ACTION_REDUCE => {{
                ops_without_advance += 1;
                if ops_without_advance > stack.len() + 64
                    || lr_reduce(LR_PRODS[payload as usize], &mut builder, &mut stack).is_none()
                {{
                    if let Some(tok_idx) = tok_idx_opt {{
                        let m = builder.mark();
                        builder.push_token(tok_idx, FieldId::{none_fld});
                        builder.wrap(m, NodeKind::{err_nk});
                        pos += 1;
                        ops_without_advance = 0;
                    }} else {{
                        break;
                    }}
                }}
            }}
            LR_ACTION_ACCEPT => {{
                break;
            }}
            _ => {{
                if errors.len() >= options.max_errors {{
                    break;
                }}
                errors.push(lr_build_error(source, &builder, tok_idx_opt, state));

                let mut recovered = false;
                if ops_without_advance < 16 {{
                    let mut best: Option<(usize, u32)> = None;
                    for depth in (0..stack.len()).rev() {{
                        let st = stack[depth].0;
                        for nt in 0..LR_NUM_NONTERMINALS {{
                            if let Some(goto_state) = lr_goto(st, nt as u32) {{
                                let next_raw = lr_action_raw(goto_state, col);
                                if (next_raw & !LR_ACTION_PAYLOAD_MASK) != LR_ACTION_ERROR {{
                                    best = Some((depth, goto_state));
                                    break;
                                }}
                            }}
                        }}
                        if best.is_some() {{
                            break;
                        }}
                    }}

                    if let Some((depth, goto_state)) = best {{
                        let err_mark = if depth + 1 < stack.len() {{
                            stack[depth + 1].1
                        }} else {{
                            builder.mark()
                        }};
                        stack.truncate(depth + 1);
                        builder.wrap(err_mark, NodeKind::{err_nk});
                        stack.push((goto_state, err_mark));
                        ops_without_advance += 1;
                        recovered = true;
                    }}
                }}

                if !recovered {{
                    if let Some(tok_idx) = tok_idx_opt {{
                        let err_mark = builder.mark();
                        builder.push_token(tok_idx, FieldId::{none_fld});
                        builder.wrap(err_mark, NodeKind::{err_nk});
                        pos += 1;
                        ops_without_advance = 0;
                    }} else {{
                        break;
                    }}
                }}
            }}
        }}
    }}

    if pos < {tok_len_expr} {{
        let err_mark = builder.mark();
        while pos < {tok_len_expr} {{
            builder.push_token({tok_at_fn}, FieldId::{none_fld});
            pos += 1;
        }}
        builder.wrap(err_mark, NodeKind::{err_nk});
    }}

    let tree = builder.finish_top();
    ParseReport {{ tree, errors }}
}}"
    )
    .ok();
}

fn emit_u32_array(out: &mut String, name: &str, values: &[u32]) {
    if values.is_empty() {
        writeln!(out, "#[allow(dead_code)]\nconst {name}: &[u32] = &[];").ok();
        return;
    }
    writeln!(out, "#[allow(dead_code)]\nconst {name}: &[u32] = &[").ok();
    for (i, &v) in values.iter().enumerate() {
        if i % 20 == 0 {
            out.push_str("    ");
        }
        write!(out, "{v},").ok();
        if i % 20 == 19 || i + 1 == values.len() {
            out.push('\n');
        } else {
            out.push(' ');
        }
    }
    writeln!(out, "];").ok();
}

fn emit_u16_array(out: &mut String, name: &str, values: &[u16]) {
    if values.is_empty() {
        writeln!(out, "#[allow(dead_code)]\nconst {name}: &[u16] = &[];").ok();
        return;
    }
    writeln!(out, "#[allow(dead_code)]\nconst {name}: &[u16] = &[").ok();
    for (i, &v) in values.iter().enumerate() {
        if i % 20 == 0 {
            out.push_str("    ");
        }
        write!(out, "{v},").ok();
        if i % 20 == 19 || i + 1 == values.len() {
            out.push('\n');
        } else {
            out.push(' ');
        }
    }
    writeln!(out, "];").ok();
}
