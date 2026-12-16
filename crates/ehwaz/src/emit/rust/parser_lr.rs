use std::fmt::Write;

use crate::arena::Idx;
use crate::emit::symbols::{Language, string_literal};
use crate::plan::{ACTION_PAYLOAD_MASK, ACTION_TAG_SHIFT, CompiledGrammar, LrPlan};
use crate::schema::TreeRecipe;

use super::names::RustNames;

pub(super) fn emit_lr_parser(
    out: &mut String,
    compiled: &CompiledGrammar,
    plan: &LrPlan,
    names: &RustNames,
) {
    let err_nk = &names.node_kind_variants[0];
    let none_fld = &names.field_none_variant;
    let has_trivia = !compiled.hir.trivia_terms.is_empty();

    let use_u16_action = plan.num_states < (1 << 14) && plan.productions.len() < (1 << 14);
    let use_u16_goto = plan.num_states < u16::MAX as u32;

    if use_u16_action {
        writeln!(
            out,
            "#[allow(dead_code)]
const LR_ACTION_TAG_SHIFT: u32 = 14;
#[allow(dead_code)]
const LR_ACTION_PAYLOAD_MASK: u16 = 0x3FFF;
#[allow(dead_code)]
const LR_ACTION_ERROR: u16 = 0;
#[allow(dead_code)]
const LR_ACTION_SHIFT: u16 = 1 << 14;
#[allow(dead_code)]
const LR_ACTION_REDUCE: u16 = 2 << 14;
#[allow(dead_code)]
const LR_ACTION_ACCEPT: u16 = 3 << 14;"
        )
        .ok();
    } else {
        writeln!(
            out,
            "#[allow(dead_code)]
const LR_ACTION_TAG_SHIFT: u32 = {ACTION_TAG_SHIFT};
#[allow(dead_code)]
const LR_ACTION_PAYLOAD_MASK: u32 = {ACTION_PAYLOAD_MASK};
#[allow(dead_code)]
const LR_ACTION_ERROR: u32 = 0;
#[allow(dead_code)]
const LR_ACTION_SHIFT: u32 = 1 << {ACTION_TAG_SHIFT};
#[allow(dead_code)]
const LR_ACTION_REDUCE: u32 = 2 << {ACTION_TAG_SHIFT};
#[allow(dead_code)]
const LR_ACTION_ACCEPT: u32 = 3 << {ACTION_TAG_SHIFT};"
        )
        .ok();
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

    if use_u16_action {
        let packed_action: Vec<u16> = plan
            .action
            .iter()
            .map(|&raw| {
                let tag = (raw >> ACTION_TAG_SHIFT) as u16;
                let payload = (raw & ACTION_PAYLOAD_MASK) as u16;
                (tag << 14) | payload
            })
            .collect();
        emit_u16_array(out, "LR_ACTION", &packed_action);
    } else {
        emit_u32_array(out, "LR_ACTION", &plan.action);
    }

    if use_u16_goto {
        let packed_goto: Vec<u16> = plan
            .goto
            .iter()
            .map(|&v| if v == u32::MAX { u16::MAX } else { v as u16 })
            .collect();
        emit_u16_array(out, "LR_GOTO", &packed_goto);
    } else {
        emit_u32_array(out, "LR_GOTO", &plan.goto);
    }

    writeln!(
        out,
        "#[allow(dead_code)]
#[derive(Clone, Copy)]
struct LrProd {{
    lhs: u32,
    node_kind: u32,
    slots_start: u32,
    rhs_len: u16,
    slots_len: u16,
}}"
    )
    .ok();

    let mut flat_slots: Vec<(u16, u32)> = Vec::new();
    if plan.productions.is_empty() {
        writeln!(out, "#[allow(dead_code)]\nconst LR_PRODS: &[LrProd] = &[];").ok();
    } else {
        writeln!(out, "#[allow(dead_code)]\nconst LR_PRODS: &[LrProd] = &[").ok();
        for p in &plan.productions {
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
            writeln!(
                out,
                "    LrProd {{ lhs: {}, node_kind: {}, slots_start: {s_start}, rhs_len: {}, slots_len: {s_len} }},",
                p.lhs, nk, p.rhs_len
            )
            .ok();
        }
        writeln!(out, "];").ok();
    }

    if flat_slots.is_empty() {
        writeln!(
            out,
            "#[allow(dead_code)]\nconst LR_SLOTS: &[(u16, u32)] = &[];"
        )
        .ok();
    } else {
        writeln!(
            out,
            "#[allow(dead_code)]\nconst LR_SLOTS: &[(u16, u32)] = &["
        )
        .ok();
        for (i, &(slot, field_raw)) in flat_slots.iter().enumerate() {
            if i % 10 == 0 {
                out.push_str("    ");
            }
            write!(out, "({slot}, {field_raw}),").ok();
            if i % 10 == 9 || i + 1 == flat_slots.len() {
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
    let goto_body = if use_u16_goto {
        "match LR_GOTO.get(idx).copied() {
        Some(v) if v != u16::MAX => Some(v as u32),
        _ => None,
    }"
    } else {
        "match LR_GOTO.get(idx).copied() {
        Some(v) if v != u32::MAX => Some(v),
        _ => None,
    }"
    };

    writeln!(
        out,
        "#[allow(dead_code)]
#[inline(always)]
fn lr_action_raw(state: u32, col: u16) -> {action_ret_ty} {{
    let c = col as usize;
    if c >= LR_NUM_TERMINALS {{
        return LR_ACTION_ERROR;
    }}
    let idx = state as usize * LR_NUM_TERMINALS + c;
    LR_ACTION.get(idx).copied().unwrap_or(LR_ACTION_ERROR)
}}

#[allow(dead_code)]
#[inline(always)]
fn lr_goto(state: u32, nt: u32) -> Option<u32> {{
    let n = nt as usize;
    if n >= LR_NUM_NONTERMINALS {{
        return None;
    }}
    let idx = state as usize * LR_NUM_NONTERMINALS + n;
    {goto_body}
}}

#[cold]
#[inline(never)]
#[allow(dead_code)]
fn lr_expected_terminals(state: u32) -> Vec<String> {{
    let row_start = state as usize * LR_NUM_TERMINALS;
    let row_end = row_start + LR_NUM_TERMINALS;
    let mut expected = Vec::new();
    if let Some(row) = LR_ACTION.get(row_start..row_end) {{
        for (col, &raw) in row.iter().enumerate() {{
            if (raw & !LR_ACTION_PAYLOAD_MASK) != LR_ACTION_ERROR {{
                let disp = TokenKind::from_u16(col as u16)
                    .map_or(\"<EOF>\", TokenKind::display);
                expected.push(disp.to_string());
            }}
        }}
    }}
    expected
}}

#[cold]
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
    if stack.len() <= rhs_len {{
        return None;
    }}
    let base = stack.len() - rhs_len;

    if prod.slots_len > 0 {{
        let slots_start = prod.slots_start as usize;
        let slots_end = slots_start + prod.slots_len as usize;
        for &(slot_u16, field_raw) in &LR_SLOTS[slots_start..slots_end] {{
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
            builder.tag_range(start, end, FieldId::from_u32(field_raw));
        }}
    }}

    let lhs_mark = if rhs_len > 0 {{
        stack[base].1
    }} else {{
        builder.mark()
    }};

    if prod.node_kind != u32::MAX {{
        builder.wrap(lhs_mark, NodeKind::from_u32(prod.node_kind));
    }}

    stack.truncate(base);
    let top_state = stack.last().map_or(0, |&(s, _)| s);
    let goto_state = lr_goto(top_state, prod.lhs)?;
    stack.push((goto_state, lhs_mark));
    Some(goto_state)
}}"
    )
    .ok();

    let (init_nt, load_lookahead, tok_len_expr, tok_at_fn) = if has_trivia {
        (
            "    let mut non_trivia = Vec::with_capacity(tokens.len());
    for (i, &is_t) in trivia_mask.iter().enumerate() {
        if !is_t {
            non_trivia.push(i as u32);
        }
    }",
            "if pos < non_trivia.len() {
        let idx = non_trivia[pos];
        (builder.token(idx).kind.as_u16(), idx)
    } else {
        (LR_EOF_COL, u32::MAX)
    }",
            "non_trivia.len()",
            "non_trivia[pos]",
        )
    } else {
        (
            "",
            "if pos < builder.tokens.len() {
        (builder.tokens[pos].kind.as_u16(), pos as u32)
    } else {
        (LR_EOF_COL, u32::MAX)
    }",
            "builder.tokens.len()",
            "pos as u32",
        )
    };

    writeln!(
        out,
        "#[allow(dead_code)]
pub fn parse<'src>(source: &'src str) -> Result<Parsed<'src>, ParseError> {{
    let (tokens, trivia_mask) = Lexer::tokenize(source)?;
{init_nt}
    let mut builder = TreeBuilder::new(source, tokens, trivia_mask);
    let mut stack: Vec<(u32, u32)> = Vec::with_capacity(64);
    stack.push((0, 0));
    let mut pos = 0usize;
    let mut state = 0u32;
    let (mut col, mut tok_idx_raw) = {load_lookahead};

    loop {{
        let raw = lr_action_raw(state, col);
        let tag = raw & !LR_ACTION_PAYLOAD_MASK;
        let payload = (raw & LR_ACTION_PAYLOAD_MASK) as u32;

        match tag {{
            LR_ACTION_SHIFT => {{
                if tok_idx_raw == u32::MAX {{
                    return Err(lr_build_error(source, &builder, None, state));
                }}
                let mark = builder.mark();
                builder.push_token(tok_idx_raw, FieldId::{none_fld});
                stack.push((payload, mark));
                state = payload;
                pos += 1;
                (col, tok_idx_raw) = {load_lookahead};
            }}
            LR_ACTION_REDUCE => {{
                let prod = LR_PRODS[payload as usize];
                if prod.rhs_len == 1 && prod.slots_len == 0 && prod.node_kind == u32::MAX {{
                    let len = stack.len();
                    if len < 2 {{
                        let tok_opt = (tok_idx_raw != u32::MAX).then_some(tok_idx_raw);
                        return Err(lr_build_error(source, &builder, tok_opt, state));
                    }}
                    let top_state = stack[len - 2].0;
                    let Some(goto_state) = lr_goto(top_state, prod.lhs) else {{
                        let tok_opt = (tok_idx_raw != u32::MAX).then_some(tok_idx_raw);
                        return Err(lr_build_error(source, &builder, tok_opt, state));
                    }};
                    stack[len - 1].0 = goto_state;
                    state = goto_state;
                }} else {{
                    let Some(goto_state) = lr_reduce(prod, &mut builder, &mut stack) else {{
                        let tok_opt = (tok_idx_raw != u32::MAX).then_some(tok_idx_raw);
                        return Err(lr_build_error(source, &builder, tok_opt, state));
                    }};
                    state = goto_state;
                }}
            }}
            LR_ACTION_ACCEPT => {{
                let tree = builder.finish_top();
                return Ok(Parsed {{ tree }});
            }}
            _ => {{
                let tok_opt = (tok_idx_raw != u32::MAX).then_some(tok_idx_raw);
                return Err(lr_build_error(source, &builder, tok_opt, state));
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
        Lexer::tokenize_recovering(source, options.max_errors);
{init_nt}
    let mut builder = TreeBuilder::new(source, tokens, trivia_mask);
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
