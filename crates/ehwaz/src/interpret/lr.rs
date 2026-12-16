use crate::arena::{FieldId, NodeKindId};
use crate::cst::{Token, Tree, TreeBuilder};
use crate::plan::{CompiledGrammar, LrAction, LrPlan};
use crate::schema::TreeRecipe;

use super::lex::LexOutput;
use super::types::{ParseError, ParseReport};
use super::{
    current_error_location, finalize_recovering_builder, format_term_kind, rule_names_from_ids,
    wrap_remaining_tokens_as_error,
};

pub(crate) fn parse_lr<'src>(
    compiled: &CompiledGrammar,
    plan: &LrPlan,
    source: &'src str,
    lex: LexOutput,
) -> Result<Tree<'src>, ParseError> {
    match run_lr(compiled, plan, source, lex, false, 1) {
        Ok((tree, _)) => Ok(tree),
        Err(err) => Err(err),
    }
}

pub(crate) fn parse_lr_recovering<'src>(
    compiled: &CompiledGrammar,
    plan: &LrPlan,
    source: &'src str,
    lex: LexOutput,
    max_errors: usize,
) -> ParseReport<'src> {
    match run_lr(compiled, plan, source, lex, true, max_errors.max(1)) {
        Ok((tree, errors)) => ParseReport { tree, errors },
        Err(err) => unreachable!("recovering LR parser never returns Err: {err}"),
    }
}

fn run_lr<'src>(
    compiled: &CompiledGrammar,
    plan: &LrPlan,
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
    let mut builder = TreeBuilder::new(source, tokens.clone(), trivia_mask);
    let mut stack: Vec<(u32, u32)> = vec![(0, 0)];
    let mut pos = 0usize;
    let mut last_synthetic_pos: Option<usize> = None;
    let mut reduce_streak = 0usize;
    let mut accepted = false;
    let max_reduce_streak = plan.productions.len().saturating_add(64);

    loop {
        let state = stack.last().map_or(0, |&(s, _)| s);
        let (col, tok_idx_opt) = if let Some(&tok_idx) = non_trivia.get(pos) {
            let kind = tokens.get(tok_idx as usize).map_or(eof_col, |tok| tok.kind);
            (kind, Some(tok_idx))
        } else {
            (eof_col, None)
        };

        match plan.action_at(state, col) {
            LrAction::Shift(next_state) => {
                let Some(tok_idx) = tok_idx_opt else {
                    let err = make_lr_error(
                        compiled,
                        plan,
                        source,
                        &tokens,
                        &non_trivia,
                        pos,
                        state,
                        eof_col,
                    );
                    if !recovering {
                        return Err(err);
                    }
                    if errors.len() < max_errors {
                        errors.push(err);
                    }
                    break;
                };
                let mark = builder.mark();
                builder.push_token(tok_idx, FieldId::NONE);
                stack.push((next_state, mark));
                pos += 1;
                last_synthetic_pos = None;
                reduce_streak = 0;
            }
            LrAction::Reduce(prod_id) => {
                let Some(prod) = plan.productions.get(prod_id as usize) else {
                    let err = make_lr_error(
                        compiled,
                        plan,
                        source,
                        &tokens,
                        &non_trivia,
                        pos,
                        state,
                        eof_col,
                    );
                    if !recovering {
                        return Err(err);
                    }
                    if errors.len() < max_errors {
                        errors.push(err);
                    }
                    break;
                };
                let rhs_len = prod.rhs_len as usize;
                if rhs_len >= stack.len() {
                    let err = make_lr_error(
                        compiled,
                        plan,
                        source,
                        &tokens,
                        &non_trivia,
                        pos,
                        state,
                        eof_col,
                    );
                    if !recovering {
                        return Err(err);
                    }
                    if errors.len() < max_errors {
                        errors.push(err);
                    }
                    break;
                }
                let base = stack.len() - rhs_len;

                let slots = match &prod.recipe {
                    TreeRecipe::Transparent { slots } | TreeRecipe::Construct { slots, .. } => {
                        slots
                    }
                };
                for sr in slots {
                    let slot_i = sr.slot as usize;
                    let start = if slot_i < rhs_len {
                        stack[base + slot_i].1
                    } else {
                        builder.pending_len() as u32
                    };
                    let end = if slot_i + 1 < rhs_len {
                        stack[base + slot_i + 1].1
                    } else {
                        builder.pending_len() as u32
                    };
                    builder.tag_range(start, end, sr.field);
                }

                let lhs_mark = if rhs_len > 0 {
                    stack[base].1
                } else {
                    builder.mark()
                };

                if let TreeRecipe::Construct { kind, .. } = prod.recipe {
                    builder.wrap(lhs_mark, kind);
                }

                stack.truncate(base);
                let top_state = stack.last().map_or(0, |&(s, _)| s);
                let Some(goto_state) = plan.goto_at(top_state, prod.lhs) else {
                    let err = make_lr_error(
                        compiled,
                        plan,
                        source,
                        &tokens,
                        &non_trivia,
                        pos,
                        top_state,
                        eof_col,
                    );
                    if !recovering {
                        return Err(err);
                    }
                    if errors.len() < max_errors {
                        errors.push(err);
                    }
                    break;
                };
                stack.push((goto_state, lhs_mark));
                reduce_streak += 1;
                if recovering && reduce_streak > max_reduce_streak + stack.len() {
                    break;
                }
            }
            LrAction::Accept => {
                if !recovering {
                    return Ok((builder.finish_top(), errors));
                }
                accepted = true;
                break;
            }
            LrAction::Error => {
                let err = make_lr_error(
                    compiled,
                    plan,
                    source,
                    &tokens,
                    &non_trivia,
                    pos,
                    state,
                    eof_col,
                );
                if !recovering {
                    return Err(err);
                }
                if errors.len() >= max_errors {
                    break;
                }
                errors.push(err);

                // 1. Single-token skip if the very next token makes progress in the current state.
                if let Some(&cur_tok_idx) = non_trivia.get(pos) {
                    let next_col = non_trivia
                        .get(pos + 1)
                        .and_then(|&idx| tokens.get(idx as usize))
                        .map_or(eof_col, |t| t.kind);
                    if plan.action_at(state, next_col) != LrAction::Error {
                        let m = builder.mark();
                        builder.push_token(cur_tok_idx, FieldId::NONE);
                        builder.wrap(m, NodeKindId(0));
                        pos += 1;
                        last_synthetic_pos = None;
                        reduce_streak = 0;
                        continue;
                    }
                }

                // 2. Stack-assisted error completion (at most once per token position):
                //    (a) complete a missing nonterminal on stack, or
                //    (b) synthesize a missing shiftable terminal in the current state.
                if last_synthetic_pos != Some(pos) {
                    if let Some((stack_idx, goto_state)) = find_recovery_goto(plan, &stack, col) {
                        let err_mark = if stack_idx + 1 < stack.len() {
                            stack[stack_idx + 1].1
                        } else {
                            builder.mark()
                        };
                        builder.wrap(err_mark, NodeKindId(0));
                        stack.truncate(stack_idx + 1);
                        stack.push((goto_state, err_mark));
                        last_synthetic_pos = Some(pos);
                        reduce_streak = 0;
                        continue;
                    }
                    if let Some(next_state) = find_recovery_shift(plan, state, col, eof_col) {
                        let err_mark = builder.mark();
                        builder.wrap(err_mark, NodeKindId(0));
                        stack.push((next_state, err_mark));
                        last_synthetic_pos = Some(pos);
                        reduce_streak = 0;
                        continue;
                    }
                }

                // 3. Otherwise skip the offending token if not at EOF.
                if let Some(&cur_tok_idx) = non_trivia.get(pos) {
                    let m = builder.mark();
                    builder.push_token(cur_tok_idx, FieldId::NONE);
                    builder.wrap(m, NodeKindId(0));
                    pos += 1;
                    last_synthetic_pos = None;
                    reduce_streak = 0;
                    continue;
                }

                // 4. At EOF with no viable recovery transition: terminate cleanly.
                break;
            }
        }
    }

    wrap_remaining_tokens_as_error(&mut builder, &non_trivia, &mut pos);
    let tree = if !accepted {
        builder.wrap(0, NodeKindId(0));
        builder.finish_top()
    } else {
        finalize_recovering_builder(builder)
    };
    Ok((tree, errors))
}

fn find_recovery_goto(plan: &LrPlan, stack: &[(u32, u32)], col: u16) -> Option<(usize, u32)> {
    let mut fallback: Option<(usize, u32)> = None;
    for i in (0..stack.len()).rev() {
        let state = stack[i].0;
        for nt in 0..plan.num_nonterminals {
            if let Some(gs) = plan.goto_at(state, nt) {
                match plan.action_at(gs, col) {
                    LrAction::Shift(_) | LrAction::Accept => return Some((i, gs)),
                    LrAction::Reduce(_) => {
                        if fallback.is_none() {
                            fallback = Some((i, gs));
                        }
                    }
                    LrAction::Error => {}
                }
            }
        }
    }
    fallback
}

fn find_recovery_shift(plan: &LrPlan, state: u32, col: u16, eof_col: u16) -> Option<u32> {
    let mut fallback: Option<u32> = None;
    for term_col in 0..eof_col {
        if let LrAction::Shift(next_state) = plan.action_at(state, term_col) {
            match plan.action_at(next_state, col) {
                LrAction::Shift(_) | LrAction::Accept => return Some(next_state),
                LrAction::Reduce(_) => {
                    if fallback.is_none() {
                        fallback = Some(next_state);
                    }
                }
                LrAction::Error => {}
            }
        }
    }
    fallback
}

#[allow(clippy::too_many_arguments)]
fn make_lr_error(
    compiled: &CompiledGrammar,
    plan: &LrPlan,
    source: &str,
    tokens: &[Token],
    non_trivia: &[u32],
    pos: usize,
    state: u32,
    eof_col: u16,
) -> ParseError {
    let (start, end, found) = current_error_location(source, tokens, non_trivia, pos);
    let message = match &found {
        Some(text) => format!("unexpected token `{text}`"),
        None => "unexpected end of input".to_string(),
    };
    let expected = plan
        .expected_terminals(state)
        .into_iter()
        .map(|col| {
            if col == eof_col {
                "EOF".to_string()
            } else {
                format_term_kind(compiled, col)
            }
        })
        .collect();
    let rules = plan
        .state_contexts
        .get(state as usize)
        .map(|ctx| rule_names_from_ids(compiled, ctx))
        .unwrap_or_default();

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
