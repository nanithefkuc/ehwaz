use crate::cst::Token;
use crate::hir::TokenChannel;
use crate::plan::{CompiledGrammar, LexCountExpr, LexTransition, LexTrim};

use super::types::ParseError;

#[derive(Debug)]
pub(crate) struct LexOutput {
    pub tokens: Vec<Token>,
    pub trivia_mask: Vec<bool>,
    pub non_trivia: Vec<u32>,
    pub errors: Vec<ParseError>,
}

pub(crate) fn lex_strict(
    compiled: &CompiledGrammar,
    source: &str,
) -> Result<LexOutput, ParseError> {
    let mut out = LexOutput {
        tokens: Vec::new(),
        trivia_mask: Vec::new(),
        non_trivia: Vec::new(),
        errors: Vec::new(),
    };
    if compiled.lex.is_simple() {
        scan_simple(compiled, source, false, 1, &mut out)?;
    } else {
        scan_modal(compiled, source, false, 1, &mut out)?;
    }
    Ok(out)
}

pub(crate) fn lex_recovering(
    compiled: &CompiledGrammar,
    source: &str,
    max_errors: usize,
) -> LexOutput {
    let mut out = LexOutput {
        tokens: Vec::new(),
        trivia_mask: Vec::new(),
        non_trivia: Vec::new(),
        errors: Vec::new(),
    };
    if compiled.lex.is_simple() {
        let _ = scan_simple(compiled, source, true, max_errors, &mut out);
    } else {
        let _ = scan_modal(compiled, source, true, max_errors, &mut out);
    }
    out
}

fn scan_simple(
    compiled: &CompiledGrammar,
    source: &str,
    recovering: bool,
    max_errors: usize,
    out: &mut LexOutput,
) -> Result<(), ParseError> {
    let dfa = compiled.lex.default_mode();
    let bytes = source.as_bytes();
    let class_count = dfa.class_count as usize;
    let mut pos = 0usize;

    while pos < bytes.len() {
        let mut state = dfa.start;
        let mut idx = pos;
        let mut best: Option<(u16, usize)> = None;

        while idx < bytes.len() && state != dfa.dead {
            let cls = dfa.classes[bytes[idx] as usize] as usize;
            state = dfa
                .transitions
                .get(state as usize * class_count + cls)
                .copied()
                .unwrap_or(dfa.dead);
            idx += 1;
            if state == dfa.dead {
                break;
            }
            let acc = dfa.accept.get(state as usize).copied().unwrap_or(0);
            if acc != 0 {
                best = Some((acc - 1, idx));
            }
        }

        let Some((term_idx, end)) = best else {
            let (end, found_text) = unexpected_char_span(source, bytes, pos);
            let err = ParseError {
                code: "E_LEX_UNEXPECTED",
                message: format!("unexpected character `{found_text}`"),
                start: pos as u32,
                end: end as u32,
                found: Some(found_text),
                expected: Vec::new(),
                rules: Vec::new(),
            };
            if !recovering {
                return Err(err);
            }
            if out.errors.len() >= max_errors {
                break;
            }
            out.errors.push(err);
            pos = end;
            continue;
        };

        let Some(info) = compiled.lex.terminals.get(term_idx as usize) else {
            let (end, found_text) = unexpected_char_span(source, bytes, pos);
            let err = ParseError {
                code: "E_LEX_UNEXPECTED",
                message: format!("unexpected terminal index {term_idx}"),
                start: pos as u32,
                end: end as u32,
                found: Some(found_text),
                expected: Vec::new(),
                rules: Vec::new(),
            };
            if !recovering {
                return Err(err);
            }
            if out.errors.len() >= max_errors {
                break;
            }
            out.errors.push(err);
            pos = end;
            continue;
        };

        emit_token(out, Some(term_idx), info.channel, pos, end);
        pos = end;
    }

    Ok(())
}

fn scan_modal(
    compiled: &CompiledGrammar,
    source: &str,
    recovering: bool,
    max_errors: usize,
    out: &mut LexOutput,
) -> Result<(), ParseError> {
    let bytes = source.as_bytes();
    let mut pos = 0usize;
    let mut cur_mode = 0usize;
    let mut frame_count = 0u32;
    let mut stack: Vec<(u16, u32)> = Vec::new();
    let mut zero_advance_steps = 0u32;

    while pos < bytes.len() {
        let dfa = &compiled.lex.modes[cur_mode];
        let class_count = dfa.class_count as usize;
        let mut state = if pos == 0 { dfa.start_bof } else { dfa.start };
        let mut idx = pos;
        let mut best: Option<(u16, usize)> = None;

        while idx < bytes.len() && state != dfa.dead {
            let cls = dfa.classes[bytes[idx] as usize] as usize;
            state = dfa
                .transitions
                .get(state as usize * class_count + cls)
                .copied()
                .unwrap_or(dfa.dead);
            idx += 1;
            if state == dfa.dead {
                break;
            }
            let acc = dfa.accept.get(state as usize).copied().unwrap_or(0);
            if acc != 0 {
                best = Some((acc - 1, idx));
            }
        }

        let Some((outcome_idx, end)) = best else {
            let (end, found_text) = unexpected_char_span(source, bytes, pos);
            let err = ParseError {
                code: "E_LEX_UNEXPECTED",
                message: format!("unexpected character `{found_text}`"),
                start: pos as u32,
                end: end as u32,
                found: Some(found_text),
                expected: Vec::new(),
                rules: Vec::new(),
            };
            if !recovering {
                return Err(err);
            }
            if out.errors.len() >= max_errors {
                break;
            }
            out.errors.push(err);
            pos = end;
            zero_advance_steps = 0;
            continue;
        };

        let outcome = dfa.outcomes[outcome_idx as usize];

        if let Some(guard) = outcome.count_guard {
            if guard.split_excess {
                let mut m = 0u32;
                while (pos + m as usize) < end && bytes[pos + m as usize] == guard.byte {
                    m += 1;
                }
                if m != frame_count {
                    let mut fb_end = if m < frame_count {
                        pos + m as usize
                    } else {
                        pos + (m - frame_count) as usize
                    };
                    if fb_end <= pos {
                        fb_end = unexpected_char_span(source, bytes, pos).0;
                    }
                    emit_token(
                        out,
                        guard.fallback_term,
                        guard.fallback_channel,
                        pos,
                        fb_end,
                    );
                    pos = fb_end;
                    zero_advance_steps = 0;
                    continue;
                }
            } else {
                let mut m = 0u32;
                for &b in &bytes[pos..end] {
                    if b == guard.byte {
                        m += 1;
                    }
                }
                if m != frame_count {
                    emit_token(out, guard.fallback_term, guard.fallback_channel, pos, end);
                    pos = end;
                    zero_advance_steps = 0;
                    continue;
                }
            }
        }

        let mut tok_end = match outcome.trim {
            LexTrim::None => end,
            LexTrim::Keep(n) => (pos + n as usize).min(end),
            LexTrim::KeepCount => (pos + frame_count as usize).min(end),
            LexTrim::Drop(n) => end.saturating_sub(n as usize).max(pos),
        };
        if tok_end <= pos {
            zero_advance_steps += 1;
            if outcome.transition == LexTransition::None || zero_advance_steps > 16 {
                tok_end = unexpected_char_span(source, bytes, pos).0;
                zero_advance_steps = 0;
            }
        } else {
            zero_advance_steps = 0;
        }

        match outcome.transition {
            LexTransition::None => {}
            LexTransition::Push { mode, count } => {
                let next_count = eval_count_expr(count, bytes, pos, tok_end);
                stack.push((cur_mode as u16, frame_count));
                cur_mode = mode as usize;
                frame_count = next_count;
            }
            LexTransition::Goto { mode, count } => {
                cur_mode = mode as usize;
                if let Some(c) = count {
                    frame_count = eval_count_expr(c, bytes, pos, tok_end);
                }
            }
            LexTransition::Pop => {
                if let Some((pm, pc)) = stack.pop() {
                    cur_mode = pm as usize;
                    frame_count = pc;
                } else {
                    cur_mode = 0;
                    frame_count = 0;
                }
            }
        }

        emit_token(out, outcome.term, outcome.channel, pos, tok_end);
        pos = tok_end;
    }

    if compiled.lex.modes[cur_mode].eof_error {
        let eof = bytes.len() as u32;
        let err = ParseError {
            code: "E_LEX_UNEXPECTED",
            message: format!(
                "unexpected end of input in lexer mode `{}`",
                compiled.lex.modes[cur_mode].name
            ),
            start: eof,
            end: eof,
            found: None,
            expected: Vec::new(),
            rules: Vec::new(),
        };
        if !recovering {
            return Err(err);
        }
        if out.errors.len() < max_errors {
            out.errors.push(err);
        }
    }

    Ok(())
}

fn eval_count_expr(expr: LexCountExpr, bytes: &[u8], start: usize, end: usize) -> u32 {
    match expr {
        LexCountExpr::Zero => 0,
        LexCountExpr::Const(n) => n,
        LexCountExpr::LeadingByte { byte, min } => {
            let mut m = 0u32;
            while (start + m as usize) < end && bytes[start + m as usize] == byte {
                m += 1;
            }
            m.max(min)
        }
        LexCountExpr::LenSub(sub) => {
            (end.saturating_sub(start)).saturating_sub(sub as usize) as u32
        }
    }
}

fn emit_token(
    out: &mut LexOutput,
    term: Option<u16>,
    channel: TokenChannel,
    start: usize,
    end: usize,
) {
    match channel {
        TokenChannel::Skip => {}
        TokenChannel::Trivia => {
            if let Some(term_idx) = term {
                out.tokens
                    .push(Token::new(term_idx, start as u32, end as u32));
                out.trivia_mask.push(true);
            }
        }
        TokenChannel::Normal => {
            if let Some(term_idx) = term {
                out.non_trivia.push(out.tokens.len() as u32);
                out.tokens
                    .push(Token::new(term_idx, start as u32, end as u32));
                out.trivia_mask.push(false);
            }
        }
    }
}

fn unexpected_char_span(source: &str, bytes: &[u8], pos: usize) -> (usize, String) {
    if source.is_char_boundary(pos) {
        let ch_len = source[pos..].chars().next().map_or(1, char::len_utf8);
        let end = (pos + ch_len).min(bytes.len());
        let found = source.get(pos..end).unwrap_or("").to_string();
        (end, found)
    } else {
        let mut end = pos + 1;
        while end < bytes.len() && !source.is_char_boundary(end) {
            end += 1;
        }
        (end, format!("\\x{:02x}", bytes[pos]))
    }
}
