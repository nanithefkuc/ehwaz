use crate::cst::Token;
use crate::hir::TokenChannel;
use crate::plan::CompiledGrammar;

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
    scan(compiled, source, false, 1, &mut out)?;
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
    let _ = scan(compiled, source, true, max_errors.max(1), &mut out);
    out
}

fn scan(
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

        match info.channel {
            TokenChannel::Skip => {}
            TokenChannel::Trivia => {
                out.tokens
                    .push(Token::new(term_idx, pos as u32, end as u32));
                out.trivia_mask.push(true);
            }
            TokenChannel::Normal => {
                out.non_trivia.push(out.tokens.len() as u32);
                out.tokens
                    .push(Token::new(term_idx, pos as u32, end as u32));
                out.trivia_mask.push(false);
            }
        }
        pos = end;
    }

    Ok(())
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
