use std::fmt::Write;

use crate::hir::TokenChannel;
use crate::plan::CompiledGrammar;

use super::names::RustNames;

const ACT_DEAD: u16 = 0xFFFF;
const ACT_PURE_SKIP: u16 = 0xFFFE;
const ACT_SINGLE_BASE: u16 = 0x8000;

pub(super) fn emit_lexer(out: &mut String, compiled: &CompiledGrammar, names: &RustNames) {
    let dfa = compiled.lex.default_mode();
    let eof_var = &names.eof_variant;
    let num_states = dfa.accept.len();
    let class_count = dfa.class_count as usize;
    let num_terms = compiled.lex.terminals.len();
    let has_trivia = !compiled.hir.trivia_terms.is_empty();

    let use_2d_u8 = num_states <= 256 && class_count.next_power_of_two() <= 128;
    let use_u16_states = !use_2d_u8 && num_states <= u16::MAX as usize;
    let use_u8_accept = num_terms < u8::MAX as usize;

    let use_start_action = num_states > 0
        && num_states < ACT_SINGLE_BASE as usize
        && num_terms < (ACT_PURE_SKIP - ACT_SINGLE_BASE) as usize
        && dfa.accept[dfa.start as usize] == 0;

    write!(
        out,
        "#[allow(dead_code)]\npub const LEX_CLASSES: [u8; 256] = ["
    )
    .ok();
    for (i, &cls) in dfa.classes.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        write!(out, "{cls}").ok();
    }
    writeln!(out, "];").ok();

    writeln!(
        out,
        "#[allow(dead_code)]
pub const LEX_CLASS_COUNT: usize = {};
#[allow(dead_code)]
pub const LEX_START: u32 = {};
#[allow(dead_code)]
pub const LEX_DEAD: u32 = {};
#[allow(dead_code)]
pub const LEX_HAS_TRIVIA: bool = {};",
        dfa.class_count, dfa.start, dfa.dead, has_trivia
    )
    .ok();

    let dead_u8 = dfa.dead as u8;
    if use_2d_u8 {
        let stride = class_count.next_power_of_two().max(1);
        let stride_mask = stride - 1;
        write!(out, "#[allow(dead_code)]\nconst LEX_TRANS_RAW: &[u8] = &[").ok();
        for (i, &next) in dfa.transitions.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            write!(out, "{}", next as u8).ok();
        }
        writeln!(out, "];").ok();

        writeln!(
            out,
            "#[allow(dead_code)]
const LEX_NUM_STATES: usize = {num_states};
#[allow(dead_code)]
const LEX_STRIDE_MASK: usize = {stride_mask};
#[allow(dead_code)]
const LEX_TRANSITIONS: [[u8; {stride}]; 256] = {{
    let mut table = [[{dead_u8}u8; {stride}]; 256];
    let mut s = 0usize;
    while s < LEX_NUM_STATES {{
        let mut c = 0usize;
        while c < LEX_CLASS_COUNT {{
            table[s][c] = LEX_TRANS_RAW[s * LEX_CLASS_COUNT + c];
            c += 1;
        }}
        s += 1;
    }}
    table
}};"
        )
        .ok();
    } else if use_u16_states {
        write!(
            out,
            "#[allow(dead_code)]\npub const LEX_TRANSITIONS: &[u16] = &["
        )
        .ok();
        for (i, &next) in dfa.transitions.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            write!(out, "{}", next as u16).ok();
        }
        writeln!(out, "];").ok();
    } else {
        write!(
            out,
            "#[allow(dead_code)]\npub const LEX_TRANSITIONS: &[u32] = &["
        )
        .ok();
        for (i, &next) in dfa.transitions.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            write!(out, "{next}").ok();
        }
        writeln!(out, "];").ok();
    }

    if use_2d_u8 && use_u8_accept {
        write!(out, "#[allow(dead_code)]\nconst LEX_ACCEPT_RAW: &[u8] = &[").ok();
        for (i, &acc) in dfa.accept.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            write!(out, "{}", acc as u8).ok();
        }
        writeln!(out, "];").ok();

        writeln!(
            out,
            "#[allow(dead_code)]
const LEX_ACCEPT: [u8; 256] = {{
    let mut arr = [0u8; 256];
    let mut s = 0usize;
    while s < LEX_NUM_STATES {{
        arr[s] = LEX_ACCEPT_RAW[s];
        s += 1;
    }}
    arr
}};"
        )
        .ok();
    } else if use_2d_u8 {
        write!(
            out,
            "#[allow(dead_code)]\nconst LEX_ACCEPT_RAW: &[u16] = &["
        )
        .ok();
        for (i, &acc) in dfa.accept.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            write!(out, "{acc}").ok();
        }
        writeln!(out, "];").ok();

        writeln!(
            out,
            "#[allow(dead_code)]
const LEX_ACCEPT: [u16; 256] = {{
    let mut arr = [0u16; 256];
    let mut s = 0usize;
    while s < LEX_NUM_STATES {{
        arr[s] = LEX_ACCEPT_RAW[s];
        s += 1;
    }}
    arr
}};"
        )
        .ok();
    } else {
        write!(
            out,
            "#[allow(dead_code)]\npub const LEX_ACCEPT: &[u16] = &["
        )
        .ok();
        for (i, &acc) in dfa.accept.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            write!(out, "{acc}").ok();
        }
        writeln!(out, "];").ok();
    }

    write!(
        out,
        "#[allow(dead_code)]\npub const TERM_CHANNEL: &[u8] = &["
    )
    .ok();
    for (i, info) in compiled.lex.terminals.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        let ch: u8 = match info.channel {
            TokenChannel::Normal => 0,
            TokenChannel::Skip => 1,
            TokenChannel::Trivia => 2,
        };
        write!(out, "{ch}").ok();
    }
    writeln!(out, "];").ok();

    writeln!(
        out,
        "#[allow(dead_code)]
pub const EOF_KIND: u16 = {};",
        compiled.lex.eof_kind
    )
    .ok();

    if use_start_action {
        let start = dfa.start as usize;
        let dead = dfa.dead;
        write!(
            out,
            "#[allow(dead_code)]
const LEX_ACT_DEAD: u16 = {ACT_DEAD};
#[allow(dead_code)]
const LEX_ACT_PURE_SKIP: u16 = {ACT_PURE_SKIP};
#[allow(dead_code)]
const LEX_ACT_SINGLE_BASE: u16 = {ACT_SINGLE_BASE};
#[allow(dead_code)]
const LEX_START_ACTION: [u16; 256] = ["
        )
        .ok();

        for b in 0..256usize {
            if b > 0 {
                out.push(',');
            }
            let c = dfa.classes[b] as usize;
            let s1 = dfa.transitions[start * class_count + c];
            let entry = if s1 == dead {
                ACT_DEAD
            } else {
                let s1_u = s1 as usize;
                let acc = dfa.accept[s1_u];
                if acc != 0 {
                    let tid = (acc - 1) as usize;
                    let chan = compiled.lex.terminals[tid].channel;
                    let is_pure_skip = chan == TokenChannel::Skip
                        && (0..class_count).all(|k| {
                            let ns = dfa.transitions[s1_u * class_count + k];
                            ns == dead
                                || (ns == s1 && dfa.transitions[start * class_count + k] == s1)
                        });
                    if is_pure_skip {
                        ACT_PURE_SKIP
                    } else if chan == TokenChannel::Normal
                        && (0..class_count).all(|k| dfa.transitions[s1_u * class_count + k] == dead)
                    {
                        ACT_SINGLE_BASE + (tid as u16)
                    } else {
                        s1 as u16
                    }
                } else {
                    s1 as u16
                }
            };
            write!(out, "{entry}").ok();
        }
        writeln!(out, "];").ok();
    }

    let step_state_transition = if use_2d_u8 {
        "state = LEX_TRANSITIONS[state][cls & LEX_STRIDE_MASK] as usize;"
    } else {
        "state = LEX_TRANSITIONS[state * LEX_CLASS_COUNT + cls] as usize;"
    };

    let build_step_body = if use_start_action {
        format!(
            "        let bytes = source.as_bytes();
        let len = bytes.len();
        let mut p = *pos;
        while p < len {{
            let act = LEX_START_ACTION[bytes[p] as usize];
            if act == LEX_ACT_DEAD {{
                return ScanStep::Error(p);
            }}
            if act == LEX_ACT_PURE_SKIP {{
                p += 1;
                while p < len && LEX_START_ACTION[bytes[p] as usize] == LEX_ACT_PURE_SKIP {{
                    p += 1;
                }}
                continue;
            }}
            if act >= LEX_ACT_SINGLE_BASE {{
                let tid = act - LEX_ACT_SINGLE_BASE;
                *pos = p + 1;
                return ScanStep::Token(
                    Token::new(TokenKind::from_u16_lossy(tid), p as u32, (p + 1) as u32),
                    false,
                );
            }}

            let mut state = act as usize;
            let mut idx = p + 1;
            let mut best_end = idx;
            let mut best_acc = LEX_ACCEPT[state] as u16;

            while idx < len {{
                let cls = LEX_CLASSES[bytes[idx] as usize] as usize;
                {step_state_transition}
                if state == LEX_DEAD as usize {{
                    break;
                }}
                idx += 1;
                let acc = LEX_ACCEPT[state] as u16;
                if acc != 0 {{
                    best_acc = acc;
                    best_end = idx;
                }}
            }}

            if best_acc == 0 {{
                return ScanStep::Error(p);
            }}
            let term_idx = best_acc - 1;
            let channel = TERM_CHANNEL[term_idx as usize];
            if channel == 1 {{
                p = best_end;
                continue;
            }}
            *pos = best_end;
            let is_trivia = channel == 2;
            return ScanStep::Token(
                Token::new(
                    TokenKind::from_u16_lossy(term_idx),
                    p as u32,
                    best_end as u32,
                ),
                is_trivia,
            );
        }}
        *pos = p;
        ScanStep::Eof"
        )
    } else {
        format!(
            "        let bytes = source.as_bytes();
        let len = bytes.len();
        let mut p = *pos;
        while p < len {{
            let mut state = LEX_START as usize;
            let mut idx = p;
            let mut best_end = p;
            let mut best_acc = 0u16;

            while idx < len && state != LEX_DEAD as usize {{
                let cls = LEX_CLASSES[bytes[idx] as usize] as usize;
                {step_state_transition}
                if state == LEX_DEAD as usize {{
                    break;
                }}
                idx += 1;
                let acc = LEX_ACCEPT[state] as u16;
                if acc != 0 {{
                    best_acc = acc;
                    best_end = idx;
                }}
            }}

            if best_acc == 0 {{
                return ScanStep::Error(p);
            }}
            let term_idx = best_acc - 1;
            let channel = TERM_CHANNEL.get(term_idx as usize).copied().unwrap_or(0);
            if channel == 1 {{
                p = best_end;
                continue;
            }}
            *pos = best_end;
            let is_trivia = channel == 2;
            return ScanStep::Token(
                Token::new(
                    TokenKind::from_u16_lossy(term_idx),
                    p as u32,
                    best_end as u32,
                ),
                is_trivia,
            );
        }}
        *pos = p;
        ScanStep::Eof"
        )
    };

    let tokenize_body = if has_trivia {
        "        let cap = (source.len() / 5).clamp(16, 1 << 23);
        let mut tokens = Vec::with_capacity(cap);
        let mut trivia_mask = Vec::with_capacity(cap);
        let mut pos = 0usize;
        loop {
            match Self::scan_step(source, &mut pos) {
                ScanStep::Token(tok, is_trivia) => {
                    tokens.push(tok);
                    trivia_mask.push(is_trivia);
                }
                ScanStep::Eof => break,
                ScanStep::Error(bad_pos) => return Err(Self::build_lex_error(source, bad_pos)),
            }
        }
        Ok((tokens, trivia_mask))"
    } else {
        "        let cap = (source.len() / 5).clamp(16, 1 << 23);
        let mut tokens = Vec::with_capacity(cap);
        let mut pos = 0usize;
        loop {
            match Self::scan_step(source, &mut pos) {
                ScanStep::Token(tok, _) => {
                    tokens.push(tok);
                }
                ScanStep::Eof => break,
                ScanStep::Error(bad_pos) => return Err(Self::build_lex_error(source, bad_pos)),
            }
        }
        Ok((tokens, Vec::new()))"
    };

    let recover_body = if has_trivia {
        "        let cap = (source.len() / 5).clamp(16, 1 << 23);
        let mut tokens = Vec::with_capacity(cap);
        let mut trivia_mask = Vec::with_capacity(cap);
        let mut errors = Vec::new();
        let mut pos = 0usize;
        loop {
            match Self::scan_step(source, &mut pos) {
                ScanStep::Token(tok, is_trivia) => {
                    tokens.push(tok);
                    trivia_mask.push(is_trivia);
                }
                ScanStep::Eof => break,
                ScanStep::Error(bad_pos) => {
                    let err = Self::build_lex_error(source, bad_pos);
                    pos = err.end as usize;
                    if errors.len() < max_errors {
                        errors.push(err);
                    } else {
                        break;
                    }
                }
            }
        }
        (tokens, trivia_mask, errors)"
    } else {
        "        let cap = (source.len() / 5).clamp(16, 1 << 23);
        let mut tokens = Vec::with_capacity(cap);
        let mut errors = Vec::new();
        let mut pos = 0usize;
        loop {
            match Self::scan_step(source, &mut pos) {
                ScanStep::Token(tok, _) => {
                    tokens.push(tok);
                }
                ScanStep::Eof => break,
                ScanStep::Error(bad_pos) => {
                    let err = Self::build_lex_error(source, bad_pos);
                    pos = err.end as usize;
                    if errors.len() < max_errors {
                        errors.push(err);
                    } else {
                        break;
                    }
                }
            }
        }
        (tokens, Vec::new(), errors)"
    };

    let _ = eof_var;

    writeln!(
        out,
        "#[derive(Debug, Clone, Copy)]
enum ScanStep {{
    Token(Token, bool),
    Eof,
    Error(usize),
}}

#[allow(dead_code)]
#[derive(Debug, Clone)]
pub struct Lexer<'src> {{
    source: &'src str,
    pos: usize,
}}

#[allow(dead_code)]
impl<'src> Lexer<'src> {{
    #[inline]
    pub fn new(source: &'src str) -> Self {{
        Self {{ source, pos: 0 }}
    }}

    #[inline(always)]
    fn scan_step(source: &str, pos: &mut usize) -> ScanStep {{
{build_step_body}
    }}

    #[cold]
    #[inline(never)]
    fn build_lex_error(source: &str, start_pos: usize) -> ParseError {{
        let ch_len = source[start_pos..]
            .chars()
            .next()
            .map_or(1, char::len_utf8);
        let end_pos = (start_pos + ch_len).min(source.len());
        let bad = &source[start_pos..end_pos];
        ParseError {{
            code: \"E_LEX_UNEXPECTED\",
            message: format!(\"unexpected input {{bad:?}}\"),
            start: start_pos as u32,
            end: end_pos as u32,
            found: Some(bad.to_string()),
            expected: Vec::new(),
            rules: Vec::new(),
        }}
    }}

    #[inline]
    pub fn next_token(&mut self) -> Option<Result<(Token, bool), ParseError>> {{
        match Self::scan_step(self.source, &mut self.pos) {{
            ScanStep::Token(tok, is_trivia) => Some(Ok((tok, is_trivia))),
            ScanStep::Eof => None,
            ScanStep::Error(bad_pos) => {{
                let err = Self::build_lex_error(self.source, bad_pos);
                self.pos = err.end as usize;
                Some(Err(err))
            }}
        }}
    }}

    pub fn tokenize(source: &'src str) -> Result<(Vec<Token>, Vec<bool>), ParseError> {{
{tokenize_body}
    }}

    pub fn tokenize_recovering(
        source: &'src str,
        max_errors: usize,
    ) -> (Vec<Token>, Vec<bool>, Vec<ParseError>) {{
{recover_body}
    }}
}}"
    )
    .ok();
}
