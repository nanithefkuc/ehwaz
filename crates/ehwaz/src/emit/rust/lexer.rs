use std::fmt::Write;

use crate::hir::TokenChannel;
use crate::plan::{CompiledGrammar, LexCountExpr, LexEofAction, LexTransition, LexTrim, ModeDfa};

use super::names::RustNames;

const ACT_DEAD: u16 = 0xFFFF;
const ACT_PURE_SKIP: u16 = 0xFFFE;
const ACT_SINGLE_BASE: u16 = 0x8000;
const ACT_RUN_BASE: u16 = 0x4000;

struct DelimSpec {
    orig_state: usize,
    is_accepting: bool,
    predicate: String,
}

fn check_utf8_seq(dfa: &ModeDfa, start_s: usize, ranges: &[(u8, u8)]) -> bool {
    let cc = dfa.class_count as usize;
    let mut current_states = vec![start_s];
    for (step_idx, &(lo, hi)) in ranges.iter().enumerate() {
        let mut step_classes = Vec::new();
        for b in lo..=hi {
            let c = dfa.classes[b as usize] as usize;
            if !step_classes.contains(&c) {
                step_classes.push(c);
            }
        }
        let is_last = step_idx + 1 == ranges.len();
        let mut next_states = Vec::new();
        for &s in &current_states {
            for &c in &step_classes {
                let ns = dfa.transitions[s * cc + c] as usize;
                if is_last {
                    if ns != start_s {
                        return false;
                    }
                } else {
                    if ns == 0 || dfa.accept[ns] != 0 {
                        return false;
                    }
                    if !next_states.contains(&ns) {
                        next_states.push(ns);
                    }
                }
            }
        }
        current_states = next_states;
    }
    true
}

fn utf8_self_loops(dfa: &ModeDfa, s: usize) -> bool {
    const UTF8_PATHS: &[&[(u8, u8)]] = &[
        &[(0xC2, 0xDF), (0x80, 0xBF)],
        &[(0xE0, 0xE0), (0xA0, 0xBF), (0x80, 0xBF)],
        &[(0xE1, 0xEC), (0x80, 0xBF), (0x80, 0xBF)],
        &[(0xED, 0xED), (0x80, 0x9F), (0x80, 0xBF)],
        &[(0xEE, 0xEF), (0x80, 0xBF), (0x80, 0xBF)],
        &[(0xF0, 0xF0), (0x90, 0xBF), (0x80, 0xBF), (0x80, 0xBF)],
        &[(0xF1, 0xF3), (0x80, 0xBF), (0x80, 0xBF), (0x80, 0xBF)],
        &[(0xF4, 0xF4), (0x80, 0x8F), (0x80, 0xBF), (0x80, 0xBF)],
    ];
    UTF8_PATHS.iter().all(|path| check_utf8_seq(dfa, s, path))
}

fn detect_delim_predicate(dfa: &ModeDfa, s: usize) -> Option<String> {
    let cc = dfa.class_count as usize;
    let mut exits = Vec::new();
    for b in 0u8..128 {
        let c = dfa.classes[b as usize] as usize;
        if dfa.transitions[s * cc + c] as usize != s {
            exits.push(b);
        }
    }
    if exits.is_empty() || exits.len() >= 96 {
        return None;
    }
    if !utf8_self_loops(dfa, s) {
        return None;
    }

    // Quoted strings commonly stop on a quote, an escape, CR or LF.
    if exits.len() <= 4 {
        let mut pred = String::new();
        for (i, &b) in exits.iter().enumerate() {
            if i > 0 {
                pred.push_str(" || ");
            }
            write!(pred, "b == {b}").ok();
        }
        return Some(pred);
    }

    // Check contiguous control prefix `0..lo` (`1 <= lo <= 0x20`) + up to 2 extra bytes.
    let mut lo = 0usize;
    while lo < exits.len() && exits[lo] as usize == lo {
        lo += 1;
    }
    if (1..=0x20).contains(&lo) && exits.len() - lo <= 2 {
        let mut pred = format!("b < {lo}");
        for &b in &exits[lo..] {
            write!(pred, " || b == {b}").ok();
        }
        return Some(pred);
    }

    None
}

fn is_pure_self_loop(dfa: &ModeDfa, s: usize) -> bool {
    let cc = dfa.class_count as usize;
    let mut has_self = false;
    for c in 0..cc {
        let ns = dfa.transitions[s * cc + c] as usize;
        if ns == s {
            has_self = true;
        } else if ns != 0 {
            return false;
        }
    }
    has_self
}

pub(super) fn emit_lexer(out: &mut String, compiled: &CompiledGrammar, names: &RustNames) {
    if !compiled.lex.is_simple() {
        emit_modal_lexer(out, compiled, names);
        return;
    }
    let dfa = compiled.lex.default_mode();
    let eof_var = &names.eof_variant;
    let num_states = dfa.accept.len();
    let class_count = dfa.class_count as usize;
    let num_terms = compiled.lex.terminals.len();
    let has_trivia = !compiled.hir.trivia_terms.is_empty();

    let use_2d_u8 = num_states <= 256 && class_count.next_power_of_two() <= 128;
    let use_u16_states = !use_2d_u8 && num_states <= u16::MAX as usize;
    let use_start_action = num_states > 0
        && dfa.dead == 0
        && dfa.start != 0
        && num_states < ACT_RUN_BASE as usize
        && num_terms < (ACT_PURE_SKIP - ACT_SINGLE_BASE) as usize
        && dfa.accept[dfa.start as usize] == 0;

    let use_fast_u8 = use_2d_u8 && use_start_action;

    writeln!(
        out,
        "#[allow(dead_code)]\npub const LEX_CLASSES: [u8; 256] = ["
    )
    .ok();
    for (i, &cls) in dfa.classes.iter().enumerate() {
        if i % 16 == 0 {
            out.push_str("    ");
        }
        write!(out, "{cls},").ok();
        if i % 16 == 15 || i + 1 == dfa.classes.len() {
            out.push('\n');
        } else {
            out.push(' ');
        }
    }
    writeln!(out, "];").ok();

    if use_fast_u8 {
        emit_fast_u8_lexer(out, compiled, dfa, names, eof_var, has_trivia);
    } else {
        emit_fallback_lexer(
            out,
            compiled,
            dfa,
            names,
            eof_var,
            has_trivia,
            use_u16_states,
            use_start_action,
        );
    }
}

fn emit_fast_u8_lexer(
    out: &mut String,
    compiled: &CompiledGrammar,
    dfa: &ModeDfa,
    names: &RustNames,
    eof_var: &str,
    has_trivia: bool,
) {
    let num_states = dfa.accept.len();
    let class_count = dfa.class_count as usize;
    let stride = class_count.next_power_of_two().max(1);
    let stride_mask = stride - 1;
    let orig_start = dfa.start as usize;

    // Detect delimiter-scan interior/accepting self-loop states (excluding dead, start,
    // and pure single-class skip/sink states that are handled even faster directly).
    let mut delim_non_acc: Vec<DelimSpec> = Vec::new();
    let mut delim_acc: Vec<DelimSpec> = Vec::new();
    for s in 1..num_states {
        if s == orig_start {
            continue;
        }
        let acc = dfa.accept[s];
        if acc != 0 && is_pure_self_loop(dfa, s) {
            continue;
        }
        if let Some(predicate) = detect_delim_predicate(dfa, s) {
            let spec = DelimSpec {
                orig_state: s,
                is_accepting: acc != 0,
                predicate,
            };
            if acc == 0 {
                if delim_non_acc.len() < 6 {
                    delim_non_acc.push(spec);
                }
            } else if delim_acc.len() < 4 {
                delim_acc.push(spec);
            }
        }
    }

    // Reorder states in the emitted u8 table:
    //   0                         = DEAD
    //   1 .. delim_lo             = regular non-accepting (with start = 1)
    //   delim_lo ..= max_non_acc  = non-accepting delim-scan states
    //   max_non_acc+1 ..= delim_hi = accepting delim-scan states
    //   delim_hi+1 .. num_states  = regular accepting states
    let mut is_delim_orig = vec![false; num_states];
    for d in delim_non_acc.iter().chain(delim_acc.iter()) {
        is_delim_orig[d.orig_state] = true;
    }

    let mut new_to_orig: Vec<usize> = Vec::with_capacity(num_states);
    new_to_orig.push(0); // dead
    new_to_orig.push(orig_start);
    for (s, &is_delim) in is_delim_orig.iter().enumerate().take(num_states).skip(1) {
        if s != orig_start && dfa.accept[s] == 0 && !is_delim {
            new_to_orig.push(s);
        }
    }
    let delim_lo = new_to_orig.len();
    for d in &delim_non_acc {
        new_to_orig.push(d.orig_state);
    }
    let max_non_accept = new_to_orig.len() - 1;
    for d in &delim_acc {
        new_to_orig.push(d.orig_state);
    }
    let delim_hi_excl = new_to_orig.len();
    for (s, &is_delim) in is_delim_orig.iter().enumerate().take(num_states).skip(1) {
        if dfa.accept[s] != 0 && !is_delim {
            new_to_orig.push(s);
        }
    }
    debug_assert_eq!(new_to_orig.len(), num_states);

    let mut orig_to_new = vec![0usize; num_states];
    for (new_s, &orig_s) in new_to_orig.iter().enumerate() {
        orig_to_new[orig_s] = new_s;
    }

    let new_start = orig_to_new[orig_start];
    debug_assert_eq!(new_start, 1);

    // Build remapped transitions and accept arrays.
    let mut remapped_trans = vec![0u8; num_states * class_count];
    let mut remapped_accept = vec![0u16; num_states];
    for new_s in 1..num_states {
        let orig_s = new_to_orig[new_s];
        remapped_accept[new_s] = dfa.accept[orig_s];
        for c in 0..class_count {
            let orig_t = dfa.transitions[orig_s * class_count + c] as usize;
            remapped_trans[new_s * class_count + c] = orig_to_new[orig_t] as u8;
        }
    }

    writeln!(
        out,
        "#[allow(dead_code)]
pub const LEX_CLASS_COUNT: usize = {class_count};
#[allow(dead_code)]
pub const LEX_START: u32 = {new_start};
#[allow(dead_code)]
pub const LEX_DEAD: u32 = 0;
#[allow(dead_code)]
pub const LEX_HAS_TRIVIA: bool = {has_trivia};"
    )
    .ok();

    write_wrapped_array(
        out,
        "#[allow(dead_code)]\nconst LEX_TRANS_RAW: &[u8]",
        &remapped_trans,
        |v| *v,
    );

    writeln!(
        out,
        "#[allow(dead_code)]
const LEX_NUM_STATES: usize = {num_states};
#[allow(dead_code)]
const LEX_MAX_NON_ACCEPT: u8 = {max_non_accept};
#[allow(dead_code)]
const LEX_STRIDE_MASK: usize = {stride_mask};
#[allow(dead_code)]
const LEX_TRANSITIONS: [[u8; {stride}]; 256] = {{
    let mut table = [[0u8; {stride}]; 256];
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

    // Direct (TokenKind, channel) lookup indexed by u8 accepting state (zero bounds checks).
    writeln!(
        out,
        "#[allow(dead_code)]\nconst LEX_OUTCOME: [(TokenKind, u8); 256] = ["
    )
    .ok();
    for s in 0..256usize {
        if s % 4 == 0 {
            out.push_str("    ");
        }
        let (tok_var, ch) = if let Some(&acc) = remapped_accept.get(s)
            && acc != 0
        {
            let tid = (acc - 1) as usize;
            let ch: u8 = match compiled.lex.terminals[tid].channel {
                TokenChannel::Normal => 0,
                TokenChannel::Skip => 1,
                TokenChannel::Trivia => 2,
            };
            (names.token_variants[tid].as_str(), ch)
        } else {
            (eof_var, 0u8)
        };
        write!(out, "(TokenKind::{tok_var}, {ch}),").ok();
        if s % 4 == 3 || s + 1 == 256 {
            out.push('\n');
        } else {
            out.push(' ');
        }
    }
    writeln!(out, "];").ok();

    write_term_channel_and_eof(out, compiled);

    // Identify up to 8 pure self-loop sink-accept Normal states reachable in 1 step from start.
    let mut run_states: Vec<usize> = Vec::new();
    for b in 0..256usize {
        let c = dfa.classes[b] as usize;
        let s1 = remapped_trans[new_start * class_count + c] as usize;
        if s1 <= max_non_accept || run_states.contains(&s1) {
            continue;
        }
        let tid = (remapped_accept[s1] - 1) as usize;
        if compiled.lex.terminals[tid].channel != TokenChannel::Normal {
            continue;
        }
        let mut has_self = false;
        let mut pure = true;
        for k in 0..class_count {
            let ns = remapped_trans[s1 * class_count + k] as usize;
            if ns == s1 {
                has_self = true;
            } else if ns != 0 {
                pure = false;
                break;
            }
        }
        if pure && has_self && run_states.len() < 8 {
            run_states.push(s1);
        }
    }

    let has_runs = !run_states.is_empty();
    if has_runs {
        let mut run_mask = [0u8; 256];
        for (ri, &rs) in run_states.iter().enumerate() {
            let bit = 1u8 << ri;
            for (b, slot) in run_mask.iter_mut().enumerate() {
                let c = dfa.classes[b] as usize;
                if remapped_trans[rs * class_count + c] as usize == rs {
                    *slot |= bit;
                }
            }
        }
        writeln!(
            out,
            "#[allow(dead_code)]\nconst LEX_ACT_RUN_BASE: u16 = {ACT_RUN_BASE};\n#[allow(dead_code)]\nconst LEX_RUN_MASK: [u8; 256] = ["
        )
        .ok();
        for (i, &m) in run_mask.iter().enumerate() {
            if i % 16 == 0 {
                out.push_str("    ");
            }
            write!(out, "{m},").ok();
            if i % 16 == 15 || i + 1 == 256 {
                out.push('\n');
            } else {
                out.push(' ');
            }
        }
        writeln!(out, "];").ok();
    }

    writeln!(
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
        if b % 16 == 0 {
            out.push_str("    ");
        }
        let c = dfa.classes[b] as usize;
        let s1 = remapped_trans[new_start * class_count + c] as usize;
        let entry = if s1 == 0 {
            ACT_DEAD
        } else if s1 > max_non_accept {
            let tid = (remapped_accept[s1] - 1) as usize;
            let chan = compiled.lex.terminals[tid].channel;
            let is_pure_skip = chan == TokenChannel::Skip
                && (0..class_count).all(|k| {
                    let ns = remapped_trans[s1 * class_count + k] as usize;
                    ns == 0
                        || (ns == s1 && remapped_trans[new_start * class_count + k] as usize == s1)
                });
            if is_pure_skip {
                ACT_PURE_SKIP
            } else if chan == TokenChannel::Normal
                && (0..class_count).all(|k| remapped_trans[s1 * class_count + k] == 0)
            {
                ACT_SINGLE_BASE | (s1 as u16)
            } else if let Some(ri) = run_states.iter().position(|&rs| rs == s1) {
                ACT_RUN_BASE | ((ri as u16) << 8) | (s1 as u16)
            } else {
                s1 as u16
            }
        } else {
            s1 as u16
        };
        write!(out, "{entry},").ok();
        if b % 16 == 15 || b + 1 == 256 {
            out.push('\n');
        } else {
            out.push(' ');
        }
    }
    writeln!(out, "];").ok();

    let run_branch = if has_runs {
        "            if act >= LEX_ACT_RUN_BASE {
                let bit = 1u8 << ((act >> 8) & 7);
                let mut idx = p + 1;
                while idx < len && (LEX_RUN_MASK[bytes[idx] as usize] & bit) != 0 {
                    idx += 1;
                }
                let kind = LEX_OUTCOME[(act as u8) as usize].0;
                *pos = idx;
                return ScanStep::Token(Token::new(kind, p as u32, idx as u32), false);
            }\n"
    } else {
        ""
    };

    let has_delims = delim_lo < delim_hi_excl;
    let delim_block = if has_delims {
        let delim_hi = delim_hi_excl - 1;
        let mut arms = String::new();
        for d in delim_non_acc.iter().chain(delim_acc.iter()) {
            let new_s = orig_to_new[d.orig_state];
            if d.is_accepting {
                writeln!(
                    arms,
                    "                        {new_s} => {{
                            if let Some(off) = bytes[idx..].iter().position(|&b| {pred}) {{
                                idx += off;
                                best_state = state;
                                best_end = idx;
                            }} else {{
                                best_state = state;
                                best_end = len;
                                break;
                            }}
                        }}",
                    pred = d.predicate
                )
                .ok();
            } else {
                writeln!(
                    arms,
                    "                        {new_s} => {{
                            if let Some(off) = bytes[idx..].iter().position(|&b| {pred}) {{
                                idx += off;
                            }} else {{
                                break;
                            }}
                        }}",
                    pred = d.predicate
                )
                .ok();
            }
        }
        let delim_cond = if delim_lo == delim_hi {
            format!("state == {delim_lo}")
        } else {
            format!("state >= {delim_lo} && state <= {delim_hi}")
        };
        format!(
            "                if {delim_cond} {{
                    match state {{
{arms}                        _ => {{}}
                    }}
                }}\n"
        )
    } else {
        String::new()
    };

    let build_step_body = format!(
        "        let bytes = source.as_bytes();
        let len = bytes.len();
        let mut p = *pos;
        while p < len {{
            let act = LEX_START_ACTION[bytes[p] as usize];
            if act == LEX_ACT_PURE_SKIP {{
                p += 1;
                while p < len && LEX_START_ACTION[bytes[p] as usize] == LEX_ACT_PURE_SKIP {{
                    p += 1;
                }}
                continue;
            }}
            if act >= LEX_ACT_SINGLE_BASE {{
                if act == LEX_ACT_DEAD {{
                    return ScanStep::Error(p);
                }}
                let kind = LEX_OUTCOME[(act as u8) as usize].0;
                *pos = p + 1;
                return ScanStep::Token(Token::new(kind, p as u32, (p + 1) as u32), false);
            }}
{run_branch}            let mut state = act as u8;
            let mut idx = p + 1;
            let mut best_end = idx;
            let mut best_state: u8 = if state > LEX_MAX_NON_ACCEPT {{ state }} else {{ 0 }};

            while idx < len {{
{delim_block}                let cls = LEX_CLASSES[bytes[idx] as usize] as usize;
                state = LEX_TRANSITIONS[state as usize][cls & LEX_STRIDE_MASK];
                if state == 0 {{
                    break;
                }}
                idx += 1;
                if state > LEX_MAX_NON_ACCEPT {{
                    best_state = state;
                    best_end = idx;
                }}
            }}

            if best_state == 0 {{
                return ScanStep::Error(p);
            }}
            let (kind, channel) = LEX_OUTCOME[best_state as usize];
            if channel == 1 {{
                p = best_end;
                continue;
            }}
            *pos = best_end;
            return ScanStep::Token(Token::new(kind, p as u32, best_end as u32), channel == 2);
        }}
        *pos = p;
        ScanStep::Eof"
    );

    emit_lexer_struct(out, &build_step_body, eof_var, has_trivia);
}

// The large-DFA path retains the original state numbers. A sink run may
// start after several keyword-prefix states, not just at the token start.
fn fallback_runs(out: &mut String, dfa: &ModeDfa) -> (String, String) {
    let mut arms = String::new();
    let mut initial = String::new();
    let mut masks = [0u8; 256];
    let mut sinks = 0;
    let mut delims = 0;
    let stride = dfa.class_count as usize;
    let start = dfa.start as usize * stride;
    let first = &dfa.transitions[start..start + stride];
    for (s, &acc) in dfa.accept.iter().enumerate().skip(1) {
        if s == dfa.start as usize {
            continue;
        }
        if acc != 0 && is_pure_self_loop(dfa, s) {
            let loops =
                |b: usize| dfa.transitions[s * stride + dfa.classes[b] as usize] as usize == s;
            if sinks == 8 || (0..128).filter(|&b| loops(b)).count() < 16 {
                continue;
            }
            let bit = 1u8 << sinks;
            for (b, mask) in masks.iter_mut().enumerate() {
                if loops(b) {
                    *mask |= bit;
                }
            }
            sinks += 1;
            writeln!(
                arms,
                "                    {s} => {{
                        while idx < len && LEX_RUN_MASK[bytes[idx] as usize] & {bit} != 0 {{
                            idx += 1;
                        }}
                        best_end = idx;
                        break;
                    }}"
            )
            .ok();
        } else if delims < 10
            && first.contains(&(s as u32))
            && let Some(pred) = detect_delim_predicate(dfa, s)
        {
            // Test delimiter states once at token start, not for every byte.
            // Leave the delimiter itself for the DFA (escapes, closing quotes).
            delims += 1;
            writeln!(
                initial,
                "                {s} => idx += bytes[idx..].iter().position(|&b| {pred}).unwrap_or(len - idx),"
            )
            .ok();
        }
    }
    if sinks != 0 {
        write_wrapped_array(out, "const LEX_RUN_MASK: &[u8]", &masks, |b| *b);
    }
    if !initial.is_empty() {
        initial = format!(
            "            match state {{\n{initial}                _ => {{}}\n            }}\n"
        );
    }
    if !arms.is_empty() {
        arms = format!(
            "                match state {{\n{arms}                    _ => {{}}\n                }}\n"
        );
    }
    (initial, arms)
}

#[allow(clippy::too_many_arguments)]
fn emit_fallback_lexer(
    out: &mut String,
    compiled: &CompiledGrammar,
    dfa: &ModeDfa,
    _names: &RustNames,
    eof_var: &str,
    has_trivia: bool,
    use_u16_states: bool,
    use_start_action: bool,
) {
    let class_count = dfa.class_count as usize;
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

    if use_u16_states {
        write_wrapped_array(
            out,
            "#[allow(dead_code)]\npub const LEX_TRANSITIONS: &[u16]",
            &dfa.transitions,
            |v| *v as u16,
        );
    } else {
        write_wrapped_array(
            out,
            "#[allow(dead_code)]\npub const LEX_TRANSITIONS: &[u32]",
            &dfa.transitions,
            |v| *v,
        );
    }

    write_wrapped_array(
        out,
        "#[allow(dead_code)]\npub const LEX_ACCEPT: &[u16]",
        &dfa.accept,
        |v| *v,
    );

    write_term_channel_and_eof(out, compiled);

    if use_start_action {
        let start = dfa.start as usize;
        let dead = dfa.dead;
        writeln!(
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
            if b % 16 == 0 {
                out.push_str("    ");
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
            write!(out, "{entry},").ok();
            if b % 16 == 15 || b + 1 == 256 {
                out.push('\n');
            } else {
                out.push(' ');
            }
        }
        writeln!(out, "];").ok();
    }

    let build_step_body = if use_start_action {
        let (initial, runs) = fallback_runs(out, dfa);
        [
            "        let bytes = source.as_bytes();
        let len = bytes.len();
        let mut p = *pos;
        while p < len {
            let act = LEX_START_ACTION[bytes[p] as usize];
            if act == LEX_ACT_PURE_SKIP {
                p += 1;
                while p < len && LEX_START_ACTION[bytes[p] as usize] == LEX_ACT_PURE_SKIP {
                    p += 1;
                }
                continue;
            }
            if act >= LEX_ACT_SINGLE_BASE {
                if act == LEX_ACT_DEAD {
                    return ScanStep::Error(p);
                }
                let tid = act - LEX_ACT_SINGLE_BASE;
                *pos = p + 1;
                return ScanStep::Token(
                    Token::new(TokenKind::from_u16_lossy(tid), p as u32, (p + 1) as u32),
                    false,
                );
            }

            let mut state = act as usize;
            let mut idx = p + 1;
",
            &initial,
            "            let mut best_end = idx;
            let mut best_acc = LEX_ACCEPT[state];

            while idx < len {
",
            &runs,
            "                let cls = LEX_CLASSES[bytes[idx] as usize] as usize;
                state = LEX_TRANSITIONS[state * LEX_CLASS_COUNT + cls] as usize;
                if state == LEX_DEAD as usize {
                    break;
                }
                idx += 1;
                let acc = LEX_ACCEPT[state];
                if acc != 0 {
                    best_acc = acc;
                    best_end = idx;
                }
            }

            if best_acc == 0 {
                return ScanStep::Error(p);
            }
            let term_idx = best_acc - 1;
            let channel = TERM_CHANNEL[term_idx as usize];
            if channel == 1 {
                p = best_end;
                continue;
            }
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
        }
        *pos = p;
        ScanStep::Eof",
        ]
        .concat()
    } else {
        "        let bytes = source.as_bytes();
        let len = bytes.len();
        let mut p = *pos;
        while p < len {
            let mut state = LEX_START as usize;
            let mut idx = p;
            let mut best_end = p;
            let mut best_acc = 0u16;

            while idx < len && state != LEX_DEAD as usize {
                let cls = LEX_CLASSES[bytes[idx] as usize] as usize;
                state = LEX_TRANSITIONS[state * LEX_CLASS_COUNT + cls] as usize;
                if state == LEX_DEAD as usize {
                    break;
                }
                idx += 1;
                let acc = LEX_ACCEPT[state];
                if acc != 0 {
                    best_acc = acc;
                    best_end = idx;
                }
            }

            if best_acc == 0 {
                return ScanStep::Error(p);
            }
            let term_idx = best_acc - 1;
            let channel = TERM_CHANNEL.get(term_idx as usize).copied().unwrap_or(0);
            if channel == 1 {
                p = best_end;
                continue;
            }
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
        }
        *pos = p;
        ScanStep::Eof"
            .to_string()
    };

    emit_lexer_struct(out, &build_step_body, eof_var, has_trivia);
}

fn write_term_channel_and_eof(out: &mut String, compiled: &CompiledGrammar) {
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
}

fn emit_lexer_struct(out: &mut String, build_step_body: &str, eof_var: &str, has_trivia: bool) {
    let tokenize_body = if has_trivia {
        format!(
            "        let cap = (source.len() / 3 + 16 + SENTINELS).clamp(16, 1 << 23);
        let mut tokens = Vec::with_capacity(cap);
        let mut trivia_mask = Vec::with_capacity(cap);
        let mut pos = 0usize;
        loop {{
            match Self::scan_step(source, &mut pos) {{
                ScanStep::Token(tok, is_trivia) => {{
                    tokens.push(tok);
                    trivia_mask.push(is_trivia);
                }}
                ScanStep::Eof => break,
                ScanStep::Error(bad_pos) => return Err(Self::build_lex_error(source, bad_pos)),
            }}
        }}
        if SENTINELS > 0 {{
            let eof = source.len() as u32;
            for _ in 0..SENTINELS {{
                tokens.push(Token::new(TokenKind::{eof_var}, eof, eof));
            }}
        }}
        Ok((tokens, trivia_mask))"
        )
    } else {
        format!(
            "        let cap = (source.len() / 3 + 16 + SENTINELS).clamp(16, 1 << 23);
        let mut tokens = Vec::with_capacity(cap);
        let mut pos = 0usize;
        loop {{
            match Self::scan_step(source, &mut pos) {{
                ScanStep::Token(tok, _) => {{
                    tokens.push(tok);
                }}
                ScanStep::Eof => break,
                ScanStep::Error(bad_pos) => return Err(Self::build_lex_error(source, bad_pos)),
            }}
        }}
        if SENTINELS > 0 {{
            let eof = source.len() as u32;
            for _ in 0..SENTINELS {{
                tokens.push(Token::new(TokenKind::{eof_var}, eof, eof));
            }}
        }}
        Ok((tokens, Vec::new()))"
        )
    };

    let recover_body = if has_trivia {
        format!(
            "        let cap = (source.len() / 3 + 16 + SENTINELS).clamp(16, 1 << 23);
        let mut tokens = Vec::with_capacity(cap);
        let mut trivia_mask = Vec::with_capacity(cap);
        let mut errors = Vec::new();
        let mut pos = 0usize;
        loop {{
            match Self::scan_step(source, &mut pos) {{
                ScanStep::Token(tok, is_trivia) => {{
                    tokens.push(tok);
                    trivia_mask.push(is_trivia);
                }}
                ScanStep::Eof => break,
                ScanStep::Error(bad_pos) => {{
                    let err = Self::build_lex_error(source, bad_pos);
                    pos = err.end as usize;
                    if errors.len() < max_errors {{
                        errors.push(err);
                    }} else {{
                        break;
                    }}
                }}
            }}
        }}
        if SENTINELS > 0 {{
            let eof = source.len() as u32;
            for _ in 0..SENTINELS {{
                tokens.push(Token::new(TokenKind::{eof_var}, eof, eof));
            }}
        }}
        (tokens, trivia_mask, errors)"
        )
    } else {
        format!(
            "        let cap = (source.len() / 3 + 16 + SENTINELS).clamp(16, 1 << 23);
        let mut tokens = Vec::with_capacity(cap);
        let mut errors = Vec::new();
        let mut pos = 0usize;
        loop {{
            match Self::scan_step(source, &mut pos) {{
                ScanStep::Token(tok, _) => {{
                    tokens.push(tok);
                }}
                ScanStep::Eof => break,
                ScanStep::Error(bad_pos) => {{
                    let err = Self::build_lex_error(source, bad_pos);
                    pos = err.end as usize;
                    if errors.len() < max_errors {{
                        errors.push(err);
                    }} else {{
                        break;
                    }}
                }}
            }}
        }}
        if SENTINELS > 0 {{
            let eof = source.len() as u32;
            for _ in 0..SENTINELS {{
                tokens.push(Token::new(TokenKind::{eof_var}, eof, eof));
            }}
        }}
        (tokens, Vec::new(), errors)"
        )
    };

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
        Self::tokenize_with_sentinels::<0>(source)
    }}

    #[inline]
    fn tokenize_with_sentinels<const SENTINELS: usize>(
        source: &'src str,
    ) -> Result<(Vec<Token>, Vec<bool>), ParseError> {{
{tokenize_body}
    }}

    pub fn tokenize_recovering(
        source: &'src str,
        max_errors: usize,
    ) -> (Vec<Token>, Vec<bool>, Vec<ParseError>) {{
        Self::tokenize_recovering_with_sentinels::<0>(source, max_errors)
    }}

    #[inline]
    fn tokenize_recovering_with_sentinels<const SENTINELS: usize>(
        source: &'src str,
        max_errors: usize,
    ) -> (Vec<Token>, Vec<bool>, Vec<ParseError>) {{
{recover_body}
    }}
}}"
    )
    .ok();
}

fn write_wrapped_array<T, U: std::fmt::Display>(
    out: &mut String,
    decl: &str,
    values: &[T],
    map: impl Fn(&T) -> U,
) {
    if values.is_empty() {
        writeln!(out, "{decl} = &[];").ok();
        return;
    }
    writeln!(out, "{decl} = &[").ok();
    for (i, item) in values.iter().enumerate() {
        if i % 20 == 0 {
            out.push_str("    ");
        }
        write!(out, "{},", map(item)).ok();
        if i % 20 == 19 || i + 1 == values.len() {
            out.push('\n');
        } else {
            out.push(' ');
        }
    }
    writeln!(out, "];").ok();
}

fn emit_modal_lexer(out: &mut String, compiled: &CompiledGrammar, names: &RustNames) {
    let eof_var = &names.eof_variant;
    let has_trivia = !compiled.hir.trivia_terms.is_empty();
    let num_modes = compiled.lex.modes.len();

    let mut all_trans: Vec<u32> = Vec::new();
    let mut all_accept: Vec<u16> = Vec::new();
    let mut all_outcomes = Vec::new();
    struct ModeMetaEntry {
        trans_off: usize,
        accept_off: usize,
        outcome_off: usize,
        start: u32,
        start_bof: u32,
        class_count: u16,
        eof_kind: u8,
        eof_dedent_term: u16,
    }
    let mut meta: Vec<ModeMetaEntry> = Vec::with_capacity(num_modes);
    let mut max_state = 0u32;

    for (idx, m) in compiled.lex.modes.iter().enumerate() {
        let out_off = all_outcomes.len();
        all_outcomes.extend_from_slice(&m.outcomes);

        // Deduplicate identical `(transitions, accept)` tables across modes (e.g. inherited modes
        // that differ only in `outcomes`, such as `INSIDE : DEFAULT` or `LONG_TEMPLATE : DEFAULT`).
        let reused = compiled.lex.modes[..idx]
            .iter()
            .enumerate()
            .find(|(_, prev)| prev.transitions == m.transitions && prev.accept == m.accept)
            .map(|(pi, _)| (meta[pi].trans_off, meta[pi].accept_off));

        let (trans_off, acc_off) = if let Some((to, ao)) = reused {
            (to, ao)
        } else {
            let to = all_trans.len();
            let ao = all_accept.len();
            for &t in &m.transitions {
                if t > max_state {
                    max_state = t;
                }
                all_trans.push(t);
            }
            all_accept.extend_from_slice(&m.accept);
            (to, ao)
        };

        let (eof_kind, eof_dedent_term) = match m.eof_action {
            LexEofAction::None => (0u8, u16::MAX),
            LexEofAction::Error => (1u8, u16::MAX),
            LexEofAction::Dedent(tid) => (2u8, tid),
        };
        meta.push(ModeMetaEntry {
            trans_off,
            accept_off: acc_off,
            outcome_off: out_off,
            start: m.start,
            start_bof: m.start_bof,
            class_count: m.class_count,
            eof_kind,
            eof_dedent_term,
        });
    }

    let use_u16_trans = max_state <= u16::MAX as u32;
    let uses_indent = compiled.lex.uses_indent();
    let uses_tags = compiled.lex.uses_tags();
    let start_mode = compiled.lex.start_mode as usize;

    write_term_channel_and_eof(out, compiled);
    writeln!(
        out,
        "#[allow(dead_code)]\npub const LEX_HAS_TRIVIA: bool = {has_trivia};"
    )
    .ok();
    if start_mode != 0 {
        writeln!(
            out,
            "#[allow(dead_code)]\nconst LEX_START_MODE: usize = {start_mode};"
        )
        .ok();
    }

    writeln!(
        out,
        "#[allow(dead_code)]\nconst LEX_MODE_CLASSES: [[u8; 256]; {num_modes}] = ["
    )
    .ok();
    for m in &compiled.lex.modes {
        writeln!(out, "    [").ok();
        for (i, &cls) in m.classes.iter().enumerate() {
            if i % 16 == 0 {
                out.push_str("        ");
            }
            write!(out, "{cls},").ok();
            if i % 16 == 15 || i + 1 == 256 {
                out.push('\n');
            } else {
                out.push(' ');
            }
        }
        writeln!(out, "    ],").ok();
    }
    writeln!(out, "];").ok();

    if uses_indent {
        writeln!(
            out,
            "#[allow(dead_code)]
#[derive(Clone, Copy)]
struct LexModeMeta {{
    trans_off: usize,
    accept_off: usize,
    outcome_off: usize,
    start: u32,
    start_bof: u32,
    class_count: usize,
    eof_kind: u8,
    eof_dedent_term: u16,
}}

#[allow(dead_code)]
const LEX_MODE_META: [LexModeMeta; {num_modes}] = ["
        )
        .ok();
        for e in meta {
            writeln!(
                out,
                "    LexModeMeta {{ trans_off: {}, accept_off: {}, outcome_off: {}, start: {}, start_bof: {}, class_count: {}, eof_kind: {}, eof_dedent_term: {} }},",
                e.trans_off,
                e.accept_off,
                e.outcome_off,
                e.start,
                e.start_bof,
                e.class_count,
                e.eof_kind,
                e.eof_dedent_term,
            )
            .ok();
        }
        writeln!(out, "];").ok();
    } else {
        writeln!(
            out,
            "#[allow(dead_code)]
#[derive(Clone, Copy)]
struct LexModeMeta {{
    trans_off: usize,
    accept_off: usize,
    outcome_off: usize,
    start: u32,
    start_bof: u32,
    class_count: usize,
    eof_error: bool,
}}

#[allow(dead_code)]
const LEX_MODE_META: [LexModeMeta; {num_modes}] = ["
        )
        .ok();
        for e in meta {
            let eof_error = e.eof_kind == 1;
            writeln!(
                out,
                "    LexModeMeta {{ trans_off: {}, accept_off: {}, outcome_off: {}, start: {}, start_bof: {}, class_count: {}, eof_error: {} }},",
                e.trans_off,
                e.accept_off,
                e.outcome_off,
                e.start,
                e.start_bof,
                e.class_count,
                eof_error,
            )
            .ok();
        }
        writeln!(out, "];").ok();
    }

    if use_u16_trans {
        write_wrapped_array(
            out,
            "#[allow(dead_code)]\nconst LEX_TRANSITIONS: &[u16]",
            &all_trans,
            |v| *v as u16,
        );
    } else {
        write_wrapped_array(
            out,
            "#[allow(dead_code)]\nconst LEX_TRANSITIONS: &[u32]",
            &all_trans,
            |v| *v,
        );
    }
    write_wrapped_array(
        out,
        "#[allow(dead_code)]\nconst LEX_ACCEPT: &[u16]",
        &all_accept,
        |v| *v,
    );

    let indent_outcome_fields = if uses_indent {
        "    indent_term: u16,\n    dedent_term: u16,\n    indent_tab: u8,\n"
    } else {
        ""
    };
    writeln!(
        out,
        "#[allow(dead_code)]
#[derive(Clone, Copy)]
struct LexOutcome {{
    term: u16,
    channel: u8,
    tr_kind: u8,
    tr_mode: u16,
    tr_count_kind: u8,
    tr_count_arg: u32,
    tr_count_min: u32,
    trim_kind: u8,
    trim_arg: u32,
    guard_kind: u8,
    guard_byte: u8,
    guard_fb_term: u16,
    guard_fb_channel: u8,
{indent_outcome_fields}}}

#[allow(dead_code)]
const LEX_OUTCOMES: &[LexOutcome] = &["
    )
    .ok();

    for oc in &all_outcomes {
        let term = oc.term.unwrap_or(u16::MAX);
        let channel: u8 = match oc.channel {
            TokenChannel::Normal => 0,
            TokenChannel::Skip => 1,
            TokenChannel::Trivia => 2,
        };
        let (tr_kind, tr_mode, tr_count_kind, tr_count_arg, tr_count_min) = match oc.transition {
            LexTransition::None => (0u8, 0u16, 0u8, 0u32, 0u32),
            LexTransition::Push {
                mode,
                count,
                save_tag,
            } => {
                let (ck, ca, cm) = encode_count_expr(count);
                (if save_tag { 5u8 } else { 1u8 }, mode, ck, ca, cm)
            }
            LexTransition::Goto {
                mode,
                count,
                save_tag,
            } => match (count, save_tag) {
                (None, false) => (2u8, mode, 0u8, 0u32, 0u32),
                (Some(c), false) => {
                    let (ck, ca, cm) = encode_count_expr(c);
                    (3u8, mode, ck, ca, cm)
                }
                (None, true) => (6u8, mode, 0u8, 0u32, 0u32),
                (Some(c), true) => {
                    let (ck, ca, cm) = encode_count_expr(c);
                    (7u8, mode, ck, ca, cm)
                }
            },
            LexTransition::Pop => (4u8, 0u16, 0u8, 0u32, 0u32),
        };
        let (trim_kind, trim_arg) = match oc.trim {
            LexTrim::None => (0u8, 0u32),
            LexTrim::Keep(n) => (1u8, n),
            LexTrim::KeepCount => (2u8, 0u32),
            LexTrim::Drop(n) => (3u8, n),
        };
        let (guard_kind, guard_byte, guard_fb_term, guard_fb_channel) =
            match (oc.count_guard, oc.tag_guard) {
                (Some(g), _) => (
                    if g.split_excess { 1u8 } else { 2u8 },
                    g.byte,
                    g.fallback_term.unwrap_or(u16::MAX),
                    match g.fallback_channel {
                        TokenChannel::Normal => 0u8,
                        TokenChannel::Skip => 1u8,
                        TokenChannel::Trivia => 2u8,
                    },
                ),
                (None, Some(tg)) => (
                    3u8,
                    0u8,
                    tg.fallback_term.unwrap_or(u16::MAX),
                    match tg.fallback_channel {
                        TokenChannel::Normal => 0u8,
                        TokenChannel::Skip => 1u8,
                        TokenChannel::Trivia => 2u8,
                    },
                ),
                (None, None) => (0u8, 0u8, u16::MAX, 1u8),
            };
        if uses_indent {
            let (indent_term, dedent_term, indent_tab) = match oc.indent {
                None => (u16::MAX, u16::MAX, 0u8),
                Some(ind) => (ind.indent_term, ind.dedent_term, ind.tab_width),
            };
            writeln!(
                out,
                "    LexOutcome {{ term: {term}, channel: {channel}, tr_kind: {tr_kind}, tr_mode: {tr_mode}, tr_count_kind: {tr_count_kind}, tr_count_arg: {tr_count_arg}, tr_count_min: {tr_count_min}, trim_kind: {trim_kind}, trim_arg: {trim_arg}, guard_kind: {guard_kind}, guard_byte: {guard_byte}, guard_fb_term: {guard_fb_term}, guard_fb_channel: {guard_fb_channel}, indent_term: {indent_term}, dedent_term: {dedent_term}, indent_tab: {indent_tab} }},"
            )
            .ok();
        } else {
            writeln!(
                out,
                "    LexOutcome {{ term: {term}, channel: {channel}, tr_kind: {tr_kind}, tr_mode: {tr_mode}, tr_count_kind: {tr_count_kind}, tr_count_arg: {tr_count_arg}, tr_count_min: {tr_count_min}, trim_kind: {trim_kind}, trim_arg: {trim_arg}, guard_kind: {guard_kind}, guard_byte: {guard_byte}, guard_fb_term: {guard_fb_term}, guard_fb_channel: {guard_fb_channel} }},"
            )
            .ok();
        }
    }
    writeln!(out, "];").ok();

    let indent_err_arm_strict = if uses_indent {
        "\n                ScanStep::IndentError(s, e, msg) => return Err(Self::build_indent_error(source, s, e, msg)),"
    } else {
        ""
    };
    let indent_err_arm_recover = if uses_indent {
        "\n                ScanStep::IndentError(s, e, msg) => {\n                    if errors.len() < max_errors {\n                        errors.push(Self::build_indent_error(source, s, e, msg));\n                    } else {\n                        break;\n                    }\n                }"
    } else {
        ""
    };

    let tokenize_body = if has_trivia {
        format!(
            "        let cap = (source.len() / 3 + 16 + SENTINELS).clamp(16, 1 << 23);
        let mut tokens = Vec::with_capacity(cap);
        let mut trivia_mask = Vec::with_capacity(cap);
        let mut lx = Self::new(source);
        loop {{
            match lx.scan_step() {{
                ScanStep::Token(tok, is_trivia) => {{
                    tokens.push(tok);
                    trivia_mask.push(is_trivia);
                }}
                ScanStep::Eof => break,
                ScanStep::Error(bad_pos) => return Err(Self::build_lex_error(source, bad_pos)),
                ScanStep::EofError => return Err(Self::build_eof_error(source)),{indent_err_arm_strict}
            }}
        }}
        if SENTINELS > 0 {{
            let eof = source.len() as u32;
            for _ in 0..SENTINELS {{
                tokens.push(Token::new(TokenKind::{eof_var}, eof, eof));
            }}
        }}
        Ok((tokens, trivia_mask))"
        )
    } else {
        format!(
            "        let cap = (source.len() / 3 + 16 + SENTINELS).clamp(16, 1 << 23);
        let mut tokens = Vec::with_capacity(cap);
        let mut lx = Self::new(source);
        loop {{
            match lx.scan_step() {{
                ScanStep::Token(tok, _) => {{
                    tokens.push(tok);
                }}
                ScanStep::Eof => break,
                ScanStep::Error(bad_pos) => return Err(Self::build_lex_error(source, bad_pos)),
                ScanStep::EofError => return Err(Self::build_eof_error(source)),{indent_err_arm_strict}
            }}
        }}
        if SENTINELS > 0 {{
            let eof = source.len() as u32;
            for _ in 0..SENTINELS {{
                tokens.push(Token::new(TokenKind::{eof_var}, eof, eof));
            }}
        }}
        Ok((tokens, Vec::new()))"
        )
    };

    let recover_body = if has_trivia {
        format!(
            "        let cap = (source.len() / 3 + 16 + SENTINELS).clamp(16, 1 << 23);
        let mut tokens = Vec::with_capacity(cap);
        let mut trivia_mask = Vec::with_capacity(cap);
        let mut errors = Vec::new();
        let mut lx = Self::new(source);
        loop {{
            match lx.scan_step() {{
                ScanStep::Token(tok, is_trivia) => {{
                    tokens.push(tok);
                    trivia_mask.push(is_trivia);
                }}
                ScanStep::Eof => break,
                ScanStep::Error(bad_pos) => {{
                    let err = Self::build_lex_error(source, bad_pos);
                    lx.pos = err.end as usize;
                    if errors.len() < max_errors {{
                        errors.push(err);
                    }} else {{
                        break;
                    }}
                }}
                ScanStep::EofError => {{
                    if errors.len() < max_errors {{
                        errors.push(Self::build_eof_error(source));
                    }}
                    break;
                }}{indent_err_arm_recover}
            }}
        }}
        if SENTINELS > 0 {{
            let eof = source.len() as u32;
            for _ in 0..SENTINELS {{
                tokens.push(Token::new(TokenKind::{eof_var}, eof, eof));
            }}
        }}
        (tokens, trivia_mask, errors)"
        )
    } else {
        format!(
            "        let cap = (source.len() / 3 + 16 + SENTINELS).clamp(16, 1 << 23);
        let mut tokens = Vec::with_capacity(cap);
        let mut errors = Vec::new();
        let mut lx = Self::new(source);
        loop {{
            match lx.scan_step() {{
                ScanStep::Token(tok, _) => {{
                    tokens.push(tok);
                }}
                ScanStep::Eof => break,
                ScanStep::Error(bad_pos) => {{
                    let err = Self::build_lex_error(source, bad_pos);
                    lx.pos = err.end as usize;
                    if errors.len() < max_errors {{
                        errors.push(err);
                    }} else {{
                        break;
                    }}
                }}
                ScanStep::EofError => {{
                    if errors.len() < max_errors {{
                        errors.push(Self::build_eof_error(source));
                    }}
                    break;
                }}{indent_err_arm_recover}
            }}
        }}
        if SENTINELS > 0 {{
            let eof = source.len() as u32;
            for _ in 0..SENTINELS {{
                tokens.push(Token::new(TokenKind::{eof_var}, eof, eof));
            }}
        }}
        (tokens, Vec::new(), errors)"
        )
    };

    let init_mode_expr = if start_mode != 0 {
        "LEX_START_MODE"
    } else {
        "0"
    };
    let scan_step_variant = if uses_indent {
        "\n    IndentError(usize, usize, &'static str),"
    } else {
        ""
    };
    let lexer_indent_fields = if uses_indent {
        "\n    indent_stack: Vec<(u32, u32)>,\n    pending_indent: Option<(u16, u32, u32)>,\n    pending_dedents: u32,\n    pending_dedent_term: u16,\n    pending_dedent_pos: u32,\n    pending_indent_err: Option<(usize, usize, &'static str)>,"
    } else {
        ""
    };
    let lexer_indent_init = if uses_indent {
        "\n            indent_stack: vec![(0, 0)],\n            pending_indent: None,\n            pending_dedents: 0,\n            pending_dedent_term: 0,\n            pending_dedent_pos: 0,\n            pending_indent_err: None,"
    } else {
        ""
    };
    let drain_pending_code = if uses_indent {
        "        if let Some((tid, s, e)) = self.pending_indent.take() {
            return ScanStep::Token(Token::new(TokenKind::from_u16_lossy(tid), s, e), false);
        }
        if self.pending_dedents > 0 {
            self.pending_dedents -= 1;
            let p = self.pending_dedent_pos;
            return ScanStep::Token(
                Token::new(TokenKind::from_u16_lossy(self.pending_dedent_term), p, p),
                false,
            );
        }
        if let Some((s, e, msg)) = self.pending_indent_err.take() {
            return ScanStep::IndentError(s, e, msg);
        }\n"
    } else {
        ""
    };
    let indent_emit_code = if uses_indent {
        "            self.pos = tok_end;
            let emits_self = oc.channel != 1 && oc.term != u16::MAX;
            if oc.indent_tab != 0 && !(tok_end == len && tok_end > p) {
                let tab = oc.indent_tab as u32;
                let mut col = 0u32;
                let mut altcol = 0u32;
                let mut k = p;
                while k < tok_end {
                    match bytes[k] {
                        b' ' => {
                            col += 1;
                            altcol += 1;
                        }
                        b'\\t' => {
                            col = (col / tab + 1) * tab;
                            altcol += 1;
                        }
                        b'\\x0c' => {
                            col = 0;
                            altcol = 0;
                        }
                        _ => {}
                    }
                    k += 1;
                }
                let &(top_col, top_alt) = self.indent_stack.last().unwrap_or(&(0, 0));
                if col == top_col {
                    if altcol != top_alt {
                        let msg = \"inconsistent use of tabs and spaces in indentation\";
                        if emits_self {
                            self.pending_indent_err = Some((p, tok_end, msg));
                        } else {
                            return ScanStep::IndentError(p, tok_end, msg);
                        }
                    }
                } else if col > top_col {
                    if altcol <= top_alt {
                        let msg = \"inconsistent use of tabs and spaces in indentation\";
                        if emits_self {
                            self.pending_indent_err = Some((p, tok_end, msg));
                        } else {
                            return ScanStep::IndentError(p, tok_end, msg);
                        }
                    } else {
                        self.indent_stack.push((col, altcol));
                        if emits_self {
                            self.pending_indent = Some((oc.indent_term, p as u32, tok_end as u32));
                        } else {
                            return ScanStep::Token(
                                Token::new(
                                    TokenKind::from_u16_lossy(oc.indent_term),
                                    p as u32,
                                    tok_end as u32,
                                ),
                                false,
                            );
                        }
                    }
                } else {
                    let mut dedents = 0u32;
                    while self.indent_stack.len() > 1
                        && self.indent_stack.last().is_some_and(|&(c, _)| c > col)
                    {
                        self.indent_stack.pop();
                        dedents += 1;
                    }
                    let &(matched_col, matched_alt) = self.indent_stack.last().unwrap_or(&(0, 0));
                    if matched_col != col {
                        let msg = \"unindent does not match any outer indentation level\";
                        if emits_self {
                            self.pending_indent_err = Some((p, tok_end, msg));
                        } else {
                            return ScanStep::IndentError(p, tok_end, msg);
                        }
                    } else if matched_alt != altcol {
                        let msg = \"inconsistent use of tabs and spaces in indentation\";
                        if emits_self {
                            self.pending_indent_err = Some((p, tok_end, msg));
                        } else {
                            return ScanStep::IndentError(p, tok_end, msg);
                        }
                    } else if dedents > 0 {
                        if emits_self {
                            self.pending_dedents = dedents;
                            self.pending_dedent_term = oc.dedent_term;
                            self.pending_dedent_pos = tok_end as u32;
                        } else {
                            if dedents > 1 {
                                self.pending_dedents = dedents - 1;
                                self.pending_dedent_term = oc.dedent_term;
                                self.pending_dedent_pos = tok_end as u32;
                            }
                            return ScanStep::Token(
                                Token::new(
                                    TokenKind::from_u16_lossy(oc.dedent_term),
                                    tok_end as u32,
                                    tok_end as u32,
                                ),
                                false,
                            );
                        }
                    }
                }
            }
            if !emits_self {
                continue;
            }
            return ScanStep::Token(
                Token::new(
                    TokenKind::from_u16_lossy(oc.term),
                    p as u32,
                    tok_end as u32,
                ),
                oc.channel == 2,
            );"
    } else {
        "            self.pos = tok_end;
            if oc.channel == 1 || oc.term == u16::MAX {
                continue;
            }
            return ScanStep::Token(
                Token::new(
                    TokenKind::from_u16_lossy(oc.term),
                    p as u32,
                    tok_end as u32,
                ),
                oc.channel == 2,
            );"
    };
    let eof_code = if uses_indent {
        "        let eof_meta = LEX_MODE_META[self.mode];
        if eof_meta.eof_kind == 2 && self.indent_stack.len() > 1 {
            self.indent_stack.pop();
            let eof = len as u32;
            return ScanStep::Token(
                Token::new(TokenKind::from_u16_lossy(eof_meta.eof_dedent_term), eof, eof),
                false,
            );
        }
        if !self.eof_reported && eof_meta.eof_kind == 1 {
            self.eof_reported = true;
            return ScanStep::EofError;
        }
        ScanStep::Eof"
    } else {
        "        if !self.eof_reported && LEX_MODE_META[self.mode].eof_error {
            self.eof_reported = true;
            return ScanStep::EofError;
        }
        ScanStep::Eof"
    };
    let indent_error_helper = if uses_indent {
        "
    #[cold]
    #[inline(never)]
    fn build_indent_error(source: &str, start: usize, end: usize, msg: &'static str) -> ParseError {
        ParseError {
            code: \"E_LEX_UNEXPECTED\",
            message: msg.to_string(),
            start: start as u32,
            end: end as u32,
            found: Some(source[start..end].to_string()),
            expected: Vec::new(),
            rules: Vec::new(),
        }
    }
"
    } else {
        ""
    };
    let next_tok_indent_arm = if uses_indent {
        "\n            ScanStep::IndentError(s, e, msg) => Some(Err(Self::build_indent_error(self.source, s, e, msg))),"
    } else {
        ""
    };

    let lexer_tag_fields = if uses_tags {
        "\n    frame_tag_start: usize,\n    frame_tag_end: usize,\n    stack: Vec<(u16, u32, usize, usize)>,"
    } else {
        "\n    stack: Vec<(u16, u32)>,"
    };
    let lexer_tag_init = if uses_tags {
        "\n            frame_tag_start: 0,\n            frame_tag_end: 0,\n            stack: Vec::new(),"
    } else {
        "\n            stack: Vec::new(),"
    };
    let tag_guard_branch = if uses_tags {
        " else if oc.guard_kind == 3 {
                    if &bytes[p..best_end] != &bytes[self.frame_tag_start..self.frame_tag_end] {
                        self.pos = best_end;
                        self.zero_advance = 0;
                        if oc.guard_fb_channel == 1 || oc.guard_fb_term == u16::MAX {
                            continue;
                        }
                        return ScanStep::Token(
                            Token::new(
                                TokenKind::from_u16_lossy(oc.guard_fb_term),
                                p as u32,
                                best_end as u32,
                            ),
                            oc.guard_fb_channel == 2,
                        );
                    }
                    true
                }"
    } else {
        ""
    };
    let transition_match_code = if uses_tags {
        "            match oc.tr_kind {
                1 | 5 => {
                    let nc = Self::eval_count(
                        oc.tr_count_kind,
                        oc.tr_count_arg,
                        oc.tr_count_min,
                        bytes,
                        p,
                        tok_end,
                    );
                    self.stack.push((
                        self.mode as u16,
                        self.frame_count,
                        self.frame_tag_start,
                        self.frame_tag_end,
                    ));
                    self.mode = oc.tr_mode as usize;
                    self.frame_count = nc;
                    if oc.tr_kind == 5 {
                        self.frame_tag_start = p;
                        self.frame_tag_end = tok_end;
                    } else {
                        self.frame_tag_start = 0;
                        self.frame_tag_end = 0;
                    }
                }
                2 | 6 => {
                    self.mode = oc.tr_mode as usize;
                    if oc.tr_kind == 6 {
                        self.frame_tag_start = p;
                        self.frame_tag_end = tok_end;
                    }
                }
                3 | 7 => {
                    let nc = Self::eval_count(
                        oc.tr_count_kind,
                        oc.tr_count_arg,
                        oc.tr_count_min,
                        bytes,
                        p,
                        tok_end,
                    );
                    self.mode = oc.tr_mode as usize;
                    self.frame_count = nc;
                    if oc.tr_kind == 7 {
                        self.frame_tag_start = p;
                        self.frame_tag_end = tok_end;
                    }
                }
                4 => {
                    if let Some((pm, pc, ts, te)) = self.stack.pop() {
                        self.mode = pm as usize;
                        self.frame_count = pc;
                        self.frame_tag_start = ts;
                        self.frame_tag_end = te;
                    } else {
                        self.mode = 0;
                        self.frame_count = 0;
                        self.frame_tag_start = 0;
                        self.frame_tag_end = 0;
                    }
                }
                _ => {}
            }"
    } else {
        "            match oc.tr_kind {
                1 => {
                    let nc = Self::eval_count(
                        oc.tr_count_kind,
                        oc.tr_count_arg,
                        oc.tr_count_min,
                        bytes,
                        p,
                        tok_end,
                    );
                    self.stack.push((self.mode as u16, self.frame_count));
                    self.mode = oc.tr_mode as usize;
                    self.frame_count = nc;
                }
                2 => {
                    self.mode = oc.tr_mode as usize;
                }
                3 => {
                    let nc = Self::eval_count(
                        oc.tr_count_kind,
                        oc.tr_count_arg,
                        oc.tr_count_min,
                        bytes,
                        p,
                        tok_end,
                    );
                    self.mode = oc.tr_mode as usize;
                    self.frame_count = nc;
                }
                4 => {
                    if let Some((pm, pc)) = self.stack.pop() {
                        self.mode = pm as usize;
                        self.frame_count = pc;
                    } else {
                        self.mode = 0;
                        self.frame_count = 0;
                    }
                }
                _ => {}
            }"
    };

    writeln!(
        out,
        "#[derive(Debug, Clone, Copy)]
enum ScanStep {{
    Token(Token, bool),
    Eof,
    Error(usize),
    EofError,{scan_step_variant}
}}

#[allow(dead_code)]
#[derive(Debug, Clone)]
pub struct Lexer<'src> {{
    source: &'src str,
    pos: usize,
    mode: usize,
    frame_count: u32,{lexer_tag_fields}
    eof_reported: bool,
    zero_advance: u32,{lexer_indent_fields}
}}

#[allow(dead_code)]
impl<'src> Lexer<'src> {{
    #[inline]
    pub fn new(source: &'src str) -> Self {{
        Self {{
            source,
            pos: 0,
            mode: {init_mode_expr},
            frame_count: 0,{lexer_tag_init}
            eof_reported: false,
            zero_advance: 0,{lexer_indent_init}
        }}
    }}

    #[inline]
    fn eval_count(kind: u8, arg: u32, min: u32, bytes: &[u8], start: usize, end: usize) -> u32 {{
        match kind {{
            1 => arg,
            2 => {{
                let mut m = 0u32;
                let byte = arg as u8;
                while (start + m as usize) < end && bytes[start + m as usize] == byte {{
                    m += 1;
                }}
                if m < min {{ min }} else {{ m }}
            }}
            3 => (end.saturating_sub(start)).saturating_sub(arg as usize) as u32,
            _ => 0,
        }}
    }}

    #[inline]
    fn next_char_end(source: &str, pos: usize) -> usize {{
        let ch_len = source[pos..]
            .chars()
            .next()
            .map_or(1, char::len_utf8);
        (pos + ch_len).min(source.len())
    }}

    #[inline]
    fn scan_step(&mut self) -> ScanStep {{
{drain_pending_code}        let bytes = self.source.as_bytes();
        let len = bytes.len();
        while self.pos < len {{
            let p = self.pos;
            let meta = LEX_MODE_META[self.mode];
            let classes = &LEX_MODE_CLASSES[self.mode];
            let mut state = if p == 0 {{ meta.start_bof }} else {{ meta.start }} as usize;
            let mut idx = p;
            let mut best_end = p;
            let mut best_acc = 0u16;

            while idx < len && state != 0 {{
                let cls = classes[bytes[idx] as usize] as usize;
                state = LEX_TRANSITIONS[meta.trans_off + state * meta.class_count + cls] as usize;
                if state == 0 {{
                    break;
                }}
                idx += 1;
                let acc = LEX_ACCEPT[meta.accept_off + state];
                if acc != 0 {{
                    best_acc = acc;
                    best_end = idx;
                }}
            }}

            if best_acc == 0 {{
                self.zero_advance = 0;
                return ScanStep::Error(p);
            }}

            let oc = LEX_OUTCOMES[meta.outcome_off + (best_acc - 1) as usize];

            if oc.guard_kind != 0 {{
                let matched = if oc.guard_kind == 1 {{
                    let mut m = 0u32;
                    while (p + m as usize) < best_end && bytes[p + m as usize] == oc.guard_byte {{
                        m += 1;
                    }}
                    if m != self.frame_count {{
                        let mut fb_end = if m < self.frame_count {{
                            p + m as usize
                        }} else {{
                            p + (m - self.frame_count) as usize
                        }};
                        if fb_end <= p {{
                            fb_end = Self::next_char_end(self.source, p);
                        }}
                        self.pos = fb_end;
                        self.zero_advance = 0;
                        if oc.guard_fb_channel == 1 || oc.guard_fb_term == u16::MAX {{
                            continue;
                        }}
                        return ScanStep::Token(
                            Token::new(
                                TokenKind::from_u16_lossy(oc.guard_fb_term),
                                p as u32,
                                fb_end as u32,
                            ),
                            oc.guard_fb_channel == 2,
                        );
                    }}
                    true
                }}{tag_guard_branch} else {{
                    let mut m = 0u32;
                    let mut k = p;
                    while k < best_end {{
                        if bytes[k] == oc.guard_byte {{
                            m += 1;
                        }}
                        k += 1;
                    }}
                    if m != self.frame_count {{
                        self.pos = best_end;
                        self.zero_advance = 0;
                        if oc.guard_fb_channel == 1 || oc.guard_fb_term == u16::MAX {{
                            continue;
                        }}
                        return ScanStep::Token(
                            Token::new(
                                TokenKind::from_u16_lossy(oc.guard_fb_term),
                                p as u32,
                                best_end as u32,
                            ),
                            oc.guard_fb_channel == 2,
                        );
                    }}
                    true
                }};
                let _ = matched;
            }}

            let mut tok_end = match oc.trim_kind {{
                1 => (p + oc.trim_arg as usize).min(best_end),
                2 => (p + self.frame_count as usize).min(best_end),
                3 => best_end.saturating_sub(oc.trim_arg as usize).max(p),
                _ => best_end,
            }};
            if tok_end <= p {{
                self.zero_advance += 1;
                if oc.tr_kind == 0 || self.zero_advance > 16 {{
                    tok_end = Self::next_char_end(self.source, p);
                    self.zero_advance = 0;
                }}
            }} else {{
                self.zero_advance = 0;
            }}

{transition_match_code}

{indent_emit_code}
        }}

{eof_code}
    }}

    #[cold]
    #[inline(never)]
    fn build_lex_error(source: &str, start_pos: usize) -> ParseError {{
        let end_pos = Self::next_char_end(source, start_pos);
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

    #[cold]
    #[inline(never)]
    fn build_eof_error(source: &str) -> ParseError {{
        let eof = source.len() as u32;
        ParseError {{
            code: \"E_LEX_UNEXPECTED\",
            message: \"unexpected end of input\".to_string(),
            start: eof,
            end: eof,
            found: None,
            expected: Vec::new(),
            rules: Vec::new(),
        }}
    }}{indent_error_helper}

    #[inline]
    pub fn next_token(&mut self) -> Option<Result<(Token, bool), ParseError>> {{
        match self.scan_step() {{
            ScanStep::Token(tok, is_trivia) => Some(Ok((tok, is_trivia))),
            ScanStep::Eof => None,
            ScanStep::Error(bad_pos) => {{
                let err = Self::build_lex_error(self.source, bad_pos);
                self.pos = err.end as usize;
                Some(Err(err))
            }}
            ScanStep::EofError => Some(Err(Self::build_eof_error(self.source))),{next_tok_indent_arm}
        }}
    }}

    pub fn tokenize(source: &'src str) -> Result<(Vec<Token>, Vec<bool>), ParseError> {{
        Self::tokenize_with_sentinels::<0>(source)
    }}

    #[inline]
    fn tokenize_with_sentinels<const SENTINELS: usize>(
        source: &'src str,
    ) -> Result<(Vec<Token>, Vec<bool>), ParseError> {{
{tokenize_body}
    }}

    pub fn tokenize_recovering(
        source: &'src str,
        max_errors: usize,
    ) -> (Vec<Token>, Vec<bool>, Vec<ParseError>) {{
        Self::tokenize_recovering_with_sentinels::<0>(source, max_errors)
    }}

    #[inline]
    fn tokenize_recovering_with_sentinels<const SENTINELS: usize>(
        source: &'src str,
        max_errors: usize,
    ) -> (Vec<Token>, Vec<bool>, Vec<ParseError>) {{
{recover_body}
    }}
}}"
    )
    .ok();
}

fn encode_count_expr(c: LexCountExpr) -> (u8, u32, u32) {
    match c {
        LexCountExpr::Zero => (0, 0, 0),
        LexCountExpr::Const(n) => (1, n, 0),
        LexCountExpr::LeadingByte { byte, min } => (2, byte as u32, min),
        LexCountExpr::LenSub(sub) => (3, sub, 0),
    }
}
