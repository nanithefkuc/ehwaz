use std::collections::VecDeque;

use regex_automata::Anchored;
use regex_automata::MatchKind;
use regex_automata::dfa::dense::{self, DFA};
use regex_automata::dfa::{Automaton, StartKind};
use regex_automata::util::primitives::StateID;
use regex_automata::util::start;
use regex_syntax::ParserBuilder;
use rustc_hash::{FxHashMap, FxHashSet};

use crate::arena::Idx;
use crate::arena::TermId;
use crate::diagnostic::{Diagnostic, Diagnostics};
use crate::hir::{Hir, RegexFlags, Terminal, TerminalKind};
use crate::plan::{LexPlan, LexTerminalInfo, ModeDfa};

/// Compile all terminals in `hir` into a single maximal-munch [`LexPlan`].
pub fn compile(hir: &Hir) -> Result<LexPlan, Diagnostics> {
    if hir.terminals.len() > u16::MAX as usize {
        let mut diags = Diagnostics::new();
        diags.error(
            "E_LEX_TOO_MANY_TERMINALS",
            format!(
                "grammar defines {} terminals, exceeding the {} terminal limit",
                hir.terminals.len(),
                u16::MAX
            ),
        );
        return Err(diags);
    }

    let terminals: Vec<LexTerminalInfo> = hir
        .terminals
        .iter()
        .map(|(id, term)| LexTerminalInfo {
            id,
            name: term.name.clone(),
            display: term.display.clone(),
            channel: term.channel,
        })
        .collect();
    let eof_kind = hir.terminals.len() as u16;

    if hir.terminals.is_empty() {
        return Ok(LexPlan {
            modes: vec![empty_mode_dfa()],
            terminals,
            eof_kind,
        });
    }

    let patterns = prepare_patterns(hir)?;
    let dfa = build_anchored_dfa(&patterns)?;
    let start_sid = dfa
        .start_state(&start::Config::new().anchored(Anchored::Yes))
        .map_err(|err| {
            let mut diags = Diagnostics::new();
            diags.error(
                "E_LEX_BUILD_FAILED",
                format!("failed to obtain anchored DFA start state: {err}"),
            );
            diags
        })?;

    check_empty_matches(&dfa, start_sid, hir)?;
    let mode = lower_mode_dfa(&dfa, start_sid, hir)?;

    Ok(LexPlan {
        modes: vec![mode],
        terminals,
        eof_kind,
    })
}

fn empty_mode_dfa() -> ModeDfa {
    ModeDfa {
        classes: [0; 256],
        class_count: 1,
        start: 0,
        dead: 0,
        transitions: vec![0],
        accept: vec![0],
    }
}

fn term_label(term: &Terminal) -> String {
    if term.display.is_empty() || term.display == term.name {
        format!("`{}`", term.name)
    } else {
        format!("`{}` ({})", term.name, term.display)
    }
}

fn prepare_patterns(hir: &Hir) -> Result<Vec<String>, Diagnostics> {
    let mut patterns = Vec::with_capacity(hir.terminals.len());
    let mut diags = Diagnostics::new();

    for (_id, term) in hir.terminals.iter() {
        match &term.kind {
            TerminalKind::Literal(lit) => {
                patterns.push(regex_syntax::escape(lit));
            }
            TerminalKind::Regex { pattern, flags } => {
                match validate_and_wrap_regex(term, pattern, *flags) {
                    Ok(wrapped) => patterns.push(wrapped),
                    Err(diag) => diags.push(diag),
                }
            }
        }
    }

    if diags.has_errors() {
        Err(diags)
    } else {
        Ok(patterns)
    }
}

fn validate_and_wrap_regex(
    term: &Terminal,
    pattern: &str,
    flags: RegexFlags,
) -> Result<String, Diagnostic> {
    let mut parser = ParserBuilder::new();
    parser
        .case_insensitive(flags.case_insensitive)
        .dot_matches_new_line(flags.dot_all)
        .multi_line(flags.multi_line)
        .ignore_whitespace(flags.ignore_whitespace)
        .unicode(flags.unicode);

    let parsed = parser.build().parse(pattern).map_err(|err| {
        Diagnostic::error(
            "E_LEX_INVALID_REGEX",
            format!("invalid regex in terminal {}: {err}", term_label(term)),
        )
        .with_label(term.span, "invalid terminal regex")
    })?;

    if parsed.properties().look_set().contains_word() {
        return Err(Diagnostic::error(
            "E_LEX_WORD_BOUNDARY",
            format!(
                "unsupported word-boundary assertion (\\b or \\B) in terminal {}; \
                 dense byte DFAs cannot reliably enforce word boundaries",
                term_label(term)
            ),
        )
        .with_label(term.span, "word-boundary assertion not supported here"));
    }

    let wrapped = wrap_regex_with_flags(pattern, flags, flags.ignore_whitespace);
    if regex_syntax::parse(&wrapped).is_ok() {
        return Ok(wrapped);
    }

    // If `pattern` enabled `(?x)` inline and ended inside a `# comment` without
    // a trailing newline, terminate the comment before closing the flag group.
    let wrapped_nl = wrap_regex_with_flags(pattern, flags, true);
    regex_syntax::parse(&wrapped_nl).map_err(|err| {
        Diagnostic::error(
            "E_LEX_INVALID_REGEX",
            format!("invalid regex in terminal {}: {err}", term_label(term)),
        )
        .with_label(term.span, "invalid terminal regex")
    })?;

    Ok(wrapped_nl)
}

fn wrap_regex_with_flags(pattern: &str, flags: RegexFlags, trailing_newline: bool) -> String {
    let mut on = String::with_capacity(5);
    let mut off = String::with_capacity(5);
    if flags.case_insensitive {
        on.push('i');
    } else {
        off.push('i');
    }
    if flags.dot_all {
        on.push('s');
    } else {
        off.push('s');
    }
    if flags.multi_line {
        on.push('m');
    } else {
        off.push('m');
    }
    if flags.ignore_whitespace {
        on.push('x');
    } else {
        off.push('x');
    }
    if flags.unicode {
        on.push('u');
    } else {
        off.push('u');
    }

    let suffix = if trailing_newline { "\n" } else { "" };
    if off.is_empty() {
        format!("(?{on}:{pattern}{suffix})")
    } else {
        format!("(?{on}-{off}:{pattern}{suffix})")
    }
}

fn build_anchored_dfa(patterns: &[String]) -> Result<DFA<Vec<u32>>, Diagnostics> {
    dense::Builder::new()
        .configure(
            dense::Config::new()
                .start_kind(StartKind::Anchored)
                .match_kind(MatchKind::All),
        )
        .build_many(patterns)
        .map_err(|err| {
            let mut diags = Diagnostics::new();
            diags.error(
                "E_LEX_BUILD_FAILED",
                format!("failed to compile lexer DFA: {err}"),
            );
            diags
        })
}

fn check_empty_matches(
    dfa: &DFA<Vec<u32>>,
    start_sid: StateID,
    hir: &Hir,
) -> Result<(), Diagnostics> {
    let eoi_start = dfa.next_eoi_state(start_sid);
    if !dfa.is_match_state(eoi_start) {
        return Ok(());
    }

    let mut diags = Diagnostics::new();
    let mut seen = FxHashSet::default();
    for i in 0..dfa.match_len(eoi_start) {
        let pid = dfa.match_pattern(eoi_start, i);
        let term_id = TermId::from_index(pid.as_usize());
        if !seen.insert(term_id) {
            continue;
        }
        let term = &hir.terminals[term_id];
        diags.push(
            Diagnostic::error(
                "E_LEX_EMPTY_MATCH",
                format!(
                    "lexer terminal {} can match the empty string",
                    term_label(term)
                ),
            )
            .with_label(term.span, "terminal matches empty input"),
        );
    }

    Err(diags)
}

fn lower_mode_dfa(
    dfa: &DFA<Vec<u32>>,
    start_sid: StateID,
    hir: &Hir,
) -> Result<ModeDfa, Diagnostics> {
    let byte_classes = dfa.byte_classes();
    let class_count_usize = byte_classes
        .alphabet_len()
        .checked_sub(1)
        .expect("byte alphabet always includes EOI");
    let class_count = u16::try_from(class_count_usize).expect("at most 256 byte classes");

    let mut classes = [0u8; 256];
    let mut rep_bytes = vec![None; class_count_usize];
    for b in 0u8..=255 {
        let cls = byte_classes.get(b);
        classes[b as usize] = cls;
        if rep_bytes[cls as usize].is_none() {
            rep_bytes[cls as usize] = Some(b);
        }
    }
    let rep_bytes: Vec<u8> = rep_bytes
        .into_iter()
        .map(|b| b.expect("every byte equivalence class has at least one byte"))
        .collect();

    if dfa.is_dead_state(start_sid) {
        return Ok(ModeDfa {
            classes,
            class_count,
            start: 0,
            dead: 0,
            transitions: vec![0; class_count_usize],
            accept: vec![0],
        });
    }

    let mut diags = Diagnostics::new();
    let mut reported_ambiguities: FxHashSet<(TermId, TermId)> = FxHashSet::default();

    // Logical state 0 is always the dead state.
    let mut accept = vec![0u16, 0u16];
    let mut transitions = vec![0u32; 2 * class_count_usize];
    let mut state_map: FxHashMap<StateID, u32> = FxHashMap::default();
    let mut queue = VecDeque::new();

    let start_logical = 1u32;
    state_map.insert(start_sid, start_logical);
    queue.push_back((start_sid, start_logical));

    while let Some((sid, logical)) = queue.pop_front() {
        let eoi = dfa.next_eoi_state(sid);
        if dfa.is_match_state(eoi)
            && let Some(acc) = resolve_accept(dfa, eoi, hir, &mut reported_ambiguities, &mut diags)
        {
            accept[logical as usize] = acc;
        }

        let row_offset = logical as usize * class_count_usize;
        for (cls, &rep) in rep_bytes.iter().enumerate() {
            let next_sid = dfa.next_state(sid, rep);
            if dfa.is_quit_state(next_sid) {
                diags.error(
                    "E_LEX_BUILD_FAILED",
                    format!(
                        "unexpected quit state encountered on byte 0x{rep:02x} while lowering DFA"
                    ),
                );
                return Err(diags);
            }

            let next_logical = if dfa.is_dead_state(next_sid) {
                0
            } else if let Some(&existing) = state_map.get(&next_sid) {
                existing
            } else {
                let new_id = u32::try_from(accept.len()).map_err(|_| {
                    let mut err_diags = Diagnostics::new();
                    err_diags.error(
                        "E_LEX_BUILD_FAILED",
                        "lexer DFA state count exceeded u32::MAX",
                    );
                    err_diags
                })?;
                state_map.insert(next_sid, new_id);
                accept.push(0);
                transitions.resize((new_id as usize + 1) * class_count_usize, 0);
                queue.push_back((next_sid, new_id));
                new_id
            };

            transitions[row_offset + cls] = next_logical;
        }
    }

    if diags.has_errors() {
        return Err(diags);
    }

    Ok(ModeDfa {
        classes,
        class_count,
        start: start_logical,
        dead: 0,
        transitions,
        accept,
    })
}

fn resolve_accept(
    dfa: &DFA<Vec<u32>>,
    eoi_state: StateID,
    hir: &Hir,
    reported_ambiguities: &mut FxHashSet<(TermId, TermId)>,
    diags: &mut Diagnostics,
) -> Option<u16> {
    let mut best_rank: Option<(u32, bool)> = None;
    let mut winners: Vec<TermId> = Vec::new();

    for i in 0..dfa.match_len(eoi_state) {
        let pid = dfa.match_pattern(eoi_state, i);
        let term_id = TermId::from_index(pid.as_usize());
        let term = &hir.terminals[term_id];
        let rank = (term.priority, matches!(term.kind, TerminalKind::Literal(_)));

        match best_rank {
            None => {
                best_rank = Some(rank);
                winners.push(term_id);
            }
            Some(current) if rank > current => {
                best_rank = Some(rank);
                winners.clear();
                winners.push(term_id);
            }
            Some(current) if rank == current => {
                if !winners.contains(&term_id) {
                    winners.push(term_id);
                }
            }
            Some(_) => {}
        }
    }

    if winners.len() == 1 {
        return Some((winners[0].0 as u16) + 1);
    }

    if winners.len() > 1 {
        let first = winners[0];
        for &other in &winners[1..] {
            let pair = if first <= other {
                (first, other)
            } else {
                (other, first)
            };
            if reported_ambiguities.insert(pair) {
                let a = &hir.terminals[pair.0];
                let b = &hir.terminals[pair.1];
                let kind_label = match a.kind {
                    TerminalKind::Literal(_) => "literal",
                    TerminalKind::Regex { .. } => "regex",
                };
                diags.push(
                    Diagnostic::error(
                        "E_LEX_AMBIGUOUS",
                        format!(
                            "ambiguous lexer terminals {} and {} match the same input \
                             with equal priority ({}) and {} kind",
                            term_label(a),
                            term_label(b),
                            a.priority,
                            kind_label
                        ),
                    )
                    .with_label(
                        a.span,
                        format!("first terminal {} defined here", term_label(a)),
                    )
                    .with_secondary(
                        b.span,
                        format!("conflicts with terminal {} defined here", term_label(b)),
                    ),
                );
            }
        }
    }

    None
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::arena::FileId;
    use crate::hir::TokenChannel;
    use crate::lex::compile_lex_plan;
    use crate::span::{SourceMap, Span};

    struct TestToken<'a> {
        id: TermId,
        name: &'a str,
        text: &'a str,
        channel: TokenChannel,
    }

    fn dummy_hir(source: &str) -> (Hir, FileId) {
        let mut files = SourceMap::new();
        let file = files.add_file("test.ehwaz", source);
        let hir = Hir::new("test", files);
        (hir, file)
    }

    fn push_lit(
        hir: &mut Hir,
        name: &str,
        lit: &str,
        priority: u32,
        channel: TokenChannel,
        span: Span,
    ) -> TermId {
        hir.terminals.alloc_with(|id| Terminal {
            id,
            name: name.to_string(),
            display: format!("'{lit}'"),
            kind: TerminalKind::Literal(lit.to_string()),
            priority,
            channel,
            anonymous: false,
            span,
        })
    }

    fn push_regex(
        hir: &mut Hir,
        name: &str,
        pattern: &str,
        flags: RegexFlags,
        priority: u32,
        channel: TokenChannel,
        span: Span,
    ) -> TermId {
        hir.terminals.alloc_with(|id| Terminal {
            id,
            name: name.to_string(),
            display: name.to_string(),
            kind: TerminalKind::Regex {
                pattern: pattern.to_string(),
                flags,
            },
            priority,
            channel,
            anonymous: false,
            span,
        })
    }

    /// Small local maximal-munch DFA scanner exercising `ModeDfa` directly.
    fn scan_all<'a>(plan: &'a LexPlan, input: &'a str) -> Result<Vec<TestToken<'a>>, usize> {
        let dfa = plan.default_mode();
        let bytes = input.as_bytes();
        let mut pos = 0usize;
        let mut out = Vec::new();

        while pos < bytes.len() {
            let mut state = dfa.start;
            let mut idx = pos;
            let mut best: Option<(u16, usize)> = None;

            while idx < bytes.len() && state != dfa.dead {
                let cls = dfa.classes[bytes[idx] as usize] as usize;
                state = dfa.transitions[state as usize * dfa.class_count as usize + cls];
                idx += 1;
                if state == dfa.dead {
                    break;
                }
                let acc = dfa.accept[state as usize];
                if acc != 0 {
                    best = Some((acc - 1, idx));
                }
            }

            let Some((term_idx, end)) = best else {
                return Err(pos);
            };
            let info = &plan.terminals[term_idx as usize];
            out.push(TestToken {
                id: info.id,
                name: &info.name,
                text: &input[pos..end],
                channel: info.channel,
            });
            pos = end;
        }

        Ok(out)
    }

    fn scan_non_skip<'a>(
        plan: &'a LexPlan,
        input: &'a str,
    ) -> Result<Vec<(&'a str, &'a str)>, usize> {
        Ok(scan_all(plan, input)?
            .into_iter()
            .filter(|tok| tok.channel != TokenChannel::Skip)
            .map(|tok| (tok.name, tok.text))
            .collect())
    }

    fn assert_mode_invariants(plan: &LexPlan) {
        assert_eq!(plan.modes.len(), 1);
        assert_eq!(plan.eof_kind as usize, plan.terminals.len());
        for (idx, info) in plan.terminals.iter().enumerate() {
            assert_eq!(info.id.index(), idx);
        }

        let dfa = plan.default_mode();
        assert_eq!(dfa.dead, 0);
        assert_eq!(dfa.accept[dfa.dead as usize], 0);
        assert!((1..=256).contains(&dfa.class_count));
        for &cls in &dfa.classes {
            assert!((cls as u16) < dfa.class_count);
        }

        let num_states = dfa.accept.len();
        assert_eq!(dfa.transitions.len(), num_states * dfa.class_count as usize);
        assert!((dfa.start as usize) < num_states);
        for cls in 0..dfa.class_count as usize {
            assert_eq!(dfa.transitions[cls], dfa.dead);
        }
        for &next in &dfa.transitions {
            assert!((next as usize) < num_states);
        }
        for &acc in &dfa.accept {
            if acc != 0 {
                assert!(((acc - 1) as usize) < plan.terminals.len());
            }
        }
    }

    #[test]
    fn empty_terminals_handled_gracefully() {
        let (hir, _) = dummy_hir("");
        let plan = compile_lex_plan(&hir).expect("empty terminals should compile");
        assert_mode_invariants(&plan);
        assert!(plan.terminals.is_empty());
        assert_eq!(plan.eof_kind, 0);
        assert_eq!(plan.default_mode().start, 0);
        assert!(scan_all(&plan, "").unwrap().is_empty());
        assert_eq!(scan_all(&plan, "a").err(), Some(0));
    }

    #[test]
    fn keyword_let_vs_ident_letter() {
        let (mut hir, file) = dummy_hir("");
        let let_id = push_lit(
            &mut hir,
            "KW_LET",
            "let",
            200,
            TokenChannel::Normal,
            Span::new(file, 0, 3),
        );
        let ident_id = push_regex(
            &mut hir,
            "IDENT",
            r"[a-zA-Z_][a-zA-Z0-9_]*",
            RegexFlags::default(),
            100,
            TokenChannel::Normal,
            Span::new(file, 4, 9),
        );
        push_regex(
            &mut hir,
            "WS",
            r"[ \t\r\n]+",
            RegexFlags::default(),
            100,
            TokenChannel::Skip,
            Span::new(file, 10, 12),
        );

        let plan = compile_lex_plan(&hir).expect("should compile");
        assert_mode_invariants(&plan);

        let tokens = scan_non_skip(&plan, "let letter let_1").expect("should scan");
        assert_eq!(
            tokens,
            vec![("KW_LET", "let"), ("IDENT", "letter"), ("IDENT", "let_1"),]
        );

        let all = scan_all(&plan, "let letter").expect("should scan all");
        assert_eq!(all[0].id, let_id);
        assert_eq!(all[2].id, ident_id);
    }

    #[test]
    fn maximal_munch_eq_eq_vs_eq() {
        let (mut hir, file) = dummy_hir("");
        push_lit(
            &mut hir,
            "EQ",
            "=",
            100,
            TokenChannel::Normal,
            Span::new(file, 0, 1),
        );
        push_lit(
            &mut hir,
            "EQEQ",
            "==",
            100,
            TokenChannel::Normal,
            Span::new(file, 2, 4),
        );

        let plan = compile_lex_plan(&hir).expect("should compile");
        assert_mode_invariants(&plan);
        assert_eq!(
            scan_non_skip(&plan, "===").expect("should scan"),
            vec![("EQEQ", "=="), ("EQ", "=")]
        );
        assert_eq!(
            scan_non_skip(&plan, "==").expect("should scan"),
            vec![("EQEQ", "==")]
        );
        assert_eq!(
            scan_non_skip(&plan, "=").expect("should scan"),
            vec![("EQ", "=")]
        );
    }

    #[test]
    fn unsigned_uint_and_minus_vs_json_signed_number() {
        // Unsigned UINT + "-" splits "2-3" into 3 tokens.
        let (mut hir_unsigned, file) = dummy_hir("");
        push_regex(
            &mut hir_unsigned,
            "UINT",
            r"[0-9]+",
            RegexFlags::default(),
            100,
            TokenChannel::Normal,
            Span::new(file, 0, 4),
        );
        push_lit(
            &mut hir_unsigned,
            "MINUS",
            "-",
            100,
            TokenChannel::Normal,
            Span::new(file, 5, 6),
        );

        let plan_unsigned = compile_lex_plan(&hir_unsigned).expect("should compile");
        assert_mode_invariants(&plan_unsigned);
        assert_eq!(
            scan_non_skip(&plan_unsigned, "2-3").expect("should scan"),
            vec![("UINT", "2"), ("MINUS", "-"), ("UINT", "3")]
        );

        // JSON signed NUMBER matches "-3" as a single token.
        let (mut hir_json, file) = dummy_hir("");
        push_regex(
            &mut hir_json,
            "NUMBER",
            r"-?(?:0|[1-9][0-9]*)(?:\.[0-9]+)?(?:[eE][+-]?[0-9]+)?",
            RegexFlags::default(),
            100,
            TokenChannel::Normal,
            Span::new(file, 0, 6),
        );

        let plan_json = compile_lex_plan(&hir_json).expect("should compile");
        assert_mode_invariants(&plan_json);
        assert_eq!(
            scan_non_skip(&plan_json, "-3").expect("should scan"),
            vec![("NUMBER", "-3")]
        );
        assert_eq!(
            scan_non_skip(&plan_json, "-12.5e+2").expect("should scan"),
            vec![("NUMBER", "-12.5e+2")]
        );
        assert_eq!(scan_non_skip(&plan_json, "-").err(), Some(0));
    }

    #[test]
    fn c_block_comments_do_not_eat_across_separators() {
        let (mut hir, file) = dummy_hir("");
        push_regex(
            &mut hir,
            "C_BLOCK",
            r"\/\*[^*]*(?:\*+[^*\/][^*]*)*\*+\/",
            RegexFlags::default(),
            100,
            TokenChannel::Trivia,
            Span::new(file, 0, 7),
        );
        push_regex(
            &mut hir,
            "IDENT",
            r"[a-z]+",
            RegexFlags::default(),
            100,
            TokenChannel::Normal,
            Span::new(file, 8, 13),
        );
        push_regex(
            &mut hir,
            "WS",
            r"[ \t\r\n]+",
            RegexFlags::default(),
            100,
            TokenChannel::Skip,
            Span::new(file, 14, 16),
        );

        let plan = compile_lex_plan(&hir).expect("should compile");
        assert_mode_invariants(&plan);

        let tokens = scan_non_skip(&plan, "/* a */ b /* c */").expect("should scan");
        assert_eq!(
            tokens,
            vec![
                ("C_BLOCK", "/* a */"),
                ("IDENT", "b"),
                ("C_BLOCK", "/* c */"),
            ]
        );

        let tricky = scan_non_skip(&plan, "/* a * b */ /**/ /*** x ***/").expect("should scan");
        assert_eq!(
            tricky,
            vec![
                ("C_BLOCK", "/* a * b */"),
                ("C_BLOCK", "/**/"),
                ("C_BLOCK", "/*** x ***/"),
            ]
        );
    }

    #[test]
    fn multibyte_utf8_and_non_ascii_matching() {
        let (mut hir, file) = dummy_hir("");
        push_lit(
            &mut hir,
            "ARROW",
            "→",
            200,
            TokenChannel::Normal,
            Span::new(file, 0, 3),
        );
        push_regex(
            &mut hir,
            "IDENT",
            r"[\p{L}_][\p{L}\p{N}_]*",
            RegexFlags::default(),
            100,
            TokenChannel::Normal,
            Span::new(file, 4, 9),
        );
        push_regex(
            &mut hir,
            "STR",
            r#""[^"\\]*""#,
            RegexFlags::default(),
            100,
            TokenChannel::Normal,
            Span::new(file, 10, 13),
        );
        push_regex(
            &mut hir,
            "WS",
            r"\s+",
            RegexFlags::default(),
            100,
            TokenChannel::Skip,
            Span::new(file, 14, 16),
        );

        let plan = compile_lex_plan(&hir).expect("should compile");
        assert_mode_invariants(&plan);

        let input = "αβγ → \"héllo 世界 🦀\" λ_1";
        let tokens = scan_non_skip(&plan, input).expect("should scan utf8");
        assert_eq!(
            tokens,
            vec![
                ("IDENT", "αβγ"),
                ("ARROW", "→"),
                ("STR", "\"héllo 世界 🦀\""),
                ("IDENT", "λ_1"),
            ]
        );
    }

    #[test]
    fn rejects_empty_match_terminals_with_span() {
        for (name, kind) in [
            (
                "STAR",
                TerminalKind::Regex {
                    pattern: "a*".to_string(),
                    flags: RegexFlags::default(),
                },
            ),
            (
                "OPT",
                TerminalKind::Regex {
                    pattern: "(foo)?".to_string(),
                    flags: RegexFlags::default(),
                },
            ),
            ("EMPTY_LIT", TerminalKind::Literal(String::new())),
        ] {
            let (mut hir, file) = dummy_hir("source");
            let bad_span = Span::new(file, 2, 5);
            push_lit(
                &mut hir,
                "OK",
                "ok",
                100,
                TokenChannel::Normal,
                Span::new(file, 0, 2),
            );
            hir.terminals.alloc_with(|id| Terminal {
                id,
                name: name.to_string(),
                display: name.to_string(),
                kind,
                priority: 100,
                channel: TokenChannel::Normal,
                anonymous: false,
                span: bad_span,
            });

            let diags = compile_lex_plan(&hir).expect_err("nullable terminal must fail");
            assert!(diags.has_errors());
            let first = diags.errors().next().expect("diagnostic expected");
            assert_eq!(first.code, "E_LEX_EMPTY_MATCH");
            assert!(first.labels.iter().any(|l| l.span == bad_span));
        }
    }

    #[test]
    fn rejects_word_boundary_but_allows_escaped_backslash_b() {
        for pat in [r"\blet\b", r"\Bfoo", r"\b{start}x", r"(?-u:\bfoo)"] {
            let (mut hir, file) = dummy_hir("wb");
            let span = Span::new(file, 1, 2);
            push_regex(
                &mut hir,
                "WB",
                pat,
                RegexFlags::default(),
                100,
                TokenChannel::Normal,
                span,
            );
            let diags = compile_lex_plan(&hir).expect_err("word boundary must fail");
            let err = diags.errors().next().expect("diagnostic expected");
            assert_eq!(err.code, "E_LEX_WORD_BOUNDARY");
            assert!(err.labels.iter().any(|l| l.span == span));
        }

        // Escaped `\\b` and `\\B` represent literal backslash + b/B and must succeed.
        let (mut hir, file) = dummy_hir("escaped");
        push_regex(
            &mut hir,
            "ESC_B_LOWER",
            r"\\b",
            RegexFlags::default(),
            100,
            TokenChannel::Normal,
            Span::new(file, 0, 3),
        );
        push_regex(
            &mut hir,
            "ESC_B_UPPER",
            r"\\B",
            RegexFlags::default(),
            100,
            TokenChannel::Normal,
            Span::new(file, 4, 7),
        );
        let plan = compile_lex_plan(&hir).expect("escaped \\\\b/\\\\B should compile");
        assert_mode_invariants(&plan);
        assert_eq!(
            scan_non_skip(&plan, r"\b\B").expect("should scan"),
            vec![("ESC_B_LOWER", r"\b"), ("ESC_B_UPPER", r"\B")]
        );
    }

    #[test]
    fn invalid_regex_reports_exact_terminal_span() {
        let (mut hir, file) = dummy_hir("abc [unclosed xyz");
        push_lit(
            &mut hir,
            "GOOD",
            "abc",
            100,
            TokenChannel::Normal,
            Span::new(file, 0, 3),
        );
        let bad_span = Span::new(file, 4, 13);
        push_regex(
            &mut hir,
            "BAD_RE",
            "[unclosed",
            RegexFlags::default(),
            100,
            TokenChannel::Normal,
            bad_span,
        );

        let diags = compile_lex_plan(&hir).expect_err("bad regex must fail");
        let err = diags.errors().next().expect("diagnostic expected");
        assert_eq!(err.code, "E_LEX_INVALID_REGEX");
        assert!(err.message.contains("BAD_RE"));
        assert!(err.labels.iter().any(|l| l.span == bad_span));
    }

    #[test]
    fn priority_and_tie_breaking_rules() {
        // Equal priority: Literal beats Regex with no ambiguity error.
        let (mut hir_lit_wins, file) = dummy_hir("");
        push_lit(
            &mut hir_lit_wins,
            "KW_LET",
            "let",
            100,
            TokenChannel::Normal,
            Span::new(file, 0, 3),
        );
        push_regex(
            &mut hir_lit_wins,
            "IDENT",
            "[a-z]+",
            RegexFlags::default(),
            100,
            TokenChannel::Normal,
            Span::new(file, 4, 9),
        );
        let plan = compile_lex_plan(&hir_lit_wins).expect("literal beats regex on tie");
        assert_eq!(
            scan_non_skip(&plan, "let").expect("scan"),
            vec![("KW_LET", "let")]
        );
        assert_eq!(
            scan_non_skip(&plan, "letter").expect("scan"),
            vec![("IDENT", "letter")]
        );

        // Equal priority & equal kind (two Regexes): E_LEX_AMBIGUOUS naming both + both spans.
        let (mut hir_ambig, file) = dummy_hir("let|for vs [a-z]+");
        let span_a = Span::new(file, 0, 7);
        let span_b = Span::new(file, 11, 17);
        push_regex(
            &mut hir_ambig,
            "KW_PAT",
            "let|for",
            RegexFlags::default(),
            100,
            TokenChannel::Normal,
            span_a,
        );
        push_regex(
            &mut hir_ambig,
            "IDENT",
            "[a-z]+",
            RegexFlags::default(),
            100,
            TokenChannel::Normal,
            span_b,
        );
        let diags = compile_lex_plan(&hir_ambig).expect_err("equal-priority regex tie must fail");
        let err = diags
            .errors()
            .find(|d| d.code == "E_LEX_AMBIGUOUS")
            .expect("E_LEX_AMBIGUOUS expected");
        assert!(err.message.contains("KW_PAT"));
        assert!(err.message.contains("IDENT"));
        assert!(err.labels.iter().any(|l| l.span == span_a));
        assert!(err.labels.iter().any(|l| l.span == span_b));

        // Higher-priority winner suppresses lower-priority ambiguity in shared state.
        let (mut hir_masked, file) = dummy_hir("");
        push_lit(
            &mut hir_masked,
            "KW_LET",
            "let",
            200,
            TokenChannel::Normal,
            Span::new(file, 0, 3),
        );
        push_regex(
            &mut hir_masked,
            "ALT_LET",
            "let",
            RegexFlags::default(),
            100,
            TokenChannel::Normal,
            Span::new(file, 4, 7),
        );
        push_regex(
            &mut hir_masked,
            "IDENT",
            "[a-z]+",
            RegexFlags::default(),
            100,
            TokenChannel::Normal,
            Span::new(file, 8, 13),
        );
        let plan_masked = compile_lex_plan(&hir_masked)
            .expect("higher priority masks tie among lower-priority terminals");
        assert_eq!(
            scan_non_skip(&plan_masked, "let").expect("scan"),
            vec![("KW_LET", "let")]
        );
        assert_eq!(
            scan_non_skip(&plan_masked, "letter").expect("scan"),
            vec![("IDENT", "letter")]
        );
    }

    #[test]
    fn per_terminal_regex_flags_are_isolated() {
        let (mut hir, file) = dummy_hir("");
        push_regex(
            &mut hir,
            "SELECT_CI",
            "select",
            RegexFlags {
                case_insensitive: true,
                ..RegexFlags::default()
            },
            200,
            TokenChannel::Normal,
            Span::new(file, 0, 6),
        );
        push_regex(
            &mut hir,
            "DOT_ALL_BLOCK",
            "<%.*%>",
            RegexFlags {
                dot_all: true,
                ..RegexFlags::default()
            },
            150,
            TokenChannel::Normal,
            Span::new(file, 7, 13),
        );
        push_regex(
            &mut hir,
            "EXTENDED_NUM",
            "0x [0-9a-fA-F]+ # trailing comment without newline",
            RegexFlags {
                ignore_whitespace: true,
                ..RegexFlags::default()
            },
            120,
            TokenChannel::Normal,
            Span::new(file, 14, 26),
        );
        push_regex(
            &mut hir,
            "LOWER_IDENT",
            "[a-z]+",
            RegexFlags {
                case_insensitive: false,
                ..RegexFlags::default()
            },
            100,
            TokenChannel::Normal,
            Span::new(file, 27, 33),
        );
        push_regex(
            &mut hir,
            "WS",
            r"[ \t\r\n]+",
            RegexFlags::default(),
            100,
            TokenChannel::Skip,
            Span::new(file, 34, 36),
        );

        let plan = compile_lex_plan(&hir).expect("flagged regexes should compile");
        assert_mode_invariants(&plan);

        let tokens = scan_non_skip(&plan, "SeLeCt <%a\nb%> 0xDEADbeef foo").expect("should scan");
        assert_eq!(
            tokens,
            vec![
                ("SELECT_CI", "SeLeCt"),
                ("DOT_ALL_BLOCK", "<%a\nb%>"),
                ("EXTENDED_NUM", "0xDEADbeef"),
                ("LOWER_IDENT", "foo"),
            ]
        );
        // Case-insensitivity must not leak from SELECT_CI into LOWER_IDENT.
        assert_eq!(scan_non_skip(&plan, "FOO").err(), Some(0));
    }

    #[test]
    fn literal_escaping_and_unsatisfiable_pattern_do_not_panic() {
        let (mut hir, file) = dummy_hir("");
        push_lit(
            &mut hir,
            "META",
            ".*+?[](){}|^$\\",
            100,
            TokenChannel::Normal,
            Span::new(file, 0, 14),
        );
        push_regex(
            &mut hir,
            "NEVER",
            r"[^\s\S]",
            RegexFlags::default(),
            100,
            TokenChannel::Normal,
            Span::new(file, 15, 22),
        );

        let plan = compile_lex_plan(&hir).expect("should compile");
        assert_mode_invariants(&plan);
        assert_eq!(
            scan_non_skip(&plan, ".*+?[](){}|^$\\").expect("scan"),
            vec![("META", ".*+?[](){}|^$\\")]
        );
    }

    #[test]
    fn duplicate_equal_priority_literals_emit_ambiguous() {
        let (mut hir, file) = dummy_hir("let vs let");
        let span_a = Span::new(file, 0, 3);
        let span_b = Span::new(file, 7, 10);
        push_lit(&mut hir, "KW_A", "let", 100, TokenChannel::Normal, span_a);
        push_lit(&mut hir, "KW_B", "let", 100, TokenChannel::Normal, span_b);

        let diags =
            compile_lex_plan(&hir).expect_err("duplicate equal-priority literals must fail");
        let err = diags
            .errors()
            .find(|d| d.code == "E_LEX_AMBIGUOUS")
            .expect("E_LEX_AMBIGUOUS expected");
        assert!(err.message.contains("KW_A"));
        assert!(err.message.contains("KW_B"));
        assert!(err.labels.iter().any(|l| l.span == span_a));
        assert!(err.labels.iter().any(|l| l.span == span_b));
    }

    #[test]
    fn unicode_flag_false_restricts_word_class_to_ascii() {
        let (mut hir, file) = dummy_hir("");
        push_regex(
            &mut hir,
            "ASCII_WORD",
            r"\w+",
            RegexFlags {
                unicode: false,
                ..RegexFlags::default()
            },
            100,
            TokenChannel::Normal,
            Span::new(file, 0, 3),
        );
        let plan = compile_lex_plan(&hir).expect("(?-u:\\w+) should compile");
        assert_mode_invariants(&plan);
        assert_eq!(
            scan_non_skip(&plan, "abc_123").expect("ascii word"),
            vec![("ASCII_WORD", "abc_123")]
        );
        assert_eq!(scan_non_skip(&plan, "αβγ").err(), Some(0));
    }

    #[test]
    fn unsatisfiable_only_grammar_produces_valid_non_matching_dfa() {
        let (mut hir, file) = dummy_hir("");
        push_regex(
            &mut hir,
            "NEVER",
            r"[^\s\S]",
            RegexFlags::default(),
            100,
            TokenChannel::Normal,
            Span::new(file, 0, 7),
        );
        let plan = compile_lex_plan(&hir).expect("unsatisfiable-only grammar should compile");
        assert_mode_invariants(&plan);
        assert!(plan.default_mode().accept.iter().all(|&a| a == 0));
        assert!(scan_all(&plan, "").unwrap().is_empty());
        assert_eq!(scan_all(&plan, "a").err(), Some(0));
    }
}
