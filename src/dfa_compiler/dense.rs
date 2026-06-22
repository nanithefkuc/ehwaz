use crate::canonical::ir::{CombinedDfa, Dfa};
use regex::bytes::Regex;
use regex_automata::dfa::Automaton;
use regex_automata::dfa::dense;
use regex_automata::util::primitives::StateID;
use regex_automata::{Anchored, Input};
use std::collections::{BTreeMap, VecDeque};

/// Extract a `regex-automata` dense DFA into a portable dense-table IR form.
///
/// The returned `Dfa` uses logical state indices (not pre-multiplied state ids).
/// The dead state is always logical state 0.
///
/// `pattern` is the regex body and `flags` are the single-letter flags (e.g.
/// `"i"`, `"s"`) that were written after the closing `/`. They are used to
/// build an independent test regex that decides which extracted DFA states
/// correspond to a complete match ending at the current position.
pub fn extract_dfa(dfa: &dense::DFA<Vec<u32>>, pattern: &str, flags: &[String]) -> Dfa {
    // Discover all reachable states from the anchored start state.
    let start_sid = dfa
        .start_state_forward(&Input::new(b"").anchored(Anchored::Yes))
        .expect("anchored start state must exist");

    let mut sid_to_logical: BTreeMap<StateID, u32> = BTreeMap::new();
    let mut logical_to_sid: Vec<StateID> = Vec::new();
    let mut queue: VecDeque<StateID> = VecDeque::new();
    // parent[logical] = (parent_logical, incoming_byte) for the BFS tree.
    let mut parent: BTreeMap<u32, (u32, u8)> = BTreeMap::new();

    let dead_logical = 0u32;
    sid_to_logical.insert(StateID::ZERO, dead_logical);
    logical_to_sid.push(StateID::ZERO);

    if start_sid != StateID::ZERO {
        sid_to_logical.insert(start_sid, 1);
        logical_to_sid.push(start_sid);
        queue.push_back(start_sid);
    }

    // Read the DFA's byte class map directly. The map has length 256 and maps
    // each byte value to an equivalence class in 0..class_count.
    let raw_byte_classes = dfa.byte_classes();
    let byte_classes: Vec<u8> = (0..=255u8).map(|b| raw_byte_classes.get(b)).collect();
    let class_count = byte_classes
        .iter()
        .copied()
        .max()
        .map_or(1, |m| m as usize + 1);

    // Collect one representative byte per equivalence class so we can query the
    // DFA transition for the whole class with a single `next_state` call.
    let class_to_representative: Vec<u8> = raw_byte_classes
        .representatives(0..=255)
        .map(|unit| {
            unit.as_u8()
                .expect("byte class representative must be a byte")
        })
        .collect();

    let mut transitions: BTreeMap<u32, Vec<u32>> = BTreeMap::new();

    while let Some(sid) = queue.pop_front() {
        let logical = sid_to_logical[&sid];

        let mut state_transitions = vec![dead_logical; class_count];
        for (class, &byte) in class_to_representative.iter().enumerate() {
            let next_sid = dfa.next_state(sid, byte);
            let next_logical = if next_sid == StateID::ZERO {
                dead_logical
            } else if let Some(&existing) = sid_to_logical.get(&next_sid) {
                existing
            } else {
                let next = logical_to_sid.len() as u32;
                sid_to_logical.insert(next_sid, next);
                logical_to_sid.push(next_sid);
                parent.insert(next, (logical, byte));
                queue.push_back(next_sid);
                next
            };
            state_transitions[class] = next_logical;
        }

        transitions.insert(logical, state_transitions);
    }

    // Ensure the dead state is processed even if unreachable from start.
    transitions
        .entry(dead_logical)
        .or_insert_with(|| vec![dead_logical; class_count]);

    // Build the flattened transition table.
    let num_states = logical_to_sid.len();
    let mut flattened = Vec::with_capacity(num_states * class_count);
    for logical in 0..num_states as u32 {
        let state_transitions = transitions
            .get(&logical)
            .expect("every logical state must have transition row");
        flattened.extend(state_transitions);
    }

    let accept_states = compute_accept_states(num_states, &parent, pattern, flags);

    // Pre-compute a boolean accept table for O(1) lookup in the hot loop.
    let mut accept_table = vec![0u8; num_states];
    for &accept_state in &accept_states {
        accept_table[accept_state as usize] = 1;
    }

    Dfa {
        start_state: sid_to_logical[&start_sid],
        dead_state: dead_logical,
        class_count: class_count as u32,
        byte_classes,
        transitions: flattened,
        accept_states,
        accept_table,
    }
}

/// Determine which logical states accept a match ending at the current position.
///
/// A state is accepting iff the shortest string that reaches it (the BFS path)
/// is matched in its entirety by the original regex. Because a DFA state is
/// either accepting or not, testing one representative string per state is
/// sufficient.
fn compute_accept_states(
    num_states: usize,
    parent: &BTreeMap<u32, (u32, u8)>,
    pattern: &str,
    flags: &[String],
) -> Vec<u32> {
    let test_regex = build_test_regex(pattern, flags);
    let mut accept_states = Vec::new();

    for logical in 0..num_states as u32 {
        let representative = reconstruct_representative(logical, parent);
        if test_regex.is_match(&representative) {
            accept_states.push(logical);
        }
    }

    accept_states
}

/// Build a regex that matches exactly one complete match of the terminal
/// pattern, anchored at both ends, with the same flags applied.
fn build_test_regex(pattern: &str, flags: &[String]) -> Regex {
    let flag_prefix = flags.join("");
    let anchored = if flag_prefix.is_empty() {
        format!("^(?:{})$", pattern)
    } else {
        format!("^(?{})(?:{})$", flag_prefix, pattern)
    };
    Regex::new(&anchored).expect("regex-automata already validated the pattern")
}

/// Reconstruct the shortest byte string that leads from the start state to
/// `logical` using the BFS parent map.
fn reconstruct_representative(logical: u32, parent: &BTreeMap<u32, (u32, u8)>) -> Vec<u8> {
    let mut bytes = Vec::new();
    let mut current = logical;
    while let Some(&(p, byte)) = parent.get(&current) {
        bytes.push(byte);
        current = p;
    }
    bytes.reverse();
    bytes
}

/// Extract a multi-pattern `regex-automata` dense DFA into a portable
/// `CombinedDfa` IR form.
///
/// Uses `Automaton::match_len` and `Automaton::match_pattern` to query which
/// pattern indices accept at each state, instead of the regex-based accept
/// detection used for single-pattern DFAs.
pub fn extract_combined_dfa(dfa: &dense::DFA<Vec<u32>>, pattern_count: u32) -> CombinedDfa {
    let start_sid = dfa
        .start_state_forward(&Input::new(b"").anchored(Anchored::Yes))
        .expect("anchored start state must exist");

    let mut sid_to_logical: BTreeMap<StateID, u32> = BTreeMap::new();
    let mut logical_to_sid: Vec<StateID> = Vec::new();
    let mut queue: VecDeque<StateID> = VecDeque::new();
    // parent[logical] = (parent_logical, incoming_byte) for the BFS tree.
    let mut parent: BTreeMap<u32, (u32, u8)> = BTreeMap::new();

    let dead_logical = 0u32;
    sid_to_logical.insert(StateID::ZERO, dead_logical);
    logical_to_sid.push(StateID::ZERO);

    if start_sid != StateID::ZERO {
        sid_to_logical.insert(start_sid, 1);
        logical_to_sid.push(start_sid);
        queue.push_back(start_sid);
    }

    let raw_byte_classes = dfa.byte_classes();
    let byte_classes: Vec<u8> = (0..=255u8).map(|b| raw_byte_classes.get(b)).collect();
    let class_count = byte_classes
        .iter()
        .copied()
        .max()
        .map_or(1, |m| m as usize + 1);

    let class_to_representative: Vec<u8> = raw_byte_classes
        .representatives(0..=255)
        .map(|unit| {
            unit.as_u8()
                .expect("byte class representative must be a byte")
        })
        .collect();

    let mut transitions: BTreeMap<u32, Vec<u32>> = BTreeMap::new();

    while let Some(sid) = queue.pop_front() {
        let logical = sid_to_logical[&sid];

        let mut state_transitions = vec![dead_logical; class_count];
        for (class, &byte) in class_to_representative.iter().enumerate() {
            let next_sid = dfa.next_state(sid, byte);
            let next_logical = if next_sid == StateID::ZERO {
                dead_logical
            } else if let Some(&existing) = sid_to_logical.get(&next_sid) {
                existing
            } else {
                let next = logical_to_sid.len() as u32;
                sid_to_logical.insert(next_sid, next);
                logical_to_sid.push(next_sid);
                parent.insert(next, (logical, byte));
                queue.push_back(next_sid);
                next
            };
            state_transitions[class] = next_logical;
        }

        transitions.insert(logical, state_transitions);
    }

    transitions
        .entry(dead_logical)
        .or_insert_with(|| vec![dead_logical; class_count]);

    let num_states = logical_to_sid.len();
    let mut flattened = Vec::with_capacity(num_states * class_count);
    for logical in 0..num_states as u32 {
        let state_transitions = transitions
            .get(&logical)
            .expect("every logical state must have transition row");
        flattened.extend(state_transitions);
    }

    // Build accept_patterns and state_accept_offsets.
    //
    // We use try_search_fwd on each state's representative string rather than
    // is_match_state because some patterns (e.g. string literals) only report
    // a match via an EOI transition. is_match_state on the EOI successor
    // state returns true even when that state is reachable via regular byte
    // transitions, causing false positives. try_search_fwd correctly handles
    // the EOI semantics.
    let mut accept_patterns: Vec<u32> = Vec::new();
    let mut state_accept_offsets: Vec<u32> = Vec::with_capacity(num_states + 1);

    for logical in 0..num_states as u32 {
        state_accept_offsets.push(accept_patterns.len() as u32);

        // Reconstruct the shortest string that reaches this state.
        let representative = reconstruct_representative(logical, &parent);
        if representative.is_empty() && logical != sid_to_logical[&start_sid] {
            continue;
        }

        // Use anchored search to determine which patterns match.
        // Only mark the state as accepting if the match consumes the
        // entire representative string.
        let input = Input::new(&representative).anchored(Anchored::Yes);
        if let Ok(Some(half_match)) = dfa.try_search_fwd(&input) {
            if half_match.offset() == representative.len() {
                accept_patterns.push(half_match.pattern().as_u32());
            }
        }
    }
    state_accept_offsets.push(accept_patterns.len() as u32);

    CombinedDfa {
        start_state: sid_to_logical[&start_sid],
        dead_state: dead_logical,
        class_count: class_count as u32,
        byte_classes,
        transitions: flattened,
        accept_patterns,
        state_accept_offsets,
        pattern_count,
    }
}

/// Simulate the dense DFA on a byte slice and return the end offset of the
/// longest match starting at offset 0, or `None` if no match starts there.
pub fn match_dfa(dfa: &Dfa, input: &[u8]) -> Option<usize> {
    let mut state = dfa.start_state;
    let mut last_match: Option<usize> = if dfa.accept_table[state as usize] != 0 {
        Some(0)
    } else {
        None
    };

    let class_count = dfa.class_count as usize;

    for (i, &byte) in input.iter().enumerate() {
        let cls = dfa.byte_classes[byte as usize] as usize;
        state = dfa.transitions[state as usize * class_count + cls];

        if state == dfa.dead_state {
            break;
        }

        if dfa.accept_table[state as usize] != 0 {
            last_match = Some(i + 1);
        }
    }

    last_match
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::dfa_compiler::compiler::compile_dfa;

    #[test]
    fn dense_matches_single_pattern() {
        let raw = compile_dfa(r"[0-9]+", &[]).unwrap();
        let dfa = extract_dfa(&raw, r"[0-9]+", &[]);

        let num_states = dfa.transitions.len() / dfa.class_count as usize;
        assert_eq!(
            dfa.class_count as usize,
            dfa.byte_classes.iter().copied().max().unwrap() as usize + 1
        );
        assert_eq!(dfa.transitions.len(), dfa.class_count as usize * num_states);

        assert_eq!(match_dfa(&dfa, b"123"), Some(3));
        assert_eq!(match_dfa(&dfa, b"123abc"), Some(3));
        assert_eq!(match_dfa(&dfa, b"abc"), None);
        assert_eq!(match_dfa(&dfa, b""), None);
    }

    #[test]
    fn dense_matches_identifier() {
        let raw = compile_dfa(r"[a-zA-Z_][a-zA-Z0-9_]*", &[]).unwrap();
        let dfa = extract_dfa(&raw, r"[a-zA-Z_][a-zA-Z0-9_]*", &[]);

        assert_eq!(match_dfa(&dfa, b"_x1"), Some(3));
        assert_eq!(match_dfa(&dfa, b"1abc"), None);
    }

    #[test]
    fn dense_matches_string_literal_regex() {
        let raw = compile_dfa(r#""(?:[^"\\]|\\.)*""#, &[]).unwrap();
        let dfa = extract_dfa(&raw, r#""(?:[^"\\]|\\.)*""#, &[]);

        assert_eq!(match_dfa(&dfa, br#""hello""#), Some(7));
        assert_eq!(match_dfa(&dfa, br#""hello\"world""#), Some(14));
        assert_eq!(match_dfa(&dfa, br#"noquote"#), None);
    }

    #[test]
    fn dense_honours_case_insensitive_flag() {
        let raw = compile_dfa(r"[a-z]+", &["i".to_string()]).unwrap();
        let dfa = extract_dfa(&raw, r"[a-z]+", &["i".to_string()]);

        assert_eq!(match_dfa(&dfa, b"ABC"), Some(3));
        assert_eq!(match_dfa(&dfa, b"abc"), Some(3));
    }

    #[test]
    fn dense_honours_dot_all_flag() {
        let raw = compile_dfa(r".", &["s".to_string()]).unwrap();
        let dfa = extract_dfa(&raw, r".", &["s".to_string()]);

        assert_eq!(match_dfa(&dfa, b"\n"), Some(1));
    }
}
