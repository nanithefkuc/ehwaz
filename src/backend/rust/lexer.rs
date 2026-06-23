use crate::canonical::ir::{Dfa, IrDocument};
use std::collections::{BTreeMap, BTreeSet};

use super::generate::format_rust_source;

/// Region markers for the Rust lexer section.
pub const LEXER_REGION_START: &str = "// <ehwaz:region lexer:start>";
pub const LEXER_REGION_END: &str = "// <ehwaz:region lexer:end>";

/// Heuristic pre-size for the token vector, emitted into generated parsers.
///
/// Most tokens are >= 4 bytes (whitespace-heavy inputs over-allocate slightly,
/// which is fine). The result is capped at `MAX_TOKEN_CAPACITY` (emitted into
/// the generated parser) to avoid pathological memory use for grammars with
/// very long tokens (e.g. minified JS).
const TOKEN_CAPACITY_HELPER: &str = "\
const MAX_TOKEN_CAPACITY: usize = 32768;\n\
fn token_capacity(input_len: usize) -> usize {\n\
    (input_len / 4).min(MAX_TOKEN_CAPACITY)\n\
}\n";

/// Generate the Rust lexer section: DFA structs, match_dfa, TermSpec, Lexer.
pub fn generate_lexer_section(ir: &IrDocument, terminal_map: &BTreeMap<String, String>) -> String {
    let mut dfa_tables = String::new();
    let mut specs = String::new();
    let skip_ids: BTreeSet<&str> = ir.lexicon.skip.iter().map(|id| id.as_str()).collect();
    let has_combined = ir.lexicon.combined_dfa.is_some();

    for (index, terminal) in ir.lexicon.terminals.iter().enumerate() {
        let kind = terminal_map
            .get(&terminal.id)
            .expect("missing token kind mapping");

        match terminal.kind.as_str() {
            "literal" => {
                let value = terminal.value.as_deref().unwrap_or_default();
                specs.push_str(&format!(
                    "        specs.push(TermSpec::literal(TokenKind::{kind}, {value:?}, {}, {}, {}));\n",
                    terminal.priority,
                    index,
                    terminal.skip || skip_ids.contains(terminal.id.as_str())
                ));
            }
            "regex" => {
                if has_combined {
                    // Regex terminals are handled by the combined DFA; skip
                    // per-terminal DFA specs.
                    continue;
                }
                let dfa_var = format!("DFA_{}", terminal.id.replace([':', '.'], "_"));
                if let Some(dfa) = &terminal.dfa {
                    dfa_tables.push_str(&render_static_dfa(&dfa_var, dfa));
                    dfa_tables.push('\n');
                    specs.push_str(&format!(
                        "        specs.push(TermSpec::regex(TokenKind::{kind}, &{dfa_var}, {}, {}, {}));\n",
                        terminal.priority,
                        index,
                        terminal.skip || skip_ids.contains(terminal.id.as_str())
                    ));
                } else {
                    // Fallback for regex terminals without a pre-compiled DFA.
                    specs.push_str(&format!(
                        "        specs.push(TermSpec::regex(TokenKind::{kind}, &DFA_FALLBACK, {}, {}, {}));\n",
                        terminal.priority,
                        index,
                        terminal.skip || skip_ids.contains(terminal.id.as_str())
                    ));
                }
            }
            _ => {}
        }
    }

    // Emit combined DFA data and match function when available.
    let combined_dfa_data = if let Some(ref combined) = ir.lexicon.combined_dfa {
        let terminal_map_data = render_u32_array(&ir.lexicon.combined_dfa_terminal_map);

        format!(
            "#[derive(Debug, Clone, Copy)]\n\
             struct CombinedDfa {{\n\
                 start_state: u32,\n\
                 dead_state: u32,\n\
                 class_count: u32,\n\
                 byte_classes: &'static [u8],\n\
                 transitions: &'static [u32],\n\
                 accept_patterns: &'static [u32],\n\
                 state_accept_offsets: &'static [u32],\n\
             }}\n\n\
             static COMBINED_DFA: CombinedDfa = CombinedDfa {{\n\
                 start_state: {start},\n\
                 dead_state: {dead},\n\
                 class_count: {cc},\n\
                 byte_classes: &{bc},\n\
                 transitions: &{trans},\n\
                 accept_patterns: &{ap},\n\
                 state_accept_offsets: &{sao},\n\
             }};\n\n\
             static COMBINED_DFA_TERMINAL_MAP: &[u32] = &{tmap};\n\n\
             struct RegexSpec {{\n\
                 kind: TokenKind,\n\
                 priority: u32,\n\
                 order: usize,\n\
                 skip: bool,\n\
             }}\n\n\
             static REGEX_SPECS: &[RegexSpec] = &[{regex_specs_static_entries}];\n\n\
             fn match_combined_dfa(input: &[u8], offset: usize) -> Option<(usize, &'static [u32])> {{
                 let dfa = &COMBINED_DFA;\n\
                 let mut state = dfa.start_state;\n\
                 let mut last_match: Option<(usize, &'static [u32])> = None;\n\
                 let class_count = dfa.class_count as usize;\n\
                 let lo = dfa.state_accept_offsets[state as usize] as usize;\n\
                 let hi = dfa.state_accept_offsets[state as usize + 1] as usize;\n\
                 if lo < hi {{\n\
                     last_match = Some((0, &dfa.accept_patterns[lo..hi]));\n\
                 }}\n\
                 let mut i = offset;\n\
                 while i < input.len() {{\n\
                     let byte = input[i];\n\
                     let cls = dfa.byte_classes[byte as usize] as usize;\n\
                     state = dfa.transitions[state as usize * class_count + cls];\n\
                     if state == dfa.dead_state {{\n\
                         break;\n\
                     }}\n\
                     let lo = dfa.state_accept_offsets[state as usize] as usize;\n\
                     let hi = dfa.state_accept_offsets[state as usize + 1] as usize;\n\
                     if lo < hi {{\n\
                         last_match = Some((i - offset + 1, &dfa.accept_patterns[lo..hi]));\n\
                     }}\n\
                     i += 1;\n\
                 }}\n\
                 last_match\n\
             }}\n\n",
            start = combined.start_state,
            dead = combined.dead_state,
            cc = combined.class_count,
            bc = render_u8_array(&combined.byte_classes),
            trans = render_u32_array(&combined.transitions),
            ap = render_u32_array(&combined.accept_patterns),
            sao = render_u32_array(&combined.state_accept_offsets),
            tmap = terminal_map_data,
            regex_specs_static_entries = {
                let mut entries = String::new();
                let mut first = true;
                for (term_idx, t) in ir.lexicon.terminals.iter().enumerate() {
                    if t.kind == "regex" {
                        if !first {
                            entries.push_str(", ");
                        }
                        first = false;
                        let kind = terminal_map.get(&t.id).unwrap();
                        let skip = t.skip || skip_ids.contains(t.id.as_str());
                        entries.push_str(&format!(
                            "RegexSpec {{ kind: TokenKind::{kind}, priority: {}, order: {term_idx}, skip: {skip} }}",
                            t.priority
                        ));
                    }
                }
                entries
            },
        )
    } else {
        String::new()
    };

    // Build the tokenize loop body: either combined DFA + literals, or
    // per-terminal specs loop.
    let tokenize_body = if has_combined {
        format!(
            "let input = self.input.as_bytes();\n\
             while pos < input.len() {{\n\
                 let mut best_len = 0usize;\n\
                 let mut best_priority = 0u32;\n\
                 let mut best_order = None;\n\
                 let mut best_kind = TokenKind::Eof;\n\
                 let mut best_skip = false;\n\
                 // Try literal terminals.\n\
                 for spec in &self.specs {{\n\
                     if let MatchKind::Literal(value) = &spec.matcher {{\n\
                         if input[pos..].starts_with(value.as_bytes()) {{\n\
                             let len = value.len();\n\
                             let better = len > best_len\n\
                                 || (len == best_len && spec.priority > best_priority)\n\
                                 || (len == best_len && spec.priority == best_priority && best_order.map_or(true, |o| spec.order < o));\n\
                             if better {{\n\
                                 best_len = len;\n\
                                 best_priority = spec.priority;\n\
                                 best_order = Some(spec.order);\n\
                                 best_kind = spec.kind;\n\
                                 best_skip = spec.skip;\n\
                             }}\n\
                         }}\n\
                     }}\n\
                 }}\n\
                 // Try combined DFA for all regex terminals at once.\n\
                 if let Some((len, pattern_ids)) = match_combined_dfa(input, pos) {{\n\
                     if len > 0 {{\n\
                         for &pattern_idx in pattern_ids {{\n\
                             let term_idx = COMBINED_DFA_TERMINAL_MAP[pattern_idx as usize] as usize;\n\
                             let spec = &REGEX_SPECS[term_idx];\n\
                             let better = len > best_len\n\
                                 || (len == best_len && spec.priority > best_priority)\n\
                                 || (len == best_len && spec.priority == best_priority && best_order.map_or(true, |o| spec.order < o));\n\
                             if better {{\n\
                                 best_len = len;\n\
                                 best_priority = spec.priority;\n\
                                 best_order = Some(spec.order);\n\
                                 best_kind = spec.kind;\n\
                                 best_skip = spec.skip;\n\
                             }}\n\
                         }}\n\
                     }}\n\
                 }}\n\
                 if best_len == 0 {{\n\
                     return Err(ParseError::new(\n\
                         format!(\"unexpected character '{{}}'\", self.input[pos..].chars().next().unwrap_or('\\0')),\n\
                         pos,\n\
                         pos + 1,\n\
                     ));\n\
                 }}\n\
                 let text = &self.input[pos..pos + best_len];\n\
                 let token = Token {{\n\
                     kind: best_kind,\n\
                     text,\n\
                     span: Span {{ start: pos, end: pos + best_len }},\n\
                 }};\n\
                 if !best_skip {{\n\
                     tokens.push(token);\n\
                 }}\n\
                 pos += best_len;\n\
             }}",
        )
    } else {
        // Original per-terminal loop.
        format!(
            "let input = self.input.as_bytes();\n\
             while pos < input.len() {{\n\
                 let mut best_len = 0usize;\n\
                 let mut best_priority = 0u32;\n\
                 let mut best_order = None;\n\
                 let mut best_kind = TokenKind::Eof;\n\
                 let mut best_skip = false;\n\
                 for spec in &self.specs {{\n\
                     let matched = match &spec.matcher {{\n\
                         MatchKind::Literal(value) => {{\n\
                             if input[pos..].starts_with(value.as_bytes()) {{\n\
                                 Some(value.len())\n\
                             }} else {{\n\
                                 None\n\
                             }}\n\
                         }}\n\
                         MatchKind::Dfa(dfa) => match_dfa(dfa, input, pos),\n\
                     }};\n\
                     if let Some(len) = matched {{\n\
                         if len == 0 {{\n\
                             continue;\n\
                         }}\n\
                         let better = len > best_len\n\
                             || (len == best_len && spec.priority > best_priority)\n\
                             || (len == best_len && spec.priority == best_priority && best_order.map_or(true, |o| spec.order < o));\n\
                         if better {{\n\
                             best_len = len;\n\
                             best_priority = spec.priority;\n\
                             best_order = Some(spec.order);\n\
                             best_kind = spec.kind;\n\
                             best_skip = spec.skip;\n\
                         }}\n\
                     }}\n\
                 }}\n\
                 if best_len == 0 {{\n\
                     return Err(ParseError::new(\n\
                         format!(\"unexpected character '{{}}'\", self.input[pos..].chars().next().unwrap_or('\\0')),\n\
                         pos,\n\
                         pos + 1,\n\
                     ));\n\
                 }}\n\
                 let text = &self.input[pos..pos + best_len];\n\
                 let token = Token {{\n\
                     kind: best_kind,\n\
                     text,\n\
                     span: Span {{ start: pos, end: pos + best_len }},\n\
                 }};\n\
                 if !best_skip {{\n\
                     tokens.push(token);\n\
                 }}\n\
                 pos += best_len;\n\
             }}"
        )
    };

    let token_capacity_helper = TOKEN_CAPACITY_HELPER;

    let source = format!(
        "{token_capacity_helper}\n\
         #[derive(Debug, Clone, Copy)]\n\
         struct Dfa {{\n\
             start_state: u32,\n\
             dead_state: u32,\n\
             class_count: u32,\n\
             byte_classes: &'static [u8],\n\
             transitions: &'static [u32],\n\
             accept_states: &'static [u32],\n\
             accept_table: &'static [u8],\n\
         }}\n\n\
         static DFA_FALLBACK: Dfa = Dfa {{\n\
             start_state: 0,\n\
             dead_state: 0,\n\
             class_count: 0,\n\
             byte_classes: &[],\n\
             transitions: &[],\n\
             accept_states: &[],\n\
             accept_table: &[],\n\
         }};\n\n\
         fn match_dfa(dfa: &Dfa, input: &[u8], offset: usize) -> Option<usize> {{\n\
             let mut state = dfa.start_state;\n\
             let mut last_match: Option<usize> = if dfa.accept_table[state as usize] != 0 {{\n\
                 Some(0)\n\
             }} else {{\n\
                 None\n\
             }};\n\
             let class_count = dfa.class_count as usize;\n\
             let mut i = offset;\n\
             while i < input.len() {{\n\
                 let byte = input[i];\n\
                 let cls = dfa.byte_classes[byte as usize] as usize;\n\
                 state = dfa.transitions[state as usize * class_count + cls];\n\
                 if state == dfa.dead_state {{\n\
                     break;\n\
                 }}\n\
                 if dfa.accept_table[state as usize] != 0 {{\n\
                     last_match = Some(i - offset + 1);\n\
                 }}\n\
                 i += 1;\n\
             }}\n\
             last_match\n\
         }}\n\n\
         {dfa_tables}\
         {combined_dfa_data}\
         #[derive(Debug)]\n\
         enum MatchKind {{\n\
             Literal(&'static str),\n\
             Dfa(&'static Dfa),\n\
         }}\n\n\
         #[derive(Debug)]\n\
         struct TermSpec {{\n\
             kind: TokenKind,\n\
             matcher: MatchKind,\n\
             priority: u32,\n\
             order: usize,\n\
             skip: bool,\n\
         }}\n\n\
         impl TermSpec {{\n\
             fn literal(kind: TokenKind, value: &'static str, priority: u32, order: usize, skip: bool) -> Self {{\n\
                 Self {{\n\
                     kind,\n\
                     matcher: MatchKind::Literal(value),\n\
                     priority,\n\
                     order,\n\
                     skip,\n\
                 }}\n\
             }}\n\n\
             fn regex(kind: TokenKind, dfa: &'static Dfa, priority: u32, order: usize, skip: bool) -> Self {{\n\
                 Self {{\n\
                     kind,\n\
                     matcher: MatchKind::Dfa(dfa),\n\
                     priority,\n\
                     order,\n\
                     skip,\n\
                 }}\n\
             }}\n\
         }}\n\n\
         #[derive(Debug)]\n\
         pub struct Lexer<'a> {{\n\
             input: &'a str,\n\
             specs: Vec<TermSpec>,\n\
         }}\n\n\
         impl<'a> Lexer<'a> {{\n\
             pub fn new(input: &'a str) -> Self {{\n\
                 let mut specs = Vec::new();\n\
         {specs}\
                Self {{ input, specs }}\n\
             }}\n\n\
             pub fn tokenize(&self) -> ParseResult<Vec<Token<'a>>> {{\n\
                 let mut tokens = Vec::with_capacity(token_capacity(self.input.len()));\n\
                 let mut pos = 0usize;\n\
                 {tokenize_body}\n\
                 tokens.push(Token {{\n\
                     kind: TokenKind::Eof,\n\
                     text: \"\",\n\
                     span: Span {{\n\
                         start: self.input.len(),\n\
                         end: self.input.len(),\n\
                     }},\n\
                 }});\n\
                 Ok(tokens)\n\
             }}\n\
         }}"
    );

    format_rust_source(&source)
}

fn render_static_dfa(var_name: &str, dfa: &Dfa) -> String {
    format!(
        "static {var_name}: Dfa = Dfa {{\n\
         start_state: {},\n\
         dead_state: {},\n\
         class_count: {},\n\
         byte_classes: &{},\n\
         transitions: &{},\n\
         accept_states: &{},\n\
         accept_table: &{},\n\
         }};",
        dfa.start_state,
        dfa.dead_state,
        dfa.class_count,
        render_u8_array(&dfa.byte_classes),
        render_u32_array(&dfa.transitions),
        render_u32_array(&dfa.accept_states),
        render_u8_array(&dfa.accept_table),
    )
}

fn render_u8_array(values: &[u8]) -> String {
    if values.is_empty() {
        return "[]".to_string();
    }
    let items: Vec<String> = values.iter().map(|v| v.to_string()).collect();
    format!("[{}]", items.join(", "))
}

/// Render a `&[u32]` as a Rust `[u32; N]` expression.
fn render_u32_array(values: &[u32]) -> String {
    if values.is_empty() {
        return "[]".to_string();
    }
    let items: Vec<String> = values.iter().map(|v| v.to_string()).collect();
    format!("[{}]", items.join(", "))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::backend::rust::token::build_terminal_map;
    use crate::canonical::ir::{Dfa, IrDocument, TerminalDef};

    fn make_terminal(id: &str, name: Option<&str>, kind: &str, value: Option<&str>) -> TerminalDef {
        TerminalDef {
            id: id.to_string(),
            uid: None,
            name: name.map(|s| s.to_string()),
            kind: kind.to_string(),
            value: value.map(|s| s.to_string()),
            pattern: None,
            regex_dialect: None,
            flags: Vec::new(),
            priority: 0,
            skip: false,
            anonymous: false,
            trivia: false,
            dfa: None,
            fingerprint: String::new(),
        }
    }

    fn make_ir_with_terminals(terminals: Vec<TerminalDef>) -> IrDocument {
        let mut ir = IrDocument::new("Test");
        ir.lexicon.terminals = terminals;
        ir
    }

    #[test]
    fn render_u8_array_handles_empty() {
        assert_eq!(render_u8_array(&[]), "[]");
    }

    #[test]
    fn render_u8_array_handles_single_value() {
        assert_eq!(render_u8_array(&[42]), "[42]");
    }

    #[test]
    fn render_u8_array_handles_multiple_values() {
        assert_eq!(render_u8_array(&[1, 2, 3]), "[1, 2, 3]");
    }

    #[test]
    fn render_u32_array_handles_empty() {
        assert_eq!(render_u32_array(&[]), "[]");
    }

    #[test]
    fn render_u32_array_handles_single_value() {
        assert_eq!(render_u32_array(&[42]), "[42]");
    }

    #[test]
    fn render_u32_array_handles_multiple_values() {
        assert_eq!(render_u32_array(&[1, 2, 3]), "[1, 2, 3]");
    }

    #[test]
    fn render_static_dfa_includes_all_fields() {
        let dfa = Dfa {
            start_state: 0,
            dead_state: 99,
            class_count: 2,
            byte_classes: vec![0, 1],
            transitions: vec![0, 1],
            accept_states: vec![1],
            accept_table: vec![0, 1],
        };
        let result = render_static_dfa("DFA_TEST", &dfa);
        assert!(result.contains("static DFA_TEST: Dfa"));
        assert!(result.contains("start_state: 0"));
        assert!(result.contains("dead_state: 99"));
        assert!(result.contains("class_count: 2"));
        assert!(result.contains("byte_classes: &[0, 1]"));
        assert!(result.contains("transitions: &[0, 1]"));
        assert!(result.contains("accept_states: &[1]"));
        assert!(result.contains("accept_table: &[0, 1]"));
    }

    #[test]
    fn render_static_dfa_handles_empty_arrays() {
        let dfa = Dfa {
            start_state: 0,
            dead_state: 0,
            class_count: 0,
            byte_classes: vec![],
            transitions: vec![],
            accept_states: vec![],
            accept_table: vec![],
        };
        let result = render_static_dfa("DFA_EMPTY", &dfa);
        assert!(result.contains("byte_classes: &[]"));
        assert!(result.contains("transitions: &[]"));
        assert!(result.contains("accept_states: &[]"));
        assert!(result.contains("accept_table: &[]"));
    }

    #[test]
    fn generate_lexer_section_includes_core_types() {
        let terminals = vec![make_terminal(
            "term:Test.NUMBER",
            Some("NUMBER"),
            "regex",
            None,
        )];
        let ir = make_ir_with_terminals(terminals);
        let map = build_terminal_map(&ir);
        let section = generate_lexer_section(&ir, &map);

        assert!(section.contains("struct Dfa"));
        assert!(section.contains("static DFA_FALLBACK"));
        assert!(section.contains("fn match_dfa"));
        assert!(section.contains("enum MatchKind"));
        assert!(section.contains("struct TermSpec"));
        assert!(section.contains("pub struct Lexer"));
        assert!(section.contains("fn tokenize"));
    }

    #[test]
    fn generate_lexer_section_includes_literal_spec() {
        let terminals = vec![make_terminal(
            "term:Test.PLUS",
            Some("PLUS"),
            "literal",
            Some("+"),
        )];
        let ir = make_ir_with_terminals(terminals);
        let map = build_terminal_map(&ir);
        let section = generate_lexer_section(&ir, &map);

        assert!(section.contains("TermSpec::literal"));
        assert!(section.contains("TokenKind::Plus"));
        assert!(section.contains("\"+\""));
    }

    #[test]
    fn generate_lexer_section_includes_regex_spec_with_dfa() {
        let dfa = Dfa {
            start_state: 0,
            dead_state: 1,
            class_count: 2,
            byte_classes: vec![0, 1],
            transitions: vec![0, 1],
            accept_states: vec![0],
            accept_table: vec![1, 0],
        };
        let mut terminal = make_terminal("term:Test.NUMBER", Some("NUMBER"), "regex", None);
        terminal.dfa = Some(dfa);

        let ir = make_ir_with_terminals(vec![terminal]);
        let map = build_terminal_map(&ir);
        let section = generate_lexer_section(&ir, &map);

        assert!(section.contains("TermSpec::regex"));
        assert!(section.contains("DFA_term_Test_NUMBER"));
        assert!(section.contains("static DFA_term_Test_NUMBER: Dfa"));
    }

    #[test]
    fn generate_lexer_section_falls_back_when_dfa_missing() {
        let terminal = make_terminal("term:Test.NUMBER", Some("NUMBER"), "regex", None);
        let ir = make_ir_with_terminals(vec![terminal]);
        let map = build_terminal_map(&ir);
        let section = generate_lexer_section(&ir, &map);

        assert!(section.contains("TermSpec::regex"));
        assert!(section.contains("DFA_FALLBACK"));
    }

    #[test]
    fn generate_lexer_section_marks_skip_terminals() {
        let mut terminal = make_terminal("term:Test.WS", Some("WS"), "regex", None);
        terminal.skip = true;
        let ir = make_ir_with_terminals(vec![terminal]);
        let map = build_terminal_map(&ir);
        let section = generate_lexer_section(&ir, &map);

        assert!(section.contains("true"));
    }

    #[test]
    fn generate_lexer_section_marks_skip_via_skip_list() {
        let terminal = make_terminal("term:Test.WS", Some("WS"), "regex", None);
        let mut ir = make_ir_with_terminals(vec![terminal]);
        ir.lexicon.skip.push("term:Test.WS".to_string());
        let map = build_terminal_map(&ir);
        let section = generate_lexer_section(&ir, &map);

        assert!(section.contains("true"));
    }

    #[test]
    fn generate_lexer_section_handles_empty_terminals() {
        let ir = IrDocument::new("Test");
        let map = build_terminal_map(&ir);
        let section = generate_lexer_section(&ir, &map);

        assert!(section.contains("pub struct Lexer"));
        assert!(section.contains("fn tokenize"));
    }

    #[test]
    fn generate_lexer_section_ignores_unknown_terminal_kinds() {
        let terminal = make_terminal("term:Test.X", Some("X"), "unknown_kind", None);
        let ir = make_ir_with_terminals(vec![terminal]);
        let map = build_terminal_map(&ir);
        let section = generate_lexer_section(&ir, &map);

        assert!(section.contains("pub struct Lexer"));
    }
}
