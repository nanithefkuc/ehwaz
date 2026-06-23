use crate::canonical::ir::{Dfa, IrDocument};
use std::collections::{BTreeMap, BTreeSet};

/// Region markers for the Kotlin lexer section.
pub const LEXER_REGION_START: &str = "// <ehwaz:region lexer:start>";
pub const LEXER_REGION_END: &str = "// <ehwaz:region lexer:end>";

/// Heuristic pre-size for the token list, emitted into generated parsers.
///
/// Most tokens are >= 4 bytes (whitespace-heavy inputs over-allocate slightly,
/// which is fine). The result is capped at `MAX_TOKEN_CAPACITY` (emitted into
/// the generated parser) to avoid pathological memory use for grammars with
/// very long tokens (e.g. minified JS).
const TOKEN_CAPACITY_HELPER: &str = "\
private const val MAX_TOKEN_CAPACITY: Int = 32768\n\
private fun tokenCapacity(inputLength: Int): Int =\n\
    (inputLength / 4).coerceAtMost(MAX_TOKEN_CAPACITY)\n";

/// Generate the Kotlin lexer section: DFA struct, `matchDfa()`, `TermSpec`, `Lexer` class.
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
                    "            specs.add(TermSpec.literal(TokenKind.{kind}, {value:?}, {priority}u, {index}, {skip}))\n",
                    priority = terminal.priority,
                    skip = terminal.skip || skip_ids.contains(terminal.id.as_str()),
                ));
            }
            "regex" => {
                if has_combined {
                    continue;
                }
                let dfa_var = format!("DFA_{}", terminal.id.replace([':', '.'], "_"));
                if let Some(dfa) = &terminal.dfa {
                    dfa_tables.push_str(&render_static_dfa(&dfa_var, dfa));
                    dfa_tables.push('\n');
                    specs.push_str(&format!(
                        "            specs.add(TermSpec.regex(TokenKind.{kind}, {dfa_var}, {priority}u, {index}, {skip}))\n",
                        priority = terminal.priority,
                        skip = terminal.skip || skip_ids.contains(terminal.id.as_str()),
                    ));
                } else {
                    specs.push_str(&format!(
                        "            specs.add(TermSpec.regex(TokenKind.{kind}, DFA_FALLBACK, {priority}u, {index}, {skip}))\n",
                        priority = terminal.priority,
                        skip = terminal.skip || skip_ids.contains(terminal.id.as_str()),
                    ));
                }
            }
            _ => {}
        }
    }

    // Emit combined DFA data and match function when available.
    let combined_dfa_data = if let Some(ref combined) = ir.lexicon.combined_dfa {
        let terminal_map_data = render_int_array(&ir.lexicon.combined_dfa_terminal_map);
        format!(
            "data class CombinedDfa(\n\
             \x20   val startState: UInt,\n\
             \x20   val deadState: UInt,\n\
             \x20   val classCount: UInt,\n\
             \x20   val byteClasses: ByteArray,\n\
             \x20   val transitions: IntArray,\n\
             \x20   val acceptPatterns: IntArray,\n\
             \x20   val stateAcceptOffsets: IntArray,\n\
             )\n\n\
             val COMBINED_DFA = CombinedDfa(\n\
             \x20   {start}u, {dead}u, {cc}u,\n\
             \x20   {bc},\n\
             \x20   {trans},\n\
             \x20   {ap},\n\
             \x20   {sao},\n\
             )\n\n\
             val COMBINED_DFA_TERMINAL_MAP = {tmap}\n\n\
             data class RegexSpec(\n\
             \x20   val kind: TokenKind,\n\
             \x20   val priority: UInt,\n\
             \x20   val order: Int,\n\
             \x20   val skip: Boolean,\n\
             )\n\n\
             val REGEX_SPECS: List<RegexSpec> = listOf({regex_specs_static_entries})\n\n\
             fun matchCombinedDfa(input: String, offset: UInt): Pair<UInt, IntArray>? {{\n\
             \x20   val dfa = COMBINED_DFA\n\
             \x20   var state = dfa.startState.toInt()\n\
             \x20   var lastMatch: Pair<UInt, IntArray>? = null\n\
             \x20   val classCount = dfa.classCount.toInt()\n\
             \x20   val lo = dfa.stateAcceptOffsets[state]\n\
             \x20   val hi = dfa.stateAcceptOffsets[state + 1]\n\
             \x20   if (lo < hi) {{\n\
             \x20       lastMatch = 0u to dfa.acceptPatterns.copyOfRange(lo, hi)\n\
             \x20   }}\n\
             \x20   var i = offset.toInt()\n\
             \x20   while (i < input.length) {{\n\
             \x20       val byte = input[i].code\n\
             \x20       if (byte >= 256) break\n\
             \x20       val cls = dfa.byteClasses[byte].toInt() and 0xFF\n\
             \x20       state = dfa.transitions[state * classCount + cls]\n\
             \x20       if (state == dfa.deadState.toInt()) break\n\
             \x20       val lo2 = dfa.stateAcceptOffsets[state]\n\
             \x20       val hi2 = dfa.stateAcceptOffsets[state + 1]\n\
             \x20       if (lo2 < hi2) {{\n\
             \x20           lastMatch = (i - offset.toInt() + 1).toUInt() to dfa.acceptPatterns.copyOfRange(lo2, hi2)\n\
             \x20       }}\n\
             \x20       i++\n\
             \x20   }}\n\
             \x20   return lastMatch\n\
             }}\n\n",
            start = combined.start_state,
            dead = combined.dead_state,
            cc = combined.class_count,
            bc = render_byte_array(&combined.byte_classes),
            trans = render_int_array(&combined.transitions),
            ap = render_int_array(&combined.accept_patterns),
            sao = render_int_array(&combined.state_accept_offsets),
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
                            "RegexSpec(TokenKind.{kind}, {}u, {term_idx}, {skip})",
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

    // Build the tokenize loop body.
    let tokenize_body = if has_combined {
        format!(
            "while (pos < input.length.toUInt()) {{\n\
                 var bestLen = 0u\n\
                 var bestPriority = 0u\n\
                 var bestOrder: Int? = null\n\
                 var bestKind = TokenKind.Eof\n\
                 var bestSkip = false\n\
                 // Try literal terminals.\n\
                 for (spec in specs) {{\n\
                     if (spec.matcher is MatchKind.Literal) {{\n\
                         val value = (spec.matcher as MatchKind.Literal).value\n\
                         if (input.regionMatches(pos.toInt(), value, 0, value.length)) {{\n\
                             val len = value.length.toUInt()\n\
                             val better = len > bestLen\n\
                                 || (len == bestLen && spec.priority > bestPriority)\n\
                                 || (len == bestLen && spec.priority == bestPriority && (bestOrder == null || spec.order < bestOrder))\n\
                             if (better) {{\n\
                                 bestLen = len\n\
                                 bestPriority = spec.priority\n\
                                 bestOrder = spec.order\n\
                                 bestKind = spec.kind\n\
                                 bestSkip = spec.skip\n\
                             }}\n\
                         }}\n\
                     }}\n\
                 }}\n\
                 // Try combined DFA for all regex terminals at once.\n\
                 val combinedMatch = matchCombinedDfa(input, pos)\n\
                 if (combinedMatch != null) {{\n\
                     val (len, patternIds) = combinedMatch\n\
                     if (len > 0u) {{\n\
                         for (patternIdx in patternIds) {{\n\
                             val termIdx = COMBINED_DFA_TERMINAL_MAP[patternIdx]\n\
                             val spec = REGEX_SPECS[termIdx]\n\
                             val better = len > bestLen\n\
                                 || (len == bestLen && spec.priority > bestPriority)\n\
                                 || (len == bestLen && spec.priority == bestPriority && (bestOrder == null || spec.order < bestOrder))\n\
                             if (better) {{\n\
                                 bestLen = len\n\
                                 bestPriority = spec.priority\n\
                                 bestOrder = spec.order\n\
                                 bestKind = spec.kind\n\
                                 bestSkip = spec.skip\n\
                             }}\n\
                         }}\n\
                     }}\n\
                 }}\n\
                 if (bestLen == 0u) {{\n\
                     return ParseResult.Err(ParseError(\n\
                         \"unexpected character '${{input[pos.toInt()]}}'\",\n\
                         Span(pos, pos + 1u),\n\
                     ))\n\
                 }}\n\
                 if (!bestSkip) {{\n\
                     val text = input.substring(pos.toInt(), (pos + bestLen).toInt())\n\
                     tokens.add(Token(bestKind, text, pos, pos + bestLen))\n\
                 }}\n\
                 pos += bestLen\n\
             }}"
        )
    } else {
        // Original per-terminal loop.
        format!(
            "while (pos < input.length.toUInt()) {{\n\
                 var bestLen = 0u\n\
                 var bestPriority = 0u\n\
                 var bestOrder: Int? = null\n\
                 var bestKind = TokenKind.Eof\n\
                 var bestSkip = false\n\
                 for (spec in specs) {{\n\
                     val matched = when (spec.matcher) {{\n\
                         is MatchKind.Literal -> {{\n\
                             val value = spec.matcher.value\n\
                             if (input.regionMatches(pos.toInt(), value, 0, value.length)) {{\n\
                                 value.length.toUInt()\n\
                             }} else {{\n\
                                 null\n\
                             }}\n\
                         }}\n\
                         is MatchKind.DfaMatcher -> matchDfa(spec.matcher.value, input, pos)\n\
                     }}\n\
                     if (matched != null) {{\n\
                         if (matched == 0u) continue\n\
                         val better = matched > bestLen\n\
                             || (matched == bestLen && spec.priority > bestPriority)\n\
                             || (matched == bestLen && spec.priority == bestPriority && (bestOrder == null || spec.order < bestOrder))\n\
                         if (better) {{\n\
                             bestLen = matched\n\
                             bestPriority = spec.priority\n\
                             bestOrder = spec.order\n\
                             bestKind = spec.kind\n\
                             bestSkip = spec.skip\n\
                         }}\n\
                     }}\n\
                 }}\n\
                 if (bestLen == 0u) {{\n\
                     return ParseResult.Err(ParseError(\n\
                         \"unexpected character '${{input[pos.toInt()]}}'\",\n\
                         Span(pos, pos + 1u),\n\
                     ))\n\
                 }}\n\
                 if (!bestSkip) {{\n\
                     val text = input.substring(pos.toInt(), (pos + bestLen).toInt())\n\
                     tokens.add(Token(bestKind, text, pos, pos + bestLen))\n\
                 }}\n\
                 pos += bestLen\n\
             }}"
        )
    };

    let token_capacity_helper = TOKEN_CAPACITY_HELPER;

    format!(
        "{token_capacity_helper}\n\
         data class Dfa(\n\
         \x20   val startState: UInt,\n\
         \x20   val deadState: UInt,\n\
         \x20   val classCount: UInt,\n\
         \x20   val byteClasses: ByteArray,\n\
         \x20   val transitions: IntArray,\n\
         \x20   val acceptStates: IntArray,\n\
         \x20   val acceptTable: ByteArray,\n\
         )\n\n\
         val DFA_FALLBACK = Dfa(\n\
         \x20   0u, 0u, 0u,\n\
         \x20   byteArrayOf(),\n\
         \x20   intArrayOf(),\n\
         \x20   intArrayOf(),\n\
         \x20   byteArrayOf(),\n\
         )\n\n\
         fun matchDfa(dfa: Dfa, input: String, offset: UInt): UInt? {{\n\
         \x20   var state = dfa.startState.toInt()\n\
         \x20   var lastMatch: UInt? = if (dfa.acceptTable[state] != 0.toByte()) 0u else null\n\
         \x20   val classCount = dfa.classCount.toInt()\n\
         \x20   var i = offset.toInt()\n\
         \x20   while (i < input.length) {{\n\
         \x20       val byte = input[i].code\n\
         \x20       if (byte >= 256) break\n\
         \x20       val cls = dfa.byteClasses[byte].toInt() and 0xFF\n\
         \x20       state = dfa.transitions[state * classCount + cls]\n\
         \x20       if (state == dfa.deadState.toInt()) break\n\
         \x20       if (dfa.acceptTable[state] != 0.toByte()) {{\n\
         \x20           lastMatch = (i - offset.toInt() + 1).toUInt()\n\
         \x20       }}\n\
         \x20       i++\n\
         \x20   }}\n\
         \x20   return lastMatch\n\
         }}\n\n\
         {dfa_tables}\
         {combined_dfa_data}\
         sealed class MatchKind {{\n\
         \x20   data class Literal(val value: String) : MatchKind()\n\
         \x20   data class DfaMatcher(val value: Dfa) : MatchKind()\n\
         }}\n\n\
         data class TermSpec(\n\
         \x20   val kind: TokenKind,\n\
         \x20   val matcher: MatchKind,\n\
         \x20   val priority: UInt,\n\
         \x20   val order: Int,\n\
         \x20   val skip: Boolean,\n\
         ) {{\n\
         \x20   companion object {{\n\
         \x20       fun literal(kind: TokenKind, value: String, priority: UInt, order: Int, skip: Boolean): TermSpec {{\n\
         \x20           return TermSpec(kind, MatchKind.Literal(value), priority, order, skip)\n\
         \x20       }}\n\n\
         \x20       fun regex(kind: TokenKind, dfaValue: Dfa, priority: UInt, order: Int, skip: Boolean): TermSpec {{\n\
         \x20           return TermSpec(kind, MatchKind.DfaMatcher(dfaValue), priority, order, skip)\n\
         \x20       }}\n\
         \x20   }}\n\
         }}\n\n\
         class Lexer(private val input: String) {{\n\
         \x20   private val specs: List<TermSpec>\n\n\
         \x20   init {{\n\
         \x20       val specs = mutableListOf<TermSpec>()\n\
         {specs}\
         \x20       this.specs = specs\n\
         \x20   }}\n\n\
         \x20   fun tokenize(): ParseResult<List<Token>> {{\n\
         \x20       val tokens = ArrayList<Token>(tokenCapacity(input.length))\n\
         \x20       var pos = 0u\n\n\
         {tokenize_body}\n\n\
         \x20       tokens.add(Token(TokenKind.Eof, \"\", pos, pos))\n\
         \x20       return ParseResult.Ok(tokens)\n\
         \x20   }}\n\
         }}"
    )
}

/// Render a static DFA table as a Kotlin top-level `val`.
fn render_static_dfa(var_name: &str, dfa: &Dfa) -> String {
    format!(
        "val {var_name} = Dfa(\n\
         \x20   {start}u, {dead}u, {class_count}u,\n\
         \x20   {byte_classes},\n\
         \x20   {transitions},\n\
         \x20   {accept_states},\n\
         \x20   {accept_table},\n\
         )",
        start = dfa.start_state,
        dead = dfa.dead_state,
        class_count = dfa.class_count,
        byte_classes = render_byte_array(&dfa.byte_classes),
        transitions = render_int_array(&dfa.transitions),
        accept_states = render_int_array(&dfa.accept_states),
        accept_table = render_byte_array(&dfa.accept_table),
    )
}

/// Render a `&[u8]` as a Kotlin `byteArrayOf(...)` expression.
fn render_byte_array(values: &[u8]) -> String {
    if values.is_empty() {
        return "byteArrayOf()".to_string();
    }
    let items: Vec<String> = values.iter().map(|v| format!("{v}.toByte()")).collect();
    format!("byteArrayOf({})", items.join(", "))
}

/// Render a `&[u32]` as a Kotlin `intArrayOf(...)` expression.
fn render_int_array(values: &[u32]) -> String {
    if values.is_empty() {
        return "intArrayOf()".to_string();
    }
    let items: Vec<String> = values.iter().map(|v| v.to_string()).collect();
    format!("intArrayOf({})", items.join(", "))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::backend::kotlin::token::build_terminal_map;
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
    fn render_byte_array_handles_empty() {
        assert_eq!(render_byte_array(&[]), "byteArrayOf()");
    }

    #[test]
    fn render_byte_array_handles_single_value() {
        assert_eq!(render_byte_array(&[42]), "byteArrayOf(42.toByte())");
    }

    #[test]
    fn render_byte_array_handles_multiple_values() {
        assert_eq!(
            render_byte_array(&[1, 2, 3]),
            "byteArrayOf(1.toByte(), 2.toByte(), 3.toByte())"
        );
    }

    #[test]
    fn render_int_array_handles_empty() {
        assert_eq!(render_int_array(&[]), "intArrayOf()");
    }

    #[test]
    fn render_int_array_handles_single_value() {
        assert_eq!(render_int_array(&[42]), "intArrayOf(42)");
    }

    #[test]
    fn render_int_array_handles_multiple_values() {
        assert_eq!(render_int_array(&[1, 2, 3]), "intArrayOf(1, 2, 3)");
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
        assert!(result.contains("val DFA_TEST = Dfa"));
        assert!(result.contains("0u, 99u, 2u"));
        assert!(result.contains("byteArrayOf(0.toByte(), 1.toByte())"));
        assert!(result.contains("intArrayOf(0, 1)"));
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
        assert!(result.contains("byteArrayOf()"));
        assert!(result.contains("intArrayOf()"));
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

        assert!(section.contains("data class Dfa"));
        assert!(section.contains("val DFA_FALLBACK"));
        assert!(section.contains("fun matchDfa"));
        assert!(section.contains("sealed class MatchKind"));
        assert!(section.contains("data class TermSpec"));
        assert!(section.contains("class Lexer"));
        assert!(section.contains("fun tokenize"));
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

        assert!(section.contains("TermSpec.literal"));
        assert!(section.contains("TokenKind.Plus"));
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

        assert!(section.contains("TermSpec.regex"));
        assert!(section.contains("DFA_term_Test_NUMBER"));
        assert!(section.contains("val DFA_term_Test_NUMBER = Dfa"));
    }

    #[test]
    fn generate_lexer_section_falls_back_when_dfa_missing() {
        let terminal = make_terminal("term:Test.NUMBER", Some("NUMBER"), "regex", None);
        let ir = make_ir_with_terminals(vec![terminal]);
        let map = build_terminal_map(&ir);
        let section = generate_lexer_section(&ir, &map);

        assert!(section.contains("TermSpec.regex"));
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

        assert!(section.contains("class Lexer"));
        assert!(section.contains("fun tokenize"));
    }

    #[test]
    fn generate_lexer_section_ignores_unknown_terminal_kinds() {
        let terminal = make_terminal("term:Test.X", Some("X"), "unknown_kind", None);
        let ir = make_ir_with_terminals(vec![terminal]);
        let map = build_terminal_map(&ir);
        let section = generate_lexer_section(&ir, &map);

        assert!(section.contains("class Lexer"));
    }
}
