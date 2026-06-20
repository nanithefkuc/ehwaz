use crate::canonical::ir::{Dfa, IrDocument};
use std::collections::{BTreeMap, BTreeSet};

/// Region markers for the Kotlin lexer section.
pub const LEXER_REGION_START: &str = "// <ehwaz:region lexer:start>";
pub const LEXER_REGION_END: &str = "// <ehwaz:region lexer:end>";

/// Generate the Kotlin lexer section: DFA struct, `matchDfa()`, `TermSpec`, `Lexer` class.
pub fn generate_lexer_section(
    ir: &IrDocument,
    terminal_map: &BTreeMap<String, String>,
) -> String {
    let mut dfa_tables = String::new();
    let mut specs = String::new();
    let skip_ids: BTreeSet<&str> = ir.lexicon.skip.iter().map(|id| id.as_str()).collect();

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

    format!(
        "data class Dfa(\n\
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
         \x20       val tokens = mutableListOf<Token>()\n\
         \x20       var pos = 0u\n\n\
         \x20       while (pos < input.length.toUInt()) {{\n\
         \x20           var bestLen = 0u\n\
         \x20           var bestPriority = 0u\n\
         \x20           var bestOrder: Int? = null\n\
         \x20           var bestKind = TokenKind.Eof\n\
         \x20           var bestSkip = false\n\n\
         \x20           for (spec in specs) {{\n\
         \x20               val matched = when (spec.matcher) {{\n\
         \x20                   is MatchKind.Literal -> {{\n\
         \x20                       val value = spec.matcher.value\n\
         \x20                       if (input.regionMatches(pos.toInt(), value, 0, value.length)) {{\n\
         \x20                           value.length.toUInt()\n\
         \x20                       }} else {{\n\
         \x20                           null\n\
         \x20                       }}\n\
         \x20                   }}\n\
         \x20                   is MatchKind.DfaMatcher -> matchDfa(spec.matcher.value, input, pos)\n\
         \x20               }}\n\n\
         \x20               if (matched != null) {{\n\
         \x20                   if (matched == 0u) continue\n\n\
         \x20                   val better = matched > bestLen\n\
         \x20                       || (matched == bestLen && spec.priority > bestPriority)\n\
         \x20                       || (matched == bestLen && spec.priority == bestPriority && (bestOrder == null || spec.order < bestOrder))\n\n\
         \x20                   if (better) {{\n\
         \x20                       bestLen = matched\n\
         \x20                       bestPriority = spec.priority\n\
         \x20                       bestOrder = spec.order\n\
         \x20                       bestKind = spec.kind\n\
         \x20                       bestSkip = spec.skip\n\
         \x20                   }}\n\
         \x20               }}\n\
         \x20           }}\n\n\
         \x20           if (bestLen == 0u) {{\n\
         \x20               return ParseResult.Err(ParseError(\n\
         \x20                   \"unexpected character '${{input[pos.toInt()]}}'\",\n\
         \x20                   Span(pos, pos + 1u),\n\
         \x20               ))\n\
         \x20           }}\n\n\
         \x20           if (!bestSkip) {{\n\
         \x20               tokens.add(Token(bestKind, pos, pos + bestLen))\n\
         \x20           }}\n\
         \x20           pos += bestLen\n\
         \x20       }}\n\n\
         \x20       tokens.add(Token(TokenKind.Eof, pos, pos))\n\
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
