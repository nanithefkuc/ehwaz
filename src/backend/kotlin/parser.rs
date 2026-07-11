use crate::backend::kotlin::token::to_pascal_case;
use crate::canonical::ir::{IrDocument, ParserOp};
use std::collections::{BTreeMap, BTreeSet};

/// Region markers for the Kotlin parser section.
pub const PARSER_REGION_START: &str = "// <ehwaz:region parser:start>";
pub const PARSER_REGION_END: &str = "// <ehwaz:region parser:end>";

/// Generate the Kotlin parser section: `class Parser` with wrapper/impl methods.
pub fn generate_parser_section(
    ir: &IrDocument,
    terminal_map: &BTreeMap<String, String>,
    entry_override: &Option<String>,
    lib_mode: bool,
    rule_method_map: &BTreeMap<String, String>,
) -> String {
    let lookahead_k = ir.parser.strategy.lookahead_k as usize;

    // Generate wrapper methods (public parseFoo) and impl methods (private parseFooImpl)
    let mut wrapper_methods = String::new();
    let mut impl_methods = String::new();

    for unit in &ir.parser.units {
        let method = rule_method_map
            .get(&unit.rule)
            .expect("missing method mapping");
        let rule_label = &unit.rule;

        // Wrapper: public fun parseFoo(): ParseResult<Cst>
        wrapper_methods.push_str(&format!(
            "    fun {method}(): ParseResult<Cst> {{\n\
             \x20       resetCst()\n\
             \x20       {method}Impl().getOrElse {{ return ParseResult.Err(it) }}\n\
             \x20       return takeRoot(\"{rule_label}\")\n\
             \x20   }}\n"
        ));

        // Impl: private fun parseFooImpl(): ParseResult<Unit>
        let body = emit_ops(&unit.body, terminal_map, &rule_method_map, lookahead_k);

        impl_methods.push_str(&format!(
            "    private fun {method}Impl(): ParseResult<Unit> {{\n\
             {body}\
             \x20       return ParseResult.Ok(Unit)\n\
             \x20   }}\n"
        ));
    }

    // Generate the top-level parse() entry point (unless in lib mode).
    let entry_fn = generate_entry_fn(ir, entry_override, lib_mode, &rule_method_map);

    format!(
        "class Parser(private val input: String, private val tokens: List<Token>) {{\n\
         \x20   private var position: UInt = 0u\n\
         \x20   private val nodes = mutableListOf<CstNode>()\n\
         \x20   private val childIndices = mutableListOf<UInt>()\n\
         \x20   private val pending = mutableListOf<UInt>()\n\
         \x20   private val open = mutableListOf<Pair<String, UInt>>()\n\n\
         \x20   companion object {{\n\
         \x20       fun fromSource(input: String): ParseResult<Parser> {{\n\
         \x20           val lexer = Lexer(input)\n\
         \x20           val tokens = lexer.tokenize().getOrElse {{ return ParseResult.Err(it) }}\n\
         \x20           return ParseResult.Ok(Parser(input, tokens))\n\
         \x20       }}\n\
         \x20   }}\n\n\
         \x20   private fun resetCst() {{\n\
         \x20       nodes.clear()\n\
         \x20       childIndices.clear()\n\
         \x20       pending.clear()\n\
         \x20       open.clear()\n\
         \x20   }}\n\n\
         \x20   private fun peek(): Token = tokens[position.toInt()]\n\n\
         \x20   private fun peekKind(): TokenKind = peek().kind\n\n\
         \x20   private fun peekKindAt(offset: Int): TokenKind {{\n\
         \x20       val index = position.toInt() + offset\n\
         \x20       return if (index < tokens.size) tokens[index].kind else TokenKind.Eof\n\
         \x20   }}\n\n\
         \x20   private fun isEof(): Boolean = peekKind() == TokenKind.Eof\n\n\
         \x20   private fun bump(): Token {{\n\
         \x20       val token = tokens[position.toInt()]\n\
         \x20       position++\n\
         \x20       return token\n\
         \x20   }}\n\n\
         \x20   private fun pushNode(node: CstNode): UInt {{\n\
         \x20       val id = nodes.size.toUInt()\n\
         \x20       nodes.add(node)\n\
         \x20       return id\n\
         \x20   }}\n\n\
         \x20   private fun startNode(kind: String) {{\n\
         \x20       open.add(Pair(kind, pending.size.toUInt()))\n\
         \x20   }}\n\n\
         \x20   private fun finishNode(): ParseResult<Unit> {{\n\
         \x20       val (kind, mark) = open.removeAt(open.size - 1)\n\
         \x20       val markInt = mark.toInt()\n\n\
         \x20       val childrenStart = childIndices.size.toUInt()\n\
         \x20       childIndices.addAll(pending.subList(markInt, pending.size))\n\
         \x20       val childrenLen = (pending.size - markInt).toUInt()\n\
         \x20       while (pending.size > markInt) pending.removeAt(pending.size - 1)\n\n\
         \x20       val node = CstNode(kind, null)\n\
         \x20       node.setChildrenRange(childrenStart, childrenLen)\n\
         \x20       val id = pushNode(node)\n\
         \x20       pending.add(id)\n\
         \x20       return ParseResult.Ok(Unit)\n\
         \x20   }}\n\n\
         \x20   private fun emitToken(tokenId: String) {{}}\n\n\
         \x20   private fun expect(expected: TokenKind): ParseResult<Token> {{\n\
         \x20       val current = peek()\n\
         \x20       return if (current.kind == expected) {{\n\
         \x20           val consumed = bump()\n\
         \x20           if (open.isNotEmpty()) {{\n\
         \x20               val id = pushNode(CstNode(consumed.kind.asStr(), consumed))\n\
         \x20               pending.add(id)\n\
         \x20           }}\n\
         \x20           ParseResult.Ok(consumed)\n\
         \x20       }} else {{\n\
         \x20           ParseResult.Err(ParseError(\n\
         \x20               \"expected '${{expected.asStr()}}', found '${{current.kind.asStr()}}'\",\n\
         \x20               Span(current.start, current.end),\n\
         \x20           ))\n\
         \x20       }}\n\
         \x20   }}\n\n\
         \x20   private fun parseError(message: String): ParseError {{\n\
         \x20       val token = peek()\n\
         \x20       return ParseError(message, Span(token.start, token.end))\n\
         \x20   }}\n\n\
         \x20   private fun takeRoot(fallbackKind: String): ParseResult<Cst> {{\n\
         \x20       val root = if (pending.isNotEmpty()) {{\n\
         \x20           NodeId(pending.last())\n\
         \x20       }} else {{\n\
         \x20           val node = CstNode(fallbackKind, null)\n\
         \x20           NodeId(pushNode(node))\n\
         \x20       }}\n\
         \x20       val cst = Cst(nodes.toList(), childIndices.toList(), root)\n\
         \x20       return ParseResult.Ok(cst)\n\
         \x20   }}\n\n\
         {entry_fn}
         {wrapper_methods}
         {impl_methods}\
         }}"
    )
}

/// Build a mapping from rule IR IDs to camelCase Kotlin method names.
pub fn build_rule_method_map(ir: &IrDocument) -> BTreeMap<String, String> {
    ir.parser
        .units
        .iter()
        .map(|u| {
            (
                u.rule.clone(),
                format!("parse{}", to_pascal_case(&snake_case_rule_name(&u.rule))),
            )
        })
        .collect()
}

/// Generate the top-level `parse()` entry point, or an empty string in lib mode.
fn generate_entry_fn(
    ir: &IrDocument,
    entry_override: &Option<String>,
    lib_mode: bool,
    rule_method_map: &BTreeMap<String, String>,
) -> String {
    if lib_mode {
        return String::new();
    }

    let entry_rule_id = entry_override
        .as_deref()
        .map(|entry| {
            if entry.starts_with("rule:") {
                entry.to_string()
            } else {
                format!("rule:{}.{}", ir.grammar.name, entry)
            }
        })
        .or_else(|| ir.grammar.start_rule.clone());

    let Some(entry_rule_id) = entry_rule_id else {
        return String::new();
    };

    let Some(entry_method) = rule_method_map.get(&entry_rule_id) else {
        return String::new();
    };

    format!(
        "    fun parse(): ParseResult<Cst> {{\n\
         \x20       resetCst()\n\
         \x20       {entry_method}Impl().getOrElse {{ return ParseResult.Err(it) }}\n\
         \x20       if (!isEof()) {{\n\
         \x20           val token = peek()\n\
         \x20           return ParseResult.Err(ParseError(\"trailing tokens after parse\", Span(token.start, token.end)))\n\
         \x20       }}\n\
         \x20       return takeRoot(\"{entry_rule_id}\")\n\
         \x20   }}\n"
    )
}

/// Extract the rule name from a rule ID and convert to snake_case.
pub fn snake_case_rule_name(rule_id: &str) -> String {
    let raw = rule_id.split('.').next_back().unwrap_or(rule_id);
    to_snake_case(raw)
}

/// Convert an arbitrary string to snake_case.
pub fn to_snake_case(input: &str) -> String {
    let mut out = String::new();
    let mut prev_is_sep = true;

    for ch in input.chars() {
        if ch.is_ascii_alphanumeric() {
            if ch.is_ascii_uppercase() && !prev_is_sep && !out.ends_with('_') {
                out.push('_');
            }
            out.push(ch.to_ascii_lowercase());
            prev_is_sep = false;
        } else {
            if !out.ends_with('_') && !out.is_empty() {
                out.push('_');
            }
            prev_is_sep = true;
        }
    }

    let trimmed = out.trim_matches('_').to_string();
    if trimmed.is_empty() {
        "rule".to_string()
    } else {
        trimmed
    }
}

/// Emit Kotlin statements for a sequence of parser ops.
fn emit_ops(
    ops: &[ParserOp],
    terminal_map: &BTreeMap<String, String>,
    rule_method_map: &BTreeMap<String, String>,
    lookahead_k: usize,
) -> String {
    let mut out = String::new();
    let mut i = 0usize;

    while i < ops.len() {
        let op = &ops[i];

        if op.op == "choice" {
            let fallback = if i + 1 < ops.len() && ops[i + 1].op == "error" {
                Some(&ops[i + 1])
            } else {
                None
            };
            out.push_str(&emit_choice_op(
                op,
                fallback,
                terminal_map,
                rule_method_map,
                lookahead_k,
            ));
            i += if fallback.is_some() { 2 } else { 1 };
            continue;
        }

        out.push_str(&emit_single_op(
            op,
            terminal_map,
            rule_method_map,
            lookahead_k,
        ));
        i += 1;
    }

    out
}

/// Emit a single parser op as one or more Kotlin statements.
fn emit_single_op(
    op: &ParserOp,
    terminal_map: &BTreeMap<String, String>,
    rule_method_map: &BTreeMap<String, String>,
    lookahead_k: usize,
) -> String {
    match op.op.as_str() {
        "start_node" => {
            let node = op.node.as_deref().unwrap_or("node");
            format!("        startNode(\"{node}\")\n")
        }
        "finish_node" => "        finishNode().getOrElse { return ParseResult.Err(it) }\n".to_string(),
        "emit_token" => {
            let terminal_id = op.terminal.as_deref().unwrap_or("");
            format!("        emitToken(\"{terminal_id}\")\n")
        }
        "expect" | "match_token" => {
            let terminal_id = op.terminal.as_deref().unwrap_or("");
            if let Some(kind) = terminal_map.get(terminal_id) {
                format!("        expect(TokenKind.{kind}).getOrElse {{ return ParseResult.Err(it) }}\n")
            } else {
                "        return ParseResult.Err(parseError(\"unknown terminal in expect\"))\n".to_string()
            }
        }
        "call" => {
            let rule_id = op.rule.as_deref().unwrap_or("");
            if let Some(method) = rule_method_map.get(rule_id) {
                format!("        {method}Impl().getOrElse {{ return ParseResult.Err(it) }}\n")
            } else {
                "        return ParseResult.Err(parseError(\"unknown rule in call\"))\n".to_string()
            }
        }
        "optional" => emit_optional_op(op, terminal_map, rule_method_map, lookahead_k),
        "repeat" => emit_repeat_op(op, terminal_map, rule_method_map, lookahead_k),
        "error" => {
            let message = op.message.as_deref().unwrap_or("parse error");
            format!("        return ParseResult.Err(parseError(\"{message}\"))\n")
        }
        _ => {
            format!("        /* unsupported op: {} */\n", op.op)
        }
    }
}

/// Emit an if/else-if/else chain for a choice op.
fn emit_choice_op(
    op: &ParserOp,
    fallback_error: Option<&ParserOp>,
    terminal_map: &BTreeMap<String, String>,
    rule_method_map: &BTreeMap<String, String>,
    lookahead_k: usize,
) -> String {
    let message = fallback_error
        .and_then(|e| e.message.as_deref())
        .or(op.message.as_deref())
        .unwrap_or("no viable alternative");

    let mut out = String::new();

    for (i, arm) in op.arms.iter().enumerate() {
        let condition = lookahead_condition(&arm.when, terminal_map, lookahead_k);
        let body = emit_ops(&arm.do_ops, terminal_map, rule_method_map, lookahead_k);

        if i == 0 {
            out.push_str(&format!("        if ({condition}) {{\n{body}        }}"));
        } else {
            out.push_str(&format!(" else if ({condition}) {{\n{body}        }}"));
        }
    }

    out.push_str(&format!(
        " else {{\n            return ParseResult.Err(parseError(\"{message}\"))\n        }}\n"
    ));

    out
}

/// Emit an if block for an optional op.
fn emit_optional_op(
    op: &ParserOp,
    terminal_map: &BTreeMap<String, String>,
    rule_method_map: &BTreeMap<String, String>,
    lookahead_k: usize,
) -> String {
    let when = op
        .arms
        .first()
        .map(|arm| arm.when.clone())
        .unwrap_or_else(|| op.when.clone());
    let condition = lookahead_condition(&when, terminal_map, lookahead_k);
    let body = if let Some(arm) = op.arms.first() {
        emit_ops(&arm.do_ops, terminal_map, rule_method_map, lookahead_k)
    } else {
        String::new()
    };

    if body.is_empty() {
        format!("        if ({condition}) {{ }}\n")
    } else {
        format!("        if ({condition}) {{\n{body}        }}\n")
    }
}

/// Emit a while loop for a repeat op with optional min/max constraints.
fn emit_repeat_op(
    op: &ParserOp,
    terminal_map: &BTreeMap<String, String>,
    rule_method_map: &BTreeMap<String, String>,
    lookahead_k: usize,
) -> String {
    let when = op
        .arms
        .first()
        .map(|arm| arm.when.clone())
        .unwrap_or_else(|| op.when.clone());
    let condition = lookahead_condition(&when, terminal_map, lookahead_k);
    let body = if let Some(arm) = op.arms.first() {
        emit_ops(&arm.do_ops, terminal_map, rule_method_map, lookahead_k)
    } else {
        String::new()
    };

    let max_clause = op
        .max
        .map(|max| format!(" && repeatCount < {max}u"))
        .unwrap_or_default();

    let min_check = if op.min > 0 {
        let min = op.min;
        format!(
            "        if (repeatCount < {min}u) {{\n\
             \x20           return ParseResult.Err(parseError(\"expected at least {min} repetitions\"))\n\
             \x20       }}\n"
        )
    } else {
        String::new()
    };

    format!(
        "        var repeatCount = 0u\n\
         \x20       while ({condition}{max_clause}) {{\n\
         {body}\
         \x20           repeatCount++\n\
         \x20       }}\n\
         {min_check}"
    )
}

/// Render a lookahead condition as a Kotlin boolean expression.
fn lookahead_condition(
    lookahead: &[Vec<String>],
    terminal_map: &BTreeMap<String, String>,
    k: usize,
) -> String {
    if lookahead.is_empty() {
        return "false".to_string();
    }

    let effective_k = lookahead.iter().map(|t| t.len()).max().unwrap_or(0);
    let effective_k = effective_k.min(k);

    if effective_k == 0 {
        return "false".to_string();
    }

    if effective_k == 1 {
        let mut variants = BTreeSet::new();
        for tuple in lookahead {
            if let Some(token_id) = tuple.first() {
                if let Some(kind) = terminal_map.get(token_id) {
                    variants.insert(kind.clone());
                }
            }
        }

        if variants.is_empty() {
            return "false".to_string();
        }

        let parts: Vec<String> = variants
            .into_iter()
            .map(|v| format!("TokenKind.{v}"))
            .collect();
        return format!("peekKind() in setOf({})", parts.join(", "));
    }

    // For k > 1, emit a disjunction of conjunctions
    let mut clauses: Vec<String> = Vec::new();
    for tuple in lookahead {
        let parts: Vec<&String> = tuple
            .iter()
            .take(effective_k)
            .filter_map(|token_id| terminal_map.get(token_id))
            .collect();

        if parts.len() == effective_k {
            let conjuncts: Vec<String> = parts
                .iter()
                .enumerate()
                .map(|(offset, kind)| format!("peekKindAt({offset}) == TokenKind.{kind}"))
                .collect();
            clauses.push(format!("({})", conjuncts.join(" && ")));
        }
    }

    if clauses.is_empty() {
        return "false".to_string();
    }

    clauses.join(" || ")
}
