use crate::backend::kotlin::token::{to_pascal_case, to_snake_case};
use crate::backend::symbols::{Language, NameCase, SymbolAllocator, string_literal};
use crate::canonical::ir::{IrDocument, LrAction, LrTable, ParserOp, ParserOpArm};
use std::collections::{BTreeMap, BTreeSet};

/// Region markers for the Kotlin parser section.
pub const PARSER_REGION_START: &str = "// <ehwaz:region parser:start>";
pub const PARSER_REGION_END: &str = "// <ehwaz:region parser:end>";

/// Extend a node_kind_map with entries for synthetic helper nonterminals
/// introduced by BNF flattening. Shared logic with the Rust backend.
pub(crate) fn extend_node_kind_map_for_lalr(
    base: &BTreeMap<String, String>,
    table: &LrTable,
) -> BTreeMap<String, String> {
    let mut map = base.clone();
    let mut used: BTreeSet<String> = map.values().cloned().collect();
    for prod in &table.productions {
        if let Some(node) = &prod.node
            && !map.contains_key(node)
        {
            let pascal = to_pascal_case(node);
            let unique = crate::backend::kotlin::token::make_unique_variant(&pascal, &mut used);
            map.insert(node.clone(), unique);
        }
    }
    map
}

/// Generate the Kotlin parser section: `class Parser` with wrapper/impl methods.
///
/// For `%type LALR` grammars, this delegates to [`generate_lalr_parser_section`]
/// which emits a table-driven driver instead of recursive-descent methods.
pub fn generate_parser_section(
    ir: &IrDocument,
    terminal_map: &BTreeMap<String, String>,
    node_kind_map: &BTreeMap<String, String>,
    entry_override: &Option<String>,
    lib_mode: bool,
    rule_method_map: &BTreeMap<String, String>,
    keep_trivia: bool,
) -> String {
    if ir.parser.strategy.family == "lalr" {
        let table = ir
            .lr
            .as_ref()
            .expect("LALR strategy set but `ir.lr` is None; the analyzer should have populated it");
        return generate_lalr_parser_section(
            ir,
            table,
            terminal_map,
            node_kind_map,
            entry_override,
            lib_mode,
            keep_trivia,
        );
    }

    let lookahead_k = ir.parser.strategy.lookahead_k as usize;

    let trivia_kinds: Vec<String> = ir
        .lexicon
        .terminals
        .iter()
        .filter(|t| t.trivia)
        .filter_map(|t| terminal_map.get(&t.id).cloned())
        .collect();

    let trivia_code = if trivia_kinds.is_empty() {
        "    private fun isTrivia(kind: TokenKind): Boolean = false\n    private fun skipTrivia() {}\n".to_string()
    } else {
        let joined = trivia_kinds
            .iter()
            .map(|k| format!("TokenKind.{}", k))
            .collect::<Vec<_>>()
            .join(" | ");
        format!(
            "    private fun isTrivia(kind: TokenKind): Boolean = when (kind) {{\n        {} -> true\n        else -> false\n    }}\n    private fun skipTrivia() {{\n        while (position.toInt() < tokens.size && isTrivia(tokens[position.toInt()].kind)) {{\n            val t = bump()\n            if (open.isNotEmpty()) {{\n                val id = pushNode(CstNode(NodeKind.leafFromTokenKind(t.kind), CstNodeData.Leaf(t)))\n                pending.add(id)\n            }}\n        }}\n    }}\n",
            joined
        )
    };

    let accessor_code = if trivia_kinds.is_empty() {
        "    private fun currentKind(): TokenKind = tokens[position.toInt()].kind\n\n\
         \x20   private fun peek(): Token { return tokens[position.toInt()] }\n\n\
         \x20   private fun peekKind(): TokenKind = currentKind()\n\n\
         \x20   private fun peekKindAt(offset: Int): TokenKind {\n\
         \x20       val index = position.toInt() + offset\n\
         \x20       return if (index < tokens.size) tokens[index].kind else TokenKind.Eof\n\
         \x20   }\n\n\
         \x20   private fun isEof(): Boolean = currentKind() == TokenKind.Eof\n"
    } else {
        "    private fun peek(): Token { skipTrivia(); return tokens[position.toInt()] }\n\n\
         \x20   private fun peekKind(): TokenKind = peek().kind\n\n\
         \x20   private fun peekKindAt(offset: Int): TokenKind {\n\
         \x20       val index = position.toInt() + offset\n\
         \x20       return if (index < tokens.size) tokens[index].kind else TokenKind.Eof\n\
         \x20   }\n\n\
         \x20   private fun isEof(): Boolean = peekKind() == TokenKind.Eof\n"
    };

    let keep_lit = if keep_trivia { "true" } else { "false" };

    // Pratt parsing support: generate `peekOpEntry` and `prattParse` methods
    // when any rule is marked `@pratt`.
    let pratt_code = if !ir.ast.pratt_rules.is_empty() {
        generate_pratt_code_kotlin(ir, terminal_map)
    } else {
        String::new()
    };

    let expect_code = if trivia_kinds.is_empty() {
        "    private fun expect(expected: TokenKind): ParseResult<Token> {\n\
	         \x20       val current = tokens[position.toInt()]\n\
	         \x20       return if (current.kind == expected) {\n\
	         \x20           position++\n\
	         \x20           if (open.isNotEmpty()) {\n\
	         \x20               val id = pushNode(CstNode(NodeKind.leafFromTokenKind(current.kind), CstNodeData.Leaf(current)))\n\
	         \x20               pending.add(id)\n\
	         \x20           }\n\
	         \x20           ParseResult.Ok(current)\n\
	         \x20       } else {\n\
	         \x20           ParseResult.Err(ParseError(\n\
	         \x20               \"expected '${{expected.asStr()}}', found '${{current.kind.asStr()}}'\",\n\
	         \x20               Span(current.start, current.end),\n\
	         \x20           ))\n\
	         \x20       }\n\
	         \x20   }\n"
    } else {
        "    private fun expect(expected: TokenKind): ParseResult<Token> {\n\
	         \x20       val current = peek()\n\
	         \x20       return if (current.kind == expected) {\n\
	         \x20           val consumed = bump()\n\
	         \x20           if (open.isNotEmpty()) {\n\
	         \x20               val id = pushNode(CstNode(NodeKind.leafFromTokenKind(consumed.kind), CstNodeData.Leaf(consumed)))\n\
	         \x20               pending.add(id)\n\
	         \x20           }\n\
	         \x20           ParseResult.Ok(consumed)\n\
	         \x20       } else {\n\
	         \x20           ParseResult.Err(ParseError(\n\
	         \x20               \"expected '${{expected.asStr()}}', found '${{current.kind.asStr()}}'\",\n\
	         \x20               Span(current.start, current.end),\n\
	         \x20           ))\n\
	         \x20       }\n\
	         \x20   }\n"
    };

    // Generate wrapper methods (public parseFoo) and impl methods (private parseFooImpl)
    let mut wrapper_methods = String::new();
    let mut impl_methods = String::new();

    for unit in &ir.parser.units {
        let method = rule_method_map
            .get(&unit.rule)
            .expect("missing method mapping");
        let rule_name = unit.rule.split('.').next_back().unwrap_or(&unit.rule);
        let node_kind_variant = node_kind_map
            .get(rule_name)
            .cloned()
            .unwrap_or_else(|| panic!("missing NodeKind variant for rule `{rule_name}`"));

        // Wrapper: public fun parseFoo(): ParseResult<Cst>
        wrapper_methods.push_str(&format!(
            "    fun {method}(): ParseResult<Cst> {{\n\
             \x20       resetCst()\n\
             \x20       {method}Impl().getOrElse {{ return ParseResult.Err(it) }}\n\
             \x20       return takeRoot(NodeKind.{node_kind_variant})\n\
             \x20   }}\n"
        ));

        // Impl: private fun parseFooImpl(): ParseResult<Unit>
        let body = emit_ops(
            &unit.body,
            terminal_map,
            node_kind_map,
            rule_method_map,
            lookahead_k,
        );

        impl_methods.push_str(&format!(
            "    private fun {method}Impl(): ParseResult<Unit> {{\n\
             {body}\
             \x20       return ParseResult.Ok(Unit)\n\
             \x20   }}\n"
        ));
    }

    // Generate the top-level parse() entry point (unless in lib mode).
    let entry_fn = generate_entry_fn(ir, entry_override, lib_mode, rule_method_map, node_kind_map);

    format!(
        "class Parser(val input: String, private val tokens: List<Token>) {{\n\
         \x20   private var position: UInt = 0u\n\
         \x20   private val nodes = mutableListOf<CstNode>()\n\
         \x20   private val childIndices = mutableListOf<UInt>()\n\
         \x20   private val pending = mutableListOf<UInt>()\n\
         \x20   private val open = mutableListOf<Pair<NodeKind, UInt>>()\n\
         \x20   private val fieldStack = mutableListOf<Pair<String, UInt>>()\n\
         \x20   // Per-node field frames. Each `startNode` pushes a fresh frame; each\n\
         \x20   // `finishField` appends (name, children) into the top frame; `finishNode`\n\
         \x20   // pops the frame and writes it directly to `nodeFields` without filtering.\n\
         \x20   private val fieldFrames = mutableListOf<MutableList<Pair<String, List<UInt>>>>()\n\
         \x20   private val nodeFields = mutableMapOf<UInt, MutableMap<String, MutableList<UInt>>>()\n
         \x20   private val ops = mutableListOf<Pair<String, Token>>()\n\n\
         \x20   companion object {{\n\
         \x20       const val KEEP_TRIVIA: Boolean = {keep_lit}\n\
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
         \x20       fieldStack.clear()\n\
         \x20       fieldFrames.clear()\n\
         \x20       nodeFields.clear()\n\
         \x20       ops.clear()\n\
         \x20   }}\n\n\
         {trivia_code}\n\n\
         {accessor_code}\n\n\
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
         \x20   private fun startNode(kind: NodeKind) {{\n\
         \x20       open.add(Pair(kind, pending.size.toUInt()))\n\
         \x20       fieldFrames.add(mutableListOf())\n\
         \x20   }}\n\n\
         \x20   private fun finishNode(): ParseResult<Unit> {{\n\
         \x20       val (kind, mark) = open.removeAt(open.size - 1)\n\
         \x20       val markInt = mark.toInt()\n\n\
         \x20       val childrenStart = childIndices.size.toUInt()\n\
         \x20       childIndices.addAll(pending.subList(markInt, pending.size))\n\
         \x20       val childrenLen = (pending.size - markInt).toUInt()\n\
         \x20       while (pending.size > markInt) pending.removeAt(pending.size - 1)\n\
         \x20       // Pop the field frame for this node. Every entry in the frame was produced\n\
         \x20       // by a `finishField` lexically nested inside this node, so no filtering\n\
         \x20       // against `children` is needed.\n\
         \x20       val frame = fieldFrames.removeAt(fieldFrames.size - 1)\n\
         \x20       val node = CstNode(kind, CstNodeData.Branch(childrenStart, childrenLen))\n\
         \x20       val id = pushNode(node)\n\
         \x20       if (frame.isNotEmpty()) {{\n\
         \x20           val nf = mutableMapOf<String, MutableList<UInt>>()\n\
         \x20           for ((fname, cids) in frame) {{\n\
         \x20               nf.getOrPut(fname) {{ mutableListOf() }}.addAll(cids)\n\
         \x20           }}\n\
         \x20           nodeFields[id] = nf\n\
         \x20       }}\n\
         \x20       pending.add(id)\n\
         \x20       return ParseResult.Ok(Unit)\n\
         \x20   }}\n\n\
         \x20   private fun emitToken(tokenId: String) {{}}\n\n\
         \x20   private fun startField(field: String) {{\n\
         \x20       fieldStack.add(Pair(field, pending.size.toUInt()))\n\
         \x20   }}\n\n\
         \x20   private fun finishField(): ParseResult<Unit> {{\n\
         \x20       if (fieldStack.isEmpty()) {{\n\
         \x20           return ParseResult.Err(parseError(\"internal parser error: finish_field with empty stack\"))\n\
         \x20       }}\n\
         \x20       val (fieldName, mark) = fieldStack.removeAt(fieldStack.size - 1)\n\
         \x20       val markInt = mark.toInt()\n\
         \x20       val children = pending.subList(markInt, pending.size).toList()\n\
         \x20       val frame = fieldFrames.lastOrNull() ?: return ParseResult.Err(parseError(\"field frame missing; finishField without startNode\"))\n\
         \x20       frame.add(Pair(fieldName, children))\n\
         \x20       return ParseResult.Ok(Unit)\n\
         \x20   }}\n\n\
 	         \x20   private fun emitOp(group: String) {{\n\
 	         \x20       val token = peek()\n\
 	         \x20       ops.add(Pair(group, token))\n\
 	         \x20   }}\n\n\
	         {pratt_code}\n\n\
 	         {expect_code}\n\n\
         \x20   private fun parseError(message: String): ParseError {{\n\
         \x20       val token = peek()\n\
         \x20       return ParseError(message, Span(token.start, token.end))\n\
         \x20   }}\n\n\
         \x20   private fun takeRoot(fallbackKind: NodeKind): ParseResult<Cst> {{\n\
         \x20       val root = if (pending.isNotEmpty()) {{\n\
         \x20           NodeId(pending.last())\n\
         \x20       }} else {{\n\
         \x20           val node = CstNode(fallbackKind, CstNodeData.Branch(0u, 0u))\n\
         \x20           NodeId(pushNode(node))\n\
         \x20       }}\n\
         \x20       val cst = Cst(nodes.toList(), childIndices.toList(), root, nodeFields.mapValues {{ (_, v) -> v.mapValues {{ (_, list) -> list.toList() }} }}, ops.toList())\n
         \x20       return ParseResult.Ok(cst)\n\
         \x20   }}\n\n\
         {entry_fn}
         {wrapper_methods}
         {impl_methods}\
         }}"
    )
}

/// Generate the Kotlin parser section for a LALR(1) grammar.
///
/// Emits the same `Parser` class and CST machinery as the recursive-descent
/// path, but with a table-driven `parse()` method using static `ACTION`/`GOTO`
/// arrays sourced from [`LrTable`]. Mirrors the Rust backend's LALR driver.
#[allow(clippy::too_many_arguments)]
fn generate_lalr_parser_section(
    ir: &IrDocument,
    table: &LrTable,
    terminal_map: &BTreeMap<String, String>,
    node_kind_map: &BTreeMap<String, String>,
    entry_override: &Option<String>,
    lib_mode: bool,
    keep_trivia: bool,
) -> String {
    let keep_lit = if keep_trivia { "true" } else { "false" };

    let trivia_kinds: Vec<String> = ir
        .lexicon
        .terminals
        .iter()
        .filter(|t| t.trivia)
        .filter_map(|t| terminal_map.get(&t.id).cloned())
        .collect();

    let trivia_code = if trivia_kinds.is_empty() {
        "    private fun isTrivia(kind: TokenKind): Boolean = false\n    private fun skipTrivia() {}\n".to_string()
    } else {
        let joined = trivia_kinds
            .iter()
            .map(|k| format!("TokenKind.{}", k))
            .collect::<Vec<_>>()
            .join(" | ");
        format!(
            "    private fun isTrivia(kind: TokenKind): Boolean = when (kind) {{\n        {} -> true\n        else -> false\n    }}\n    private fun skipTrivia() {{\n        while (position.toInt() < tokens.size && isTrivia(tokens[position.toInt()].kind)) {{\n            val t = bump()\n            if (open.isNotEmpty()) {{\n                val id = pushNode(CstNode(NodeKind.leafFromTokenKind(t.kind), CstNodeData.Leaf(t)))\n                pending.add(id)\n            }}\n        }}\n    }}\n",
            joined
        )
    };

    let accessor_code = if trivia_kinds.is_empty() {
        "    private fun currentKind(): TokenKind = tokens[position.toInt()].kind\n\n\
         \x20   private fun peek(): Token { return tokens[position.toInt()] }\n\n\
         \x20   private fun peekKind(): TokenKind = currentKind()\n\n\
         \x20   private fun isEof(): Boolean = currentKind() == TokenKind.Eof\n"
    } else {
        "    private fun peek(): Token { skipTrivia(); return tokens[position.toInt()] }\n\n\
         \x20   private fun peekKind(): TokenKind = peek().kind\n\n\
         \x20   private fun isEof(): Boolean = peekKind() == TokenKind.Eof\n"
    };

    let expect_code = if trivia_kinds.is_empty() {
        "    private fun expect(expected: TokenKind): ParseResult<Token> {\n\
         \x20       val current = tokens[position.toInt()]\n\
         \x20       return if (current.kind == expected) {\n\
         \x20           position++\n\
         \x20           if (open.isNotEmpty()) {\n\
         \x20               val id = pushNode(CstNode(NodeKind.leafFromTokenKind(current.kind), CstNodeData.Leaf(current)))\n\
         \x20               pending.add(id)\n\
         \x20           }\n\
         \x20           ParseResult.Ok(current)\n\
         \x20       } else {\n\
         \x20           ParseResult.Err(ParseError(\n\
         \x20               \"expected '${{expected.asStr()}}', found '${{current.kind.asStr()}}'\",\n\
         \x20               Span(current.start, current.end),\n\
         \x20           ))\n\
         \x20       }\n\
         \x20   }\n"
    } else {
        "    private fun expect(expected: TokenKind): ParseResult<Token> {\n\
         \x20       val current = peek()\n\
         \x20       return if (current.kind == expected) {\n\
         \x20           val consumed = bump()\n\
         \x20           if (open.isNotEmpty()) {\n\
         \x20               val id = pushNode(CstNode(NodeKind.leafFromTokenKind(consumed.kind), CstNodeData.Leaf(consumed)))\n\
         \x20               pending.add(id)\n\
         \x20           }\n\
         \x20           ParseResult.Ok(consumed)\n\
         \x20       } else {\n\
         \x20           ParseResult.Err(ParseError(\n\
         \x20               \"expected '${{expected.asStr()}}', found '${{current.kind.asStr()}}'\",\n\
         \x20               Span(current.start, current.end),\n\
         \x20           ))\n\
         \x20       }\n\
         \x20   }\n"
    };

    // Entry rule for the parse() method.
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
    let entry_rule_name = entry_rule_id
        .as_deref()
        .and_then(|id| id.rsplit_once('.').map(|(_, n)| n))
        .map(str::to_string);
    let entry_node_variant = entry_rule_name
        .as_deref()
        .and_then(|n| node_kind_map.get(n))
        .cloned()
        .unwrap_or_else(|| "Node".to_string());

    // Build static tables.
    let static_tables = emit_lalr_static_tables_kotlin(table, terminal_map, node_kind_map);
    let parse_method = if !lib_mode {
        emit_lalr_parse_method_kotlin(table, terminal_map, node_kind_map, &entry_node_variant)
    } else {
        String::new()
    };

    format!(
        "class Parser(val input: String, private val tokens: List<Token>) {{\n\
         \x20   private var position: UInt = 0u\n\
         \x20   private val nodes = mutableListOf<CstNode>()\n\
         \x20   private val childIndices = mutableListOf<UInt>()\n\
         \x20   private val pending = mutableListOf<UInt>()\n\
         \x20   private val open = mutableListOf<Pair<NodeKind, UInt>>()\n\
         \x20   private val fieldStack = mutableListOf<Pair<String, UInt>>()\n\
         \x20   private val fieldFrames = mutableListOf<MutableList<Pair<String, List<UInt>>>>()\n\
         \x20   private val nodeFields = mutableMapOf<UInt, MutableMap<String, MutableList<UInt>>>()\n\
         \x20   private val ops = mutableListOf<Pair<String, Token>>()\n\n\
         \x20   companion object {{\n\
         \x20       const val KEEP_TRIVIA: Boolean = {keep_lit}\n\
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
         \x20       fieldStack.clear()\n\
         \x20       fieldFrames.clear()\n\
         \x20       nodeFields.clear()\n\
         \x20       ops.clear()\n\
         \x20   }}\n\n\
         {trivia_code}\n\n\
         {accessor_code}\n\n\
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
         \x20   private fun startNode(kind: NodeKind) {{\n\
         \x20       open.add(Pair(kind, pending.size.toUInt()))\n\
         \x20       fieldFrames.add(mutableListOf())\n\
         \x20   }}\n\n\
         \x20   private fun finishNode(): ParseResult<Unit> {{\n\
         \x20       val (kind, mark) = open.removeAt(open.size - 1)\n\
         \x20       val markInt = mark.toInt()\n\
         \x20       val childrenStart = childIndices.size.toUInt()\n\
         \x20       childIndices.addAll(pending.subList(markInt, pending.size))\n\
         \x20       val childrenLen = (pending.size - markInt).toUInt()\n\
         \x20       while (pending.size > markInt) pending.removeAt(pending.size - 1)\n\
         \x20       val frame = fieldFrames.removeAt(fieldFrames.size - 1)\n\
         \x20       val node = CstNode(kind, CstNodeData.Branch(childrenStart, childrenLen))\n\
         \x20       val id = pushNode(node)\n\
         \x20       if (frame.isNotEmpty()) {{\n\
         \x20           val nf = mutableMapOf<String, MutableList<UInt>>()\n\
         \x20           for ((fname, cids) in frame) {{\n\
         \x20               nf.getOrPut(fname) {{ mutableListOf() }}.addAll(cids)\n\
         \x20           }}\n\
         \x20           nodeFields[id] = nf\n\
         \x20       }}\n\
         \x20       pending.add(id)\n\
         \x20       return ParseResult.Ok(Unit)\n\
         \x20   }}\n\n\
         \x20   private fun emitToken(tokenId: String) {{}}\n\n\
         \x20   private fun startField(field: String) {{\n\
         \x20       fieldStack.add(Pair(field, pending.size.toUInt()))\n\
         \x20   }}\n\n\
         \x20   private fun finishField(): ParseResult<Unit> {{\n\
         \x20       if (fieldStack.isEmpty()) {{\n\
         \x20           return ParseResult.Err(parseError(\"internal parser error: finish_field with empty stack\"))\n\
         \x20       }}\n\
         \x20       val (fieldName, mark) = fieldStack.removeAt(fieldStack.size - 1)\n\
         \x20       val markInt = mark.toInt()\n\
         \x20       val children = pending.subList(markInt, pending.size).toList()\n\
         \x20       val frame = fieldFrames.lastOrNull() ?: return ParseResult.Err(parseError(\"field frame missing; finishField without startNode\"))\n\
         \x20       frame.add(Pair(fieldName, children))\n\
         \x20       return ParseResult.Ok(Unit)\n\
         \x20   }}\n\n\
         \x20   private fun emitOp(group: String) {{\n\
         \x20       val token = peek()\n\
         \x20       ops.add(Pair(group, token))\n\
         \x20   }}\n\n\
         {expect_code}\n\n\
         \x20   private fun parseError(message: String): ParseError {{\n\
         \x20       val token = peek()\n\
         \x20       return ParseError(message, Span(token.start, token.end))\n\
         \x20   }}\n\n\
         \x20   private fun takeRoot(fallbackKind: NodeKind): ParseResult<Cst> {{\n\
         \x20       val root = if (pending.isNotEmpty()) {{\n\
         \x20           NodeId(pending.last())\n\
         \x20       }} else {{\n\
         \x20           val node = CstNode(fallbackKind, CstNodeData.Branch(0u, 0u))\n\
         \x20           NodeId(pushNode(node))\n\
         \x20       }}\n\
         \x20       val cst = Cst(nodes.toList(), childIndices.toList(), root, nodeFields.mapValues {{ (_, v) -> v.mapValues {{ (_, list) -> list.toList() }} }}, ops.toList())\n\
         \x20       return ParseResult.Ok(cst)\n\
         \x20   }}\n\n\
         {static_tables}\n\
         {parse_method}\
         }}"
    )
}

/// Emit the static ACTION/GOTO/PRODUCTIONS tables as Kotlin companion-object
/// `val`s.
fn emit_lalr_static_tables_kotlin(
    table: &LrTable,
    terminal_map: &BTreeMap<String, String>,
    node_kind_map: &BTreeMap<String, String>,
) -> String {
    let mut s = String::new();

    // PROD_NODE_KINDS: NodeKind variants per production.
    let mut prod_kinds: Vec<String> = Vec::new();
    let mut prod_kind_indices: Vec<String> = Vec::new();
    for prod in &table.productions {
        let idx: i64 = if let Some(node) = &prod.node {
            let variant = node_kind_map
                .get(node)
                .cloned()
                .unwrap_or_else(|| "Node".to_string());
            let idx = prod_kinds.len() as i64;
            prod_kinds.push(format!("NodeKind.{}", variant));
            idx
        } else {
            -1
        };
        prod_kind_indices.push(idx.to_string());
    }
    let prod_kinds_arr = if prod_kinds.is_empty() {
        "listOf<NodeKind>()".to_string()
    } else {
        format!("listOf({})", prod_kinds.join(", "))
    };
    let prod_kind_idx_arr = format!("listOf({})", prod_kind_indices.join(", "));
    let prod_rhs_lens: Vec<String> = table
        .productions
        .iter()
        .map(|p| format!("{}u", p.rhs_len))
        .collect();
    let prod_rhs_lens_arr = format!("listOf({})", prod_rhs_lens.join(", "));

    // PROD_LHS_NT: lhs nonterminal index per production.
    let lhs_nt_indices: Vec<String> = table
        .productions
        .iter()
        .map(|p| {
            table
                .nonterminals
                .iter()
                .position(|nt| nt == &p.lhs)
                .map(|i| i.to_string())
                .unwrap_or_else(|| "0".to_string())
        })
        .collect();
    let lhs_arr = format!("listOf({})", lhs_nt_indices.join(", "));

    // ACTION: encoded as u32 per (state, terminal). 0=Error, 1000+state=Shift,
    // 2000+prod=Reduce, 3000=Accept.
    let n_term = table.terminals.len() + 1;
    let action_rows: Vec<String> = table
        .action
        .iter()
        .map(|row| {
            let entries: Vec<String> = (0..n_term)
                .map(|col| match row.get(col) {
                    Some(LrAction::Shift { state }) => format!("{}u", 1000 + state),
                    Some(LrAction::Reduce { production }) => format!("{}u", 2000 + production),
                    Some(LrAction::Accept) => "3000u".to_string(),
                    Some(LrAction::Error) | None => "0u".to_string(),
                })
                .collect();
            format!("listOf({})", entries.join(", "))
        })
        .collect();
    let action_arr = format!("listOf({})", action_rows.join(", "));

    // Expected terminals per state are derived from non-error ACTION entries.
    let expected_rows: Vec<String> = table
        .action
        .iter()
        .map(|row| {
            let entries: Vec<String> = (0..n_term)
                .filter(|&col| !matches!(row.get(col), Some(LrAction::Error) | None))
                .filter_map(|col| {
                    if col == table.terminals.len() {
                        Some("TokenKind.Eof".to_string())
                    } else {
                        terminal_map
                            .get(&table.terminals[col])
                            .map(|variant| format!("TokenKind.{variant}"))
                    }
                })
                .collect();
            format!("listOf({})", entries.join(", "))
        })
        .collect();
    let expected_arr = format!("listOf({})", expected_rows.join(", "));
    let context_rows = (0..table.action.len())
        .map(|state| {
            let rules = table
                .state_contexts
                .get(state)
                .map(Vec::as_slice)
                .unwrap_or(&[]);
            format!(
                "listOf({})",
                rules
                    .iter()
                    .map(|rule| string_literal(Language::Kotlin, rule))
                    .collect::<Vec<_>>()
                    .join(", ")
            )
        })
        .collect::<Vec<_>>();
    let context_arr = format!("listOf({})", context_rows.join(", "));

    // GOTO: Option<u32> per (state, nonterminal).
    let goto_rows: Vec<String> = table
        .goto
        .iter()
        .map(|row| {
            let entries: Vec<String> = row
                .iter()
                .map(|g| match g {
                    Some(state) => format!("{}u", state),
                    None => "null".to_string(),
                })
                .collect();
            format!("listOf({})", entries.join(", "))
        })
        .collect();
    let goto_arr = format!("listOf({})", goto_rows.join(", "));

    s.push_str(&format!(
        "    private val PROD_NODE_KINDS = {prod_kinds_arr}\n\
         \x20   private val PROD_NODE_KIND_IDX = {prod_kind_idx_arr}\n\
         \x20   private val PROD_RHS_LEN = {prod_rhs_lens_arr}\n\
         \x20   private val PROD_LHS_NT = {lhs_arr}\n\
         \x20   private val ACTION = {action_arr}\n\
         \x20   private val EXPECTED = {expected_arr}\n\
         \x20   private val CONTEXT = {context_arr}\n\
         \x20   private val GOTO = {goto_arr}\n\n"
    ));

    // terminalIndex helper.
    let mut arms: Vec<String> = Vec::new();
    for (i, term_id) in table.terminals.iter().enumerate() {
        if let Some(variant) = terminal_map.get(term_id) {
            arms.push(format!("TokenKind.{} -> {}", variant, i));
        }
    }
    arms.push(format!("TokenKind.Eof -> {}", table.terminals.len()));
    arms.push("else -> Int.MAX_VALUE".to_string());
    let arms_str = arms.join("\n            ");
    s.push_str(&format!(
        "    private fun terminalIndex(kind: TokenKind): Int {{\n\
         \x20       return when (kind) {{\n            {arms_str}\n\
         \x20       }}\n\
         \x20   }}\n\n"
    ));

    // gotoFor helper.
    s.push_str(
        "    private fun gotoFor(state: Int, prod: Int): Int {\n\
         \x20       val nt = PROD_LHS_NT[prod]\n\
         \x20       return (GOTO[state][nt] ?: error(\"goto entry missing for reduced nonterminal\")).toInt()\n\
         \x20   }\n\n",
    );

    s
}

/// Emit the table-driven `parse()` method.
fn emit_lalr_parse_method_kotlin(
    _table: &LrTable,
    _terminal_map: &BTreeMap<String, String>,
    _node_kind_map: &BTreeMap<String, String>,
    entry_node_variant: &str,
) -> String {
    format!(
        "    fun parse(): ParseResult<Cst> {{\n\
         \x20       return when (val result = parseImpl(null)) {{\n\
         \x20           is ParseResult.Ok -> ParseResult.Ok(result.value.cst)\n\
         \x20           is ParseResult.Err -> result\n\
         \x20       }}\n\
         \x20   }}\n\n\
         \x20   fun parseRecovering(options: RecoveryOptions = RecoveryOptions()): ParseResult<ParseReport> = parseImpl(options)\n\n\
         \x20   private fun parseImpl(recovery: RecoveryOptions?): ParseResult<ParseReport> {{\n\
         \x20       resetCst()\n\
         \x20       val stateStack = mutableListOf(0)\n\
         \x20       val errors = mutableListOf<ParseError>()\n\
         \x20       var synthetic: Token? = null\n\
         \x20       while (true) {{\n\
         \x20           val kind = synthetic?.kind ?: peekKind()\n\
         \x20           val term = terminalIndex(kind)\n\
         \x20           val state = stateStack.last()\n\
         \x20           val action = ACTION[state].getOrNull(term)?.toInt() ?: 0\n\
         \x20           when {{\n\
         \x20               action == 0 -> {{\n\
         \x20                   val token = synthetic ?: peek()\n\
         \x20                   val expected = EXPECTED[state]\n\
         \x20                   val labels = expected.map {{ \"'${{it.asStr()}}'\" }}\n\
         \x20                   val expectation = when (labels.size) {{\n\
         \x20                       0 -> \"a valid token\"\n\
         \x20                       1 -> labels[0]\n\
         \x20                       else -> \"one of ${{labels.joinToString(\", \")}}\"\n\
         \x20                   }}\n\
         \x20                   val context = ParseErrorContext(state.toUInt(), CONTEXT[state])\n\
         \x20                   val ruleContext = if (context.rules.isEmpty()) \"\" else \" while parsing ${{context.rules.joinToString(\" or \")}}\"\n\
         \x20                   val parseError = ParseError(\n\
         \x20                       \"expected $expectation, found '${{token.kind.asStr()}}'$ruleContext (LALR state $state)\",\n\
         \x20                       Span(token.start, token.end),\n\
         \x20                       code = \"EHWAZ_PARSE_UNEXPECTED_TOKEN\", found = token.kind, expected = expected, context = context,\n\
         \x20                   )\n\
         \x20                   if (recovery == null) return ParseResult.Err(parseError)\n\
         \x20                   if (errors.size >= recovery.maxErrors.coerceAtLeast(1)) return ParseResult.Err(parseError)\n\
         \x20                   errors.add(parseError)\n\
         \x20                   if (synthetic != null) {{\n\
         \x20                       synthetic = null\n\
         \x20                       return takeRoot(NodeKind.{entry_node_variant}).mapReport(errors)\n\
         \x20                   }}\n\
         \x20                   if (token.kind != TokenKind.Eof) {{ bump(); continue }}\n\
         \x20                   val insertedKind = expected.lastOrNull {{ it != TokenKind.Eof }}\n\
         \x20                       ?: return takeRoot(NodeKind.{entry_node_variant}).mapReport(errors)\n\
         \x20                   synthetic = Token(insertedKind, token.start, token.start)\n\
         \x20               }}\n\
         \x20               action == 3000 -> break\n\
         \x20               action >= 2000 -> {{\n\
         \x20                   val prod = action - 2000\n\
         \x20                   val rhsLen = PROD_RHS_LEN[prod].toInt()\n\
         \x20                   val nodeIdx = PROD_NODE_KIND_IDX[prod]\n\
         \x20                   if (nodeIdx != -1) {{\n\
         \x20                       val mark = (pending.size - rhsLen).coerceAtLeast(0)\n\
         \x20                       open.add(Pair(PROD_NODE_KINDS[nodeIdx], mark.toUInt()))\n\
         \x20                       fieldFrames.add(mutableListOf())\n\
         \x20                   }}\n\
         \x20                   for (i in 0 until rhsLen) stateStack.removeAt(stateStack.size - 1)\n\
         \x20                   if (nodeIdx != -1) finishNode().getOrElse {{ return ParseResult.Err(it) }}\n\
         \x20                   stateStack.add(gotoFor(stateStack.last(), prod))\n\
         \x20               }}\n\
         \x20               else -> {{\n\
         \x20                   val nextState = action - 1000\n\
         \x20                   val token = synthetic ?: bump()\n\
         \x20                   synthetic = null\n\
         \x20                   val id = pushNode(CstNode(NodeKind.leafFromTokenKind(token.kind), CstNodeData.Leaf(token)))\n\
         \x20                   pending.add(id)\n\
         \x20                   stateStack.add(nextState)\n\
         \x20               }}\n\
         \x20           }}\n\
         \x20       }}\n\
         \x20       return takeRoot(NodeKind.{entry_node_variant}).mapReport(errors)\n\
         \x20   }}\n\n\
         \x20   private fun ParseResult<Cst>.mapReport(errors: List<ParseError>): ParseResult<ParseReport> = when (this) {{\n\
         \x20       is ParseResult.Ok -> ParseResult.Ok(ParseReport(value, errors.toList()))\n\
         \x20       is ParseResult.Err -> this\n\
         \x20   }}\n"
    )
}

/// Build a mapping from rule IR IDs to camelCase Kotlin method names.
pub fn build_rule_method_map(ir: &IrDocument) -> BTreeMap<String, String> {
    let mut symbols = SymbolAllocator::new(Language::Kotlin);
    ir.parser
        .units
        .iter()
        .map(|unit| {
            let rule = unit.rule.split('.').next_back().unwrap_or(&unit.rule);
            let method = symbols.allocate(&format!("parse {rule}"), NameCase::Camel, "parseRule");
            (unit.rule.clone(), method)
        })
        .collect()
}

/// Generate `peekOpEntry` and `prattParse` methods for Pratt parsing (Kotlin).
fn generate_pratt_code_kotlin(ir: &IrDocument, terminal_map: &BTreeMap<String, String>) -> String {
    let mut out = String::new();

    // Build operator table entries: (TokenKind variant, bp, assoc).
    let mut op_entries: Vec<(String, u32, String)> = Vec::new();
    for group in &ir.ast.op_groups {
        for (spelling, mapping) in &group.mappings {
            let bp = mapping.binding_power.unwrap_or(group.binding_power);
            let assoc = mapping
                .associativity
                .clone()
                .unwrap_or_else(|| group.associativity.clone());
            let terminal_variant = ir
                .lexicon
                .terminals
                .iter()
                .find(|t| {
                    t.value.as_deref() == Some(spelling.as_str())
                        || t.name.as_deref() == Some(spelling.as_str())
                })
                .and_then(|t| terminal_map.get(&t.id))
                .cloned();
            if let Some(variant) = terminal_variant {
                op_entries.push((variant, bp, assoc));
            }
        }
    }

    // peekOpEntry() -> Pair<Int, String>?
    out.push_str("    private fun peekOpEntry(): Pair<Int, String>? {\n");
    out.push_str("        return when (currentKind()) {\n");
    for (variant, bp, assoc) in &op_entries {
        out.push_str(&format!(
            "            TokenKind.{variant} -> Pair({bp}, \"{assoc}\")\n"
        ));
    }
    out.push_str("            else -> null\n");
    out.push_str("        }\n");
    out.push_str("    }\n\n");

    // prattParse(minBp: Int, atom: () -> ParseResult<Unit>): ParseResult<Unit>
    out.push_str("    private fun prattParse(minBp: Int, atom: () -> ParseResult<Unit>): ParseResult<Unit> {\n");
    out.push_str("        atom().getOrElse { return ParseResult.Err(it) }\n");
    out.push_str("        while (true) {\n");
    out.push_str("            val entry = peekOpEntry()\n");
    out.push_str("            if (entry == null || entry.first < minBp) break\n");
    out.push_str("            val bp = entry.first\n");
    out.push_str("            val assoc = entry.second\n");
    out.push_str("            val opToken = peek()\n");
    out.push_str("            bump()\n");
    out.push_str("            val nextBp = if (assoc == \"left\") bp + 1 else bp\n");
    out.push_str("            if (open.isNotEmpty()) {\n");
    out.push_str("                val id = pushNode(CstNode(NodeKind.leafFromTokenKind(opToken.kind), CstNodeData.Leaf(opToken)))\n");
    out.push_str("                pending.add(id)\n");
    out.push_str("            }\n");
    out.push_str("            prattParse(nextBp, atom).getOrElse { return ParseResult.Err(it) }\n");
    out.push_str("        }\n");
    out.push_str("        return ParseResult.Ok(Unit)\n");
    out.push_str("    }\n");

    out
}

/// Generate the top-level `parse()` entry point, or an empty string in lib mode.
fn generate_entry_fn(
    ir: &IrDocument,
    entry_override: &Option<String>,
    lib_mode: bool,
    rule_method_map: &BTreeMap<String, String>,
    node_kind_map: &BTreeMap<String, String>,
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

    let entry_rule_name = entry_rule_id
        .rsplit_once('.')
        .map(|(_, n)| n)
        .unwrap_or_else(|| {
            entry_rule_id
                .rsplit_once(':')
                .map(|(_, n)| n)
                .unwrap_or(&entry_rule_id)
        });
    let entry_node_kind_variant = node_kind_map
        .get(entry_rule_name)
        .cloned()
        .unwrap_or_else(|| panic!("missing NodeKind variant for entry rule `{entry_rule_name}`"));

    format!(
        "    fun parse(): ParseResult<Cst> {{\n\
         \x20       resetCst()\n\
         \x20       {entry_method}Impl().getOrElse {{ return ParseResult.Err(it) }}\n\
         \x20       if (!isEof()) {{\n\
         \x20           val token = peek()\n\
         \x20           return ParseResult.Err(ParseError(\"trailing tokens after parse\", Span(token.start, token.end)))\n\
         \x20       }}\n\
         \x20       return takeRoot(NodeKind.{entry_node_kind_variant})\n\
         \x20   }}\n"
    )
}

/// Extract the rule name from a rule ID and convert to snake_case.
pub fn snake_case_rule_name(rule_id: &str) -> String {
    let raw = rule_id.split('.').next_back().unwrap_or(rule_id);
    to_snake_case(raw)
}

/// Emit Kotlin statements for a sequence of parser ops.
fn emit_ops(
    ops: &[ParserOp],
    terminal_map: &BTreeMap<String, String>,
    node_kind_map: &BTreeMap<String, String>,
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
                node_kind_map,
                rule_method_map,
                lookahead_k,
            ));
            i += if fallback.is_some() { 2 } else { 1 };
            continue;
        }

        out.push_str(&emit_single_op(
            op,
            terminal_map,
            node_kind_map,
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
    node_kind_map: &BTreeMap<String, String>,
    rule_method_map: &BTreeMap<String, String>,
    lookahead_k: usize,
) -> String {
    match op.op.as_str() {
        "start_node" => {
            let node = op.node.as_deref().unwrap_or("node");
            if let Some(variant) = node_kind_map.get(node) {
                format!("        startNode(NodeKind.{variant})\n")
            } else {
                format!(
                    "        return ParseResult.Err(parseError(\"unknown node kind in start_node: {node}\"))\n"
                )
            }
        }
        "finish_node" => {
            "        finishNode().getOrElse { return ParseResult.Err(it) }\n".to_string()
        }
        "emit_token" => {
            let terminal_id = op.terminal.as_deref().unwrap_or("");
            format!("        emitToken(\"{terminal_id}\")\n")
        }
        "expect" | "match_token" => {
            let terminal_id = op.terminal.as_deref().unwrap_or("");
            if let Some(kind) = terminal_map.get(terminal_id) {
                format!(
                    "        expect(TokenKind.{kind}).getOrElse {{ return ParseResult.Err(it) }}\n"
                )
            } else {
                "        return ParseResult.Err(parseError(\"unknown terminal in expect\"))\n"
                    .to_string()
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
        "optional" => emit_optional_op(
            op,
            terminal_map,
            node_kind_map,
            rule_method_map,
            lookahead_k,
        ),
        "repeat" => emit_repeat_op(
            op,
            terminal_map,
            node_kind_map,
            rule_method_map,
            lookahead_k,
        ),
        "start_field" => {
            let field = op.field.as_deref().unwrap_or("_unnamed");
            format!("        startField(\"{field}\")\n")
        }
        "finish_field" => {
            "        finishField().getOrElse { return ParseResult.Err(it) }\n".to_string()
        }
        "emit_op" => {
            let group = op.field.as_deref().unwrap_or("");
            format!("        emitOp(\"{group}\")\n")
        }
        "error" => {
            let message = op.message.as_deref().unwrap_or("parse error");
            format!("        return ParseResult.Err(parseError(\"{message}\"))\n")
        }
        "pratt" => {
            let atom_rule_id = op.rule.as_deref().unwrap_or("");
            if let Some(method) = rule_method_map.get(atom_rule_id) {
                format!(
                    "        prattParse(0) {{ {method}Impl() }}.getOrElse {{ return ParseResult.Err(it) }}\n"
                )
            } else {
                "        return ParseResult.Err(parseError(\"unknown atom rule in pratt\"))\n"
                    .to_string()
            }
        }
        _ => {
            format!("        /* unsupported op: {} */\n", op.op)
        }
    }
}

/// Emit an if/else-if/else chain for a choice op.
fn is_single_token_expect_arm(
    arm: &ParserOpArm,
    terminal_map: &BTreeMap<String, String>,
) -> Option<String> {
    if arm.when.len() != 1 || arm.when[0].len() != 1 {
        return None;
    }
    if arm.do_ops.len() != 1 {
        return None;
    }
    let op = &arm.do_ops[0];
    if op.op != "expect" && op.op != "match_token" {
        return None;
    }
    let terminal_id = op.terminal.as_deref()?;
    if terminal_id != arm.when[0][0] {
        return None;
    }
    terminal_map.get(terminal_id).cloned()
}

fn emit_choice_op(
    op: &ParserOp,
    fallback_error: Option<&ParserOp>,
    terminal_map: &BTreeMap<String, String>,
    node_kind_map: &BTreeMap<String, String>,
    rule_method_map: &BTreeMap<String, String>,
    lookahead_k: usize,
) -> String {
    let message = fallback_error
        .and_then(|e| e.message.as_deref())
        .or(op.message.as_deref())
        .unwrap_or("no viable alternative");

    let decision_k = op
        .arms
        .iter()
        .flat_map(|arm| arm.when.iter().map(|t| t.len()))
        .max()
        .unwrap_or(0)
        .min(lookahead_k);

    let cache_decl = if decision_k == 0 {
        String::new()
    } else if decision_k == 1 {
        "        val __k = peekKind()\n".to_string()
    } else {
        let mut ds = String::new();
        for o in 0..decision_k {
            ds.push_str(&format!("        val __k{} = peekKindAt({})\n", o, o));
        }
        ds
    };

    let all_single_token_expect = decision_k == 1
        && op
            .arms
            .iter()
            .all(|arm| is_single_token_expect_arm(arm, terminal_map).is_some());

    let can_use_when = decision_k == 1
        && !op.arms.is_empty()
        && op
            .arms
            .iter()
            .all(|arm| arm.when.iter().all(|t| t.len() == 1));

    if all_single_token_expect {
        let mut arms = String::new();
        for arm in &op.arms {
            let kind = is_single_token_expect_arm(arm, terminal_map)
                .expect("validated by all_single_token_expect");
            arms.push_str(&format!(
                "            TokenKind.{kind} -> {{\n\
                 \x20               val __t = tokens[position.toInt()]\n\
                 \x20               position++\n\
                 \x20               if (open.isNotEmpty()) {{\n\
                 \x20                   val id = pushNode(CstNode(NodeKind.leafFromTokenKind(__t.kind), CstNodeData.Leaf(__t)))\n\
                 \x20                   pending.add(id)\n\
                 \x20               }}\n\
                 \x20           }}\n"
            ));
        }
        let fallback = if fallback_error.is_none() {
            "            else -> error(\"unreachable\")\n".to_string()
        } else {
            format!(
                "            else -> return ParseResult.Err(parseError(\"{}\"))\n",
                message.replace('"', "\\\"")
            )
        };
        return format!(
            "        val __k = peekKind()\n\
             \x20       when (__k) {{\n\
             {arms}\
             {fallback}\
             \x20       }}\n"
        );
    }

    if can_use_when {
        let mut arms = String::new();
        for arm in &op.arms {
            let mut variants = BTreeSet::new();
            for tuple in &arm.when {
                if let Some(token_id) = tuple.first()
                    && let Some(kind) = terminal_map.get(token_id)
                {
                    variants.insert(kind.clone());
                }
            }
            let patterns = variants
                .into_iter()
                .map(|v| format!("TokenKind.{v}"))
                .collect::<Vec<_>>()
                .join(", ");
            let body = emit_ops(
                &arm.do_ops,
                terminal_map,
                node_kind_map,
                rule_method_map,
                lookahead_k,
            );
            arms.push_str(&format!(
                "            {patterns} -> {{\n{body}            }}\n"
            ));
        }
        let fallback = if fallback_error.is_none() {
            "            else -> error(\"unreachable\")\n".to_string()
        } else {
            format!(
                "            else -> return ParseResult.Err(parseError(\"{}\"))\n",
                message.replace('"', "\\\"")
            )
        };
        let mut out = String::new();
        if !cache_decl.is_empty() {
            out.push_str(&cache_decl);
        }
        out.push_str(&format!(
            "        when (__k) {{\n\
             {arms}\
             {fallback}\
             \x20       }}\n"
        ));
        return out;
    }

    let mut out = String::new();
    if !cache_decl.is_empty() {
        out.push_str(&cache_decl);
    }

    for (i, arm) in op.arms.iter().enumerate() {
        let condition = if decision_k > 0 {
            lookahead_condition_with(&arm.when, terminal_map, lookahead_k, true)
        } else {
            lookahead_condition(&arm.when, terminal_map, lookahead_k)
        };
        let body = emit_ops(
            &arm.do_ops,
            terminal_map,
            node_kind_map,
            rule_method_map,
            lookahead_k,
        );

        if i == 0 {
            out.push_str(&format!("        if ({condition}) {{\n{body}        }}"));
        } else {
            out.push_str(&format!(" else if ({condition}) {{\n{body}        }}"));
        }
    }

    if fallback_error.is_none() {
        out.push_str(" else {\n            error(\"unreachable\")\n        }\n");
    } else {
        out.push_str(&format!(
            " else {{\n            return ParseResult.Err(parseError(\"{}\"))\n        }}\n",
            message.replace('"', "\\\"")
        ));
    }

    out
}

/// Emit an if block for an optional op.
fn emit_optional_op(
    op: &ParserOp,
    terminal_map: &BTreeMap<String, String>,
    node_kind_map: &BTreeMap<String, String>,
    rule_method_map: &BTreeMap<String, String>,
    lookahead_k: usize,
) -> String {
    let when = op
        .arms
        .first()
        .map(|arm| arm.when.clone())
        .unwrap_or_else(|| op.when.clone());
    // Keep optional lookahead inline. Kotlin does not allow adjacent parser
    // decisions to redeclare the same cached local in one function scope.
    let condition = lookahead_condition(&when, terminal_map, lookahead_k);
    let body = if let Some(arm) = op.arms.first() {
        emit_ops(
            &arm.do_ops,
            terminal_map,
            node_kind_map,
            rule_method_map,
            lookahead_k,
        )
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
    node_kind_map: &BTreeMap<String, String>,
    rule_method_map: &BTreeMap<String, String>,
    lookahead_k: usize,
) -> String {
    let when = op
        .arms
        .first()
        .map(|arm| arm.when.clone())
        .unwrap_or_else(|| op.when.clone());
    let decision_k = when
        .iter()
        .map(|t| t.len())
        .max()
        .unwrap_or(0)
        .min(lookahead_k);
    let condition = if decision_k > 0 {
        lookahead_condition_with(&when, terminal_map, lookahead_k, true)
    } else {
        lookahead_condition(&when, terminal_map, lookahead_k)
    };
    let body = if let Some(arm) = op.arms.first() {
        emit_ops(
            &arm.do_ops,
            terminal_map,
            node_kind_map,
            rule_method_map,
            lookahead_k,
        )
    } else {
        String::new()
    };

    let needs_repeat_count = op.max.is_some() || op.min > 0;

    let max_clause = if needs_repeat_count {
        op.max
            .map(|max| format!(" && repeatCount < {max}u"))
            .unwrap_or_default()
    } else {
        String::new()
    };

    let repeat_count_decl = if needs_repeat_count {
        "        var repeatCount = 0u\n"
    } else {
        ""
    };

    let repeat_count_inc = if needs_repeat_count {
        "            repeatCount++\n"
    } else {
        ""
    };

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

    let while_cond = if decision_k > 0 {
        let cache_inner = if decision_k == 1 {
            "            val __k = peekKind()\n".to_string()
        } else {
            let mut ds = String::new();
            for o in 0..decision_k {
                ds.push_str(&format!("            val __k{} = peekKindAt({})\n", o, o));
            }
            ds
        };
        format!("run {{\n{cache_inner}{}        }}", condition)
    } else {
        condition.clone()
    };

    format!(
        "{repeat_count_decl}\
         \x20       while ({while_cond}{max_clause}) {{\n\
         {body}\
         {repeat_count_inc}\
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
    lookahead_condition_with(lookahead, terminal_map, k, false)
}

fn lookahead_condition_with(
    lookahead: &[Vec<String>],
    terminal_map: &BTreeMap<String, String>,
    k: usize,
    use_cache: bool,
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
            if let Some(token_id) = tuple.first()
                && let Some(kind) = terminal_map.get(token_id)
            {
                variants.insert(kind.clone());
            }
        }

        if variants.is_empty() {
            return "false".to_string();
        }

        let parts: Vec<String> = variants
            .into_iter()
            .map(|v| format!("TokenKind.{v}"))
            .collect();
        let name = if use_cache { "__k" } else { "peekKind()" };
        return format!("{} in setOf({})", name, parts.join(", "));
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
                .map(|(offset, kind)| {
                    let name = if use_cache {
                        format!("__k{offset}")
                    } else {
                        format!("peekKindAt({offset})")
                    };
                    format!("{} == TokenKind.{}", name, kind)
                })
                .collect();
            clauses.push(format!("({})", conjuncts.join(" && ")));
        }
    }

    if clauses.is_empty() {
        return "false".to_string();
    }

    clauses.join(" || ")
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::analyze::analyzer::Analyzer;
    use crate::canonical::canonicalizer::Canonicalizer;
    use crate::canonical::ir::{IrDocument, ParserOp, ParserOpArm};
    use crate::lower::lower::Lowerer;
    use crate::parser::parser::Parser as SurfaceParser;

    fn lower(source: &str) -> IrDocument {
        let surface = SurfaceParser::new().parse(source).unwrap();
        let ir = Canonicalizer::new("test.ehwaz", source)
            .canonicalize(surface)
            .unwrap();
        let ir = Analyzer::new().analyze(ir);
        Lowerer::new().lower(ir)
    }

    fn make_terminal_map(ir: &IrDocument) -> std::collections::BTreeMap<String, String> {
        let mut map = std::collections::BTreeMap::new();
        for terminal in &ir.lexicon.terminals {
            let name = terminal.name.clone().unwrap_or_else(|| {
                terminal
                    .id
                    .split('.')
                    .next_back()
                    .unwrap_or("anon")
                    .to_string()
            });
            map.insert(terminal.id.clone(), name);
        }
        map
    }

    fn make_node_kind_map(
        ir: &IrDocument,
        terminal_map: &std::collections::BTreeMap<String, String>,
    ) -> std::collections::BTreeMap<String, String> {
        crate::backend::kotlin::token::build_node_kind_map(ir, terminal_map)
    }

    #[test]
    fn snake_case_rule_name_extracts_tail() {
        assert_eq!(snake_case_rule_name("rule:Test.expr"), "expr");
        assert_eq!(snake_case_rule_name("rule:Test.my_rule"), "my_rule");
    }

    #[test]
    fn snake_case_rule_name_handles_no_dot() {
        assert_eq!(snake_case_rule_name("expr"), "expr");
    }

    #[test]
    fn build_rule_method_map_maps_rules_to_methods() {
        let ir = lower("%grammar Test; %start expr; expr = NUMBER; NUMBER = /[0-9]+/;");
        let map = build_rule_method_map(&ir);

        assert!(map.contains_key("rule:Test.expr"));
        assert_eq!(map.get("rule:Test.expr"), Some(&"parseExpr".to_string()));
    }

    #[test]
    fn build_rule_method_map_handles_empty_units() {
        let ir = IrDocument::new("Test");
        let map = build_rule_method_map(&ir);
        assert!(map.is_empty());
    }

    #[test]
    fn generate_parser_section_includes_core_types() {
        let ir = lower("%grammar Test; %start expr; expr = NUMBER; NUMBER = /[0-9]+/;");
        let map = make_terminal_map(&ir);
        let rule_map = build_rule_method_map(&ir);
        let node_kind_map = make_node_kind_map(&ir, &map);
        let section =
            generate_parser_section(&ir, &map, &node_kind_map, &None, false, &rule_map, false);

        assert!(section.contains("class Parser"));
        assert!(section.contains("fun fromSource"));
        assert!(section.contains("private fun resetCst"));
        assert!(section.contains("private fun peek"));
        assert!(section.contains("private fun peekKind"));
        assert!(section.contains("private fun peekKindAt"));
        assert!(section.contains("private fun isEof"));
        assert!(section.contains("private fun bump"));
        assert!(section.contains("private fun pushNode"));
        assert!(section.contains("private fun startNode"));
        assert!(section.contains("private fun finishNode"));
        assert!(section.contains("private fun expect"));
        assert!(section.contains("private fun parseError"));
        assert!(section.contains("private fun takeRoot"));
    }

    #[test]
    fn generate_parser_section_includes_parse_entry() {
        let ir = lower("%grammar Test; %start expr; expr = NUMBER; NUMBER = /[0-9]+/;");
        let map = make_terminal_map(&ir);
        let rule_map = build_rule_method_map(&ir);
        let node_kind_map = make_node_kind_map(&ir, &map);
        let section =
            generate_parser_section(&ir, &map, &node_kind_map, &None, false, &rule_map, false);

        assert!(section.contains("fun parse(): ParseResult<Cst>"));
    }

    #[test]
    fn generate_lalr_parser_reports_expected_and_found_tokens() {
        let ir = lower("%grammar Test; %type LALR; %start expr; expr = NUMBER; NUMBER = /[0-9]+/;");
        let map = make_terminal_map(&ir);
        let rule_map = build_rule_method_map(&ir);
        let node_kind_map = make_node_kind_map(&ir, &map);
        let section =
            generate_parser_section(&ir, &map, &node_kind_map, &None, false, &rule_map, false);

        assert!(section.contains("private val EXPECTED"));
        assert!(section.contains("private val CONTEXT"));
        assert!(section.contains("code = \"EHWAZ_PARSE_UNEXPECTED_TOKEN\""));
        assert!(section.contains("one of ${labels.joinToString(\", \")}"));
        assert!(section.contains("fun parseRecovering"));
        assert!(section.contains("private fun parseImpl"));
        assert!(section.contains("getOrNull(term)?.toInt() ?: 0"));
    }

    #[test]
    fn generate_parser_section_omits_parse_entry_in_lib_mode() {
        let ir = lower("%grammar Test; %start expr; expr = NUMBER; NUMBER = /[0-9]+/;");
        let map = make_terminal_map(&ir);
        let rule_map = build_rule_method_map(&ir);
        let node_kind_map = make_node_kind_map(&ir, &map);
        let section =
            generate_parser_section(&ir, &map, &node_kind_map, &None, true, &rule_map, false);

        assert!(!section.contains("fun parse(): ParseResult<Cst>"));
    }

    #[test]
    fn generate_parser_section_omits_parse_entry_when_no_start() {
        let ir = lower("%grammar Test; NUMBER = /[0-9]+/;");
        let map = make_terminal_map(&ir);
        let rule_map = build_rule_method_map(&ir);
        let node_kind_map = make_node_kind_map(&ir, &map);
        let section =
            generate_parser_section(&ir, &map, &node_kind_map, &None, false, &rule_map, false);

        assert!(!section.contains("fun parse(): ParseResult<Cst>"));
    }

    #[test]
    fn generate_parser_section_uses_entry_override() {
        let ir = lower("%grammar Test; %start expr; expr = NUMBER; NUMBER = /[0-9]+/;");
        let map = make_terminal_map(&ir);
        let rule_map = build_rule_method_map(&ir);
        let node_kind_map = make_node_kind_map(&ir, &map);
        let section = generate_parser_section(
            &ir,
            &map,
            &node_kind_map,
            &Some("rule:Test.expr".to_string()),
            false,
            &rule_map,
            false,
        );

        assert!(section.contains("fun parse(): ParseResult<Cst>"));
    }

    #[test]
    fn generate_parser_section_includes_trivia_handling() {
        let mut ir = lower("%grammar Test; %start expr; expr = NUMBER; NUMBER = /[0-9]+/;");
        if let Some(terminal) = ir.lexicon.terminals.first_mut() {
            terminal.trivia = true;
        }
        let map = make_terminal_map(&ir);
        let rule_map = build_rule_method_map(&ir);
        let node_kind_map = make_node_kind_map(&ir, &map);
        let section =
            generate_parser_section(&ir, &map, &node_kind_map, &None, false, &rule_map, false);

        assert!(section.contains("private fun isTrivia"));
        assert!(section.contains("private fun skipTrivia"));
    }

    #[test]
    fn generate_parser_section_includes_keep_trivia_constant() {
        let ir = lower("%grammar Test; %start expr; expr = NUMBER; NUMBER = /[0-9]+/;");
        let map = make_terminal_map(&ir);
        let rule_map = build_rule_method_map(&ir);
        let node_kind_map = make_node_kind_map(&ir, &map);
        let section =
            generate_parser_section(&ir, &map, &node_kind_map, &None, false, &rule_map, true);

        assert!(section.contains("const val KEEP_TRIVIA: Boolean = true"));
    }

    #[test]
    fn emit_ops_handles_start_node() {
        let ops = vec![ParserOp::start_node("test_node")];
        let map = std::collections::BTreeMap::new();
        let rule_map = std::collections::BTreeMap::new();
        let mut node_kind_map = std::collections::BTreeMap::new();
        node_kind_map.insert("test_node".to_string(), "TestNode".to_string());
        let result = emit_ops(&ops, &map, &node_kind_map, &rule_map, 1);
        assert!(result.contains("startNode(NodeKind."));
        assert!(result.contains("TestNode"));
    }

    #[test]
    fn emit_ops_handles_finish_node() {
        let ops = vec![ParserOp::finish_node()];
        let map = std::collections::BTreeMap::new();
        let rule_map = std::collections::BTreeMap::new();
        let node_kind_map = std::collections::BTreeMap::new();
        let result = emit_ops(&ops, &map, &node_kind_map, &rule_map, 1);
        assert!(result.contains("finishNode"));
    }

    #[test]
    fn emit_ops_handles_emit_token() {
        let ops = vec![ParserOp::emit_token("term:Test.NUMBER")];
        let map = std::collections::BTreeMap::new();
        let rule_map = std::collections::BTreeMap::new();
        let node_kind_map = std::collections::BTreeMap::new();
        let result = emit_ops(&ops, &map, &node_kind_map, &rule_map, 1);
        assert!(result.contains("emitToken"));
    }

    #[test]
    fn emit_ops_handles_start_field() {
        let ops = vec![ParserOp::start_field("my_field")];
        let map = std::collections::BTreeMap::new();
        let rule_map = std::collections::BTreeMap::new();
        let node_kind_map = std::collections::BTreeMap::new();
        let result = emit_ops(&ops, &map, &node_kind_map, &rule_map, 1);
        assert!(result.contains("startField"));
        assert!(result.contains("my_field"));
    }

    #[test]
    fn emit_ops_handles_finish_field() {
        let ops = vec![ParserOp::finish_field()];
        let map = std::collections::BTreeMap::new();
        let rule_map = std::collections::BTreeMap::new();
        let node_kind_map = std::collections::BTreeMap::new();
        let result = emit_ops(&ops, &map, &node_kind_map, &rule_map, 1);
        assert!(result.contains("finishField"));
    }

    #[test]
    fn emit_ops_handles_emit_op() {
        let ops = vec![ParserOp::emit_op(Some("infix".to_string()))];
        let map = std::collections::BTreeMap::new();
        let rule_map = std::collections::BTreeMap::new();
        let node_kind_map = std::collections::BTreeMap::new();
        let result = emit_ops(&ops, &map, &node_kind_map, &rule_map, 1);
        assert!(result.contains("emitOp"));
        assert!(result.contains("infix"));
    }

    #[test]
    fn emit_ops_handles_expect_with_known_terminal() {
        let ops = vec![ParserOp::expect("term:Test.NUMBER")];
        let mut map = std::collections::BTreeMap::new();
        map.insert("term:Test.NUMBER".to_string(), "Number".to_string());
        let rule_map = std::collections::BTreeMap::new();
        let node_kind_map = std::collections::BTreeMap::new();
        let result = emit_ops(&ops, &map, &node_kind_map, &rule_map, 1);
        assert!(result.contains("expect"));
        assert!(result.contains("Number"));
    }

    #[test]
    fn emit_ops_handles_expect_with_unknown_terminal() {
        let ops = vec![ParserOp::expect("term:Test.UNKNOWN")];
        let map = std::collections::BTreeMap::new();
        let rule_map = std::collections::BTreeMap::new();
        let node_kind_map = std::collections::BTreeMap::new();
        let result = emit_ops(&ops, &map, &node_kind_map, &rule_map, 1);
        assert!(result.contains("unknown terminal in expect"));
    }

    #[test]
    fn emit_ops_handles_call_with_known_rule() {
        let ops = vec![ParserOp::call("rule:Test.expr")];
        let map = std::collections::BTreeMap::new();
        let mut rule_map = std::collections::BTreeMap::new();
        rule_map.insert("rule:Test.expr".to_string(), "parseExpr".to_string());
        let node_kind_map = std::collections::BTreeMap::new();
        let result = emit_ops(&ops, &map, &node_kind_map, &rule_map, 1);
        assert!(result.contains("parseExprImpl"));
    }

    #[test]
    fn emit_ops_handles_call_with_unknown_rule() {
        let ops = vec![ParserOp::call("rule:Test.UNKNOWN")];
        let map = std::collections::BTreeMap::new();
        let rule_map = std::collections::BTreeMap::new();
        let node_kind_map = std::collections::BTreeMap::new();
        let result = emit_ops(&ops, &map, &node_kind_map, &rule_map, 1);
        assert!(result.contains("unknown rule in call"));
    }

    #[test]
    fn emit_ops_handles_error() {
        let ops = vec![ParserOp::error(vec![], "custom error")];
        let map = std::collections::BTreeMap::new();
        let rule_map = std::collections::BTreeMap::new();
        let node_kind_map = std::collections::BTreeMap::new();
        let result = emit_ops(&ops, &map, &node_kind_map, &rule_map, 1);
        assert!(result.contains("custom error"));
    }

    #[test]
    fn emit_ops_handles_choice_with_error_fallback() {
        let op = ParserOp::choice("decision:Test.x", vec![], vec![], "expected something");
        let ops = vec![op, ParserOp::error(vec![], "fallback")];
        let map = std::collections::BTreeMap::new();
        let rule_map = std::collections::BTreeMap::new();
        let node_kind_map = std::collections::BTreeMap::new();
        let result = emit_ops(&ops, &map, &node_kind_map, &rule_map, 1);
        assert!(result.contains("else"));
        assert!(result.contains("fallback"));
    }

    #[test]
    fn emit_ops_handles_choice_without_error_fallback() {
        let op = ParserOp::choice("decision:Test.x", vec![], vec![], "no viable alternative");
        let ops = vec![op];
        let map = std::collections::BTreeMap::new();
        let rule_map = std::collections::BTreeMap::new();
        let node_kind_map = std::collections::BTreeMap::new();
        let result = emit_ops(&ops, &map, &node_kind_map, &rule_map, 1);
        assert!(result.contains("unreachable"));
    }

    #[test]
    fn emit_ops_handles_optional() {
        let op = ParserOp::optional("decision:Test.x", vec![], vec![]);
        let ops = vec![op];
        let map = std::collections::BTreeMap::new();
        let rule_map = std::collections::BTreeMap::new();
        let node_kind_map = std::collections::BTreeMap::new();
        let result = emit_ops(&ops, &map, &node_kind_map, &rule_map, 1);
        assert!(result.contains("if"));
    }

    #[test]
    fn emit_ops_handles_repeat() {
        let op = ParserOp::repeat("decision:Test.x", 0, None, vec![], vec![]);
        let ops = vec![op];
        let map = std::collections::BTreeMap::new();
        let rule_map = std::collections::BTreeMap::new();
        let node_kind_map = std::collections::BTreeMap::new();
        let result = emit_ops(&ops, &map, &node_kind_map, &rule_map, 1);
        assert!(result.contains("while"));
    }

    #[test]
    fn emit_ops_handles_repeat_with_min() {
        let op = ParserOp::repeat("decision:Test.x", 2, None, vec![], vec![]);
        let ops = vec![op];
        let map = std::collections::BTreeMap::new();
        let rule_map = std::collections::BTreeMap::new();
        let node_kind_map = std::collections::BTreeMap::new();
        let result = emit_ops(&ops, &map, &node_kind_map, &rule_map, 1);
        assert!(result.contains("at least 2 repetitions"));
    }

    #[test]
    fn emit_ops_handles_repeat_with_max() {
        let op = ParserOp::repeat("decision:Test.x", 0, Some(3), vec![], vec![]);
        let ops = vec![op];
        let map = std::collections::BTreeMap::new();
        let rule_map = std::collections::BTreeMap::new();
        let node_kind_map = std::collections::BTreeMap::new();
        let result = emit_ops(&ops, &map, &node_kind_map, &rule_map, 1);
        assert!(result.contains("repeatCount < 3u"));
    }

    #[test]
    fn emit_ops_handles_unsupported_op() {
        let op = ParserOp {
            op: "unknown_op".to_string(),
            ..Default::default()
        };
        let ops = vec![op];
        let map = std::collections::BTreeMap::new();
        let rule_map = std::collections::BTreeMap::new();
        let node_kind_map = std::collections::BTreeMap::new();
        let result = emit_ops(&ops, &map, &node_kind_map, &rule_map, 1);
        assert!(result.contains("unsupported op"));
    }

    #[test]
    fn lookahead_condition_returns_false_for_empty() {
        let map = std::collections::BTreeMap::new();
        let result = lookahead_condition(&[], &map, 1);
        assert_eq!(result, "false");
    }

    #[test]
    fn lookahead_condition_returns_false_for_zero_k() {
        let map = std::collections::BTreeMap::new();
        let lookahead = vec![vec!["term:Test.NUMBER".to_string()]];
        let result = lookahead_condition(&lookahead, &map, 0);
        assert_eq!(result, "false");
    }

    #[test]
    fn lookahead_condition_handles_single_token() {
        let mut map = std::collections::BTreeMap::new();
        map.insert("term:Test.NUMBER".to_string(), "Number".to_string());
        let lookahead = vec![vec!["term:Test.NUMBER".to_string()]];
        let result = lookahead_condition(&lookahead, &map, 1);
        assert!(result.contains("Number"));
        assert!(result.contains("setOf"));
    }

    #[test]
    fn lookahead_condition_handles_multiple_variants() {
        let mut map = std::collections::BTreeMap::new();
        map.insert("term:Test.A".to_string(), "A".to_string());
        map.insert("term:Test.B".to_string(), "B".to_string());
        let lookahead = vec![
            vec!["term:Test.A".to_string()],
            vec!["term:Test.B".to_string()],
        ];
        let result = lookahead_condition(&lookahead, &map, 1);
        assert!(result.contains("TokenKind.A"));
        assert!(result.contains("TokenKind.B"));
    }

    #[test]
    fn lookahead_condition_handles_multi_token() {
        let mut map = std::collections::BTreeMap::new();
        map.insert("term:Test.A".to_string(), "A".to_string());
        map.insert("term:Test.B".to_string(), "B".to_string());
        let lookahead = vec![vec!["term:Test.A".to_string(), "term:Test.B".to_string()]];
        let result = lookahead_condition(&lookahead, &map, 2);
        assert!(result.contains("peekKindAt"));
    }

    #[test]
    fn lookahead_condition_returns_false_when_no_variants() {
        let map = std::collections::BTreeMap::new();
        let lookahead = vec![vec!["term:Test.UNKNOWN".to_string()]];
        let result = lookahead_condition(&lookahead, &map, 1);
        assert_eq!(result, "false");
    }

    #[test]
    fn lookahead_condition_caps_k_at_max() {
        let mut map = std::collections::BTreeMap::new();
        map.insert("term:Test.A".to_string(), "A".to_string());
        map.insert("term:Test.B".to_string(), "B".to_string());
        map.insert("term:Test.C".to_string(), "C".to_string());
        let lookahead = vec![vec![
            "term:Test.A".to_string(),
            "term:Test.B".to_string(),
            "term:Test.C".to_string(),
        ]];
        let result = lookahead_condition(&lookahead, &map, 2);
        assert!(result.contains("peekKindAt"));
    }

    #[test]
    fn generate_entry_fn_returns_empty_in_lib_mode() {
        let ir = lower("%grammar Test; %start expr; expr = NUMBER; NUMBER = /[0-9]+/;");
        let map = build_rule_method_map(&ir);
        let node_kind_map = std::collections::BTreeMap::new();
        let result = generate_entry_fn(&ir, &None, true, &map, &node_kind_map);
        assert_eq!(result, "");
    }

    #[test]
    fn generate_entry_fn_returns_empty_when_no_entry() {
        let ir = lower("%grammar Test; NUMBER = /[0-9]+/;");
        let map = build_rule_method_map(&ir);
        let node_kind_map = std::collections::BTreeMap::new();
        let result = generate_entry_fn(&ir, &None, false, &map, &node_kind_map);
        assert_eq!(result, "");
    }

    #[test]
    fn generate_entry_fn_returns_empty_when_entry_not_in_map() {
        let ir = lower("%grammar Test; %start expr; expr = NUMBER; NUMBER = /[0-9]+/;");
        let map = std::collections::BTreeMap::new();
        let node_kind_map = std::collections::BTreeMap::new();
        let result = generate_entry_fn(&ir, &None, false, &map, &node_kind_map);
        assert_eq!(result, "");
    }

    #[test]
    fn generate_entry_fn_generates_parse_with_entry_override() {
        let ir = lower("%grammar Test; %start expr; expr = NUMBER; NUMBER = /[0-9]+/;");
        let map = build_rule_method_map(&ir);
        let mut node_kind_map = std::collections::BTreeMap::new();
        node_kind_map.insert("expr".to_string(), "Expr".to_string());
        let result = generate_entry_fn(
            &ir,
            &Some("rule:Test.expr".to_string()),
            false,
            &map,
            &node_kind_map,
        );
        assert!(result.contains("fun parse(): ParseResult<Cst>"));
        assert!(result.contains("trailing tokens"));
    }

    #[test]
    fn generate_entry_fn_uses_short_name_override() {
        let ir = lower("%grammar Test; %start expr; expr = NUMBER; NUMBER = /[0-9]+/;");
        let map = build_rule_method_map(&ir);
        let mut node_kind_map = std::collections::BTreeMap::new();
        node_kind_map.insert("expr".to_string(), "Expr".to_string());
        let result = generate_entry_fn(&ir, &Some("expr".to_string()), false, &map, &node_kind_map);
        assert!(result.contains("fun parse(): ParseResult<Cst>"));
    }

    #[test]
    fn generate_entry_fn_uses_start_rule_when_no_override() {
        let ir = lower("%grammar Test; %start expr; expr = NUMBER; NUMBER = /[0-9]+/;");
        let map = build_rule_method_map(&ir);
        let mut node_kind_map = std::collections::BTreeMap::new();
        node_kind_map.insert("expr".to_string(), "Expr".to_string());
        let result = generate_entry_fn(&ir, &None, false, &map, &node_kind_map);
        assert!(result.contains("fun parse(): ParseResult<Cst>"));
    }

    #[test]
    fn emit_choice_op_includes_all_arms() {
        let op = ParserOp::choice(
            "decision:Test.x",
            vec![
                ParserOpArm {
                    when: vec![vec!["term:Test.A".to_string()]],
                    do_ops: vec![ParserOp::start_node("a")],
                },
                ParserOpArm {
                    when: vec![vec!["term:Test.B".to_string()]],
                    do_ops: vec![ParserOp::start_node("b")],
                },
            ],
            vec![],
            "no match",
        );
        let mut map = std::collections::BTreeMap::new();
        map.insert("term:Test.A".to_string(), "A".to_string());
        map.insert("term:Test.B".to_string(), "B".to_string());
        let rule_map = std::collections::BTreeMap::new();
        let mut node_kind_map = std::collections::BTreeMap::new();
        node_kind_map.insert("a".to_string(), "A".to_string());
        node_kind_map.insert("b".to_string(), "B".to_string());
        let result = emit_choice_op(&op, None, &map, &node_kind_map, &rule_map, 1);
        assert!(result.contains("when"));
        assert!(result.contains("TokenKind.A"));
        assert!(result.contains("TokenKind.B"));
        assert!(result.contains("unreachable"));
    }

    #[test]
    fn emit_choice_op_uses_fallback_error_message() {
        let op = ParserOp::choice("decision:Test.x", vec![], vec![], "op message");
        let fallback = ParserOp::error(vec![], "fallback message");
        let mut map = std::collections::BTreeMap::new();
        map.insert("term:Test.A".to_string(), "A".to_string());
        let rule_map = std::collections::BTreeMap::new();
        let node_kind_map = std::collections::BTreeMap::new();
        let result = emit_choice_op(&op, Some(&fallback), &map, &node_kind_map, &rule_map, 1);
        assert!(result.contains("fallback message"));
    }

    #[test]
    fn emit_optional_op_keeps_lookahead_inline() {
        let op = ParserOp::optional(
            "decision:Test.x",
            vec![vec!["term:Test.A".to_string()]],
            vec![],
        );
        let mut map = std::collections::BTreeMap::new();
        map.insert("term:Test.A".to_string(), "A".to_string());
        let rule_map = std::collections::BTreeMap::new();
        let node_kind_map = std::collections::BTreeMap::new();
        let result = emit_optional_op(&op, &map, &node_kind_map, &rule_map, 1);
        assert!(result.contains("if (peekKind() in setOf(TokenKind.A))"));
        assert!(!result.contains("val __k"));
    }

    #[test]
    fn emit_repeat_op_handles_no_max() {
        let op = ParserOp::repeat("decision:Test.x", 0, None, vec![], vec![]);
        let map = std::collections::BTreeMap::new();
        let rule_map = std::collections::BTreeMap::new();
        let node_kind_map = std::collections::BTreeMap::new();
        let result = emit_repeat_op(&op, &map, &node_kind_map, &rule_map, 1);
        assert!(result.contains("while"));
        assert!(!result.contains("repeatCount <"));
    }

    #[test]
    fn emit_repeat_op_handles_min_zero() {
        let op = ParserOp::repeat("decision:Test.x", 0, None, vec![], vec![]);
        let map = std::collections::BTreeMap::new();
        let rule_map = std::collections::BTreeMap::new();
        let node_kind_map = std::collections::BTreeMap::new();
        let result = emit_repeat_op(&op, &map, &node_kind_map, &rule_map, 1);
        assert!(!result.contains("at least 0 repetitions"));
    }
}
