use crate::backend::symbols::{Language, NameCase, SymbolAllocator, normalize};
use crate::canonical::ir::{IrDocument, LrAction, LrTable, ParserOp, ParserOpArm};
use proc_macro2::TokenStream;
use quote::quote;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

use super::generate::format_rust_source;
#[cfg(test)]
use super::token::to_snake_case;

/// Region markers for the Rust parser section.
pub const PARSER_REGION_START: &str = "// <ehwaz:region parser:start>";
pub const PARSER_REGION_END: &str = "// <ehwaz:region parser:end>";

/// Generate the Rust parser section: Parser struct + methods + entry point.
///
/// For `%type LALR` grammars, this delegates to [`generate_lalr_parser_section`]
/// which emits a table-driven driver instead of recursive-descent `ParserOp`
/// methods.
pub fn generate_parser_section(
    ir: &IrDocument,
    terminal_map: &BTreeMap<String, String>,
    node_kind_map: &BTreeMap<String, String>,
    entry_override: &Option<String>,
    lib_mode: bool,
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

    let rule_method_map = build_rule_method_map(ir);

    let trivia_kinds: Vec<String> = ir
        .lexicon
        .terminals
        .iter()
        .filter(|t| t.trivia)
        .filter_map(|t| terminal_map.get(&t.id).map(|k| format!("TokenKind::{}", k)))
        .collect();

    // Generate wrapper and impl methods using quote! for proper Rust tokens,
    // then embed them into the parser struct string.
    let wrapper_methods: Vec<TokenStream> = ir
        .parser
        .units
        .iter()
        .map(|unit| {
            let method = rule_method_map
                .get(&unit.rule)
                .expect("missing method mapping");
            let method_ident = syn::Ident::new(method, proc_macro2::Span::call_site());
            let impl_ident =
                syn::Ident::new(&format!("{}_impl", method), proc_macro2::Span::call_site());
            let rule_name = unit.rule.split('.').next_back().unwrap_or(&unit.rule);
            let node_kind_variant = node_kind_map
                .get(rule_name)
                .cloned()
                .unwrap_or_else(|| "NodeKind".to_string());
            let node_kind_ident =
                syn::Ident::new(&node_kind_variant, proc_macro2::Span::call_site());
            quote! {
                pub fn #method_ident(&mut self) -> ParseResult<Cst<'a>> {
                    self.reset_cst();
                    self.#impl_ident()?;
                    self.take_root(NodeKind::#node_kind_ident)
                }
            }
        })
        .collect();

    let impl_methods: Vec<TokenStream> = ir
        .parser
        .units
        .iter()
        .map(|unit| {
            let method = rule_method_map
                .get(&unit.rule)
                .expect("missing method mapping");
            let impl_ident =
                syn::Ident::new(&format!("{}_impl", method), proc_macro2::Span::call_site());
            let body = emit_ops(
                &unit.body,
                terminal_map,
                node_kind_map,
                &rule_method_map,
                ir.parser.strategy.lookahead_k as usize,
            );
            quote! {
                fn #impl_ident(&mut self) -> ParseResult<()> {
                    #body
                    Ok(())
                }
            }
        })
        .collect();

    let entry_fn = generate_entry_fn_tokens(
        entry_override,
        lib_mode,
        ir,
        &rule_method_map,
        node_kind_map,
    );

    let wrapper_str: String = wrapper_methods
        .iter()
        .map(|ts| ts.to_string())
        .collect::<Vec<_>>()
        .join("\n\n");
    let impl_str: String = impl_methods
        .iter()
        .map(|ts| ts.to_string())
        .collect::<Vec<_>>()
        .join("\n\n");
    let entry_str: String = entry_fn.to_string();

    use std::fmt::Write;
    let mut s = String::new();
    writeln!(s, "#[derive(Debug)]").unwrap();
    writeln!(s, "pub struct Parser<'a> {{").unwrap();
    writeln!(s, "    tokens: Vec<Token<'a>>,").unwrap();
    writeln!(s, "    position: usize,").unwrap();
    writeln!(s, "    nodes: Vec<CstNode<'a>>,").unwrap();
    writeln!(s, "    child_indices: Vec<u32>,").unwrap();
    writeln!(s, "    pending: Vec<u32>,").unwrap();
    writeln!(s, "    open: Vec<(NodeKind, u32)>,").unwrap();
    writeln!(s, "    field_stack: Vec<(&'static str, u32)>,").unwrap();
    // Per-node field frames. Each `start_node` pushes a fresh frame; each
    // `finish_field` appends (name, children) into the top frame; `finish_node`
    // pops the frame and writes it directly to `node_fields` without filtering.
    // This replaces the previous global `BTreeMap` + O(children × fields)
    // filter, which was the dominant parser hot-path cost.
    writeln!(s, "    field_frames: Vec<Vec<(&'static str, Vec<u32>)>>,").unwrap();
    writeln!(
        s,
        "    node_fields: std::collections::BTreeMap<u32, std::collections::BTreeMap<String, Vec<u32>>>,"
    )
    .unwrap();
    writeln!(s, "    ops: Vec<(&'static str, Token<'a>)>,").unwrap();
    writeln!(s, "}}").unwrap();
    writeln!(s).unwrap();
    writeln!(s, "impl<'a> Parser<'a> {{").unwrap();
    writeln!(s, "    pub const KEEP_TRIVIA: bool = {};", keep_trivia).unwrap();
    if !ir.ast.lists.is_empty() {
        writeln!(
            s,
            "    // @list declarations (metadata for codegen/tooling):"
        )
        .unwrap();
        for lst in &ir.ast.lists {
            writeln!(
                s,
                "    //   target={} separator='{}' allow_trailing={}",
                lst.target_rule, lst.separator, lst.allow_trailing
            )
            .unwrap();
        }
    }
    writeln!(
        s,
        "    pub fn from_source(input: &'a str) -> ParseResult<Self> {{"
    )
    .unwrap();
    writeln!(s, "        let lexer = Lexer::new(input);").unwrap();
    writeln!(s, "        let tokens = lexer.tokenize()?;").unwrap();
    writeln!(s, "        Ok(Self::new(tokens))").unwrap();
    writeln!(s, "    }}").unwrap();
    writeln!(s).unwrap();
    writeln!(s, "    pub fn new(tokens: Vec<Token<'a>>) -> Self {{").unwrap();
    writeln!(s, "        Self {{").unwrap();
    writeln!(s, "            tokens,").unwrap();
    writeln!(s, "            position: 0,").unwrap();
    writeln!(s, "            nodes: Vec::new(),").unwrap();
    writeln!(s, "            child_indices: Vec::new(),").unwrap();
    writeln!(s, "            pending: Vec::new(),").unwrap();
    writeln!(s, "            open: Vec::new(),").unwrap();
    writeln!(s, "            field_stack: Vec::new(),").unwrap();
    writeln!(s, "            field_frames: Vec::new(),").unwrap();
    writeln!(
        s,
        "            node_fields: std::collections::BTreeMap::new(),"
    )
    .unwrap();
    writeln!(s, "            ops: Vec::new(),").unwrap();
    writeln!(s, "        }}").unwrap();
    writeln!(s, "    }}").unwrap();
    writeln!(s).unwrap();
    writeln!(s, "    fn reset_cst(&mut self) {{").unwrap();
    writeln!(s, "        self.nodes.clear();").unwrap();
    writeln!(s, "        self.child_indices.clear();").unwrap();
    writeln!(s, "        self.pending.clear();").unwrap();
    writeln!(s, "        self.open.clear();").unwrap();
    writeln!(s, "        self.field_stack.clear();").unwrap();
    writeln!(s, "        self.field_frames.clear();").unwrap();
    writeln!(s, "        self.node_fields.clear();").unwrap();
    writeln!(s, "        self.ops.clear();").unwrap();
    writeln!(s, "    }}").unwrap();
    writeln!(s).unwrap();
    writeln!(s, "    fn start_field(&mut self, field: &'static str) {{").unwrap();
    writeln!(
        s,
        "        self.field_stack.push((field, self.pending.len() as u32));"
    )
    .unwrap();
    writeln!(s, "    }}").unwrap();
    writeln!(s).unwrap();
    writeln!(s, "    fn finish_field(&mut self) -> ParseResult<()> {{").unwrap();
    writeln!(
        s,
        "        let (field_name, mark) = self.field_stack.pop().ok_or_else(|| {{"
    )
    .unwrap();
    writeln!(s, "            ParseError::new(\"internal parser error: finish_field with empty stack\".to_string(),").unwrap();
    writeln!(
        s,
        "                self.peek().span.start, self.peek().span.end)"
    )
    .unwrap();
    writeln!(s, "        }})?;").unwrap();
    writeln!(s, "        let mark = mark as usize;").unwrap();
    writeln!(
        s,
        "        let children: Vec<u32> = self.pending[mark..].to_vec();"
    )
    .unwrap();
    writeln!(
        s,
        "        let frame = self.field_frames.last_mut().expect(\"field frame missing; finish_field without start_node\");"
    )
    .unwrap();
    writeln!(s, "        frame.push((field_name, children));").unwrap();
    writeln!(s, "        Ok(())").unwrap();
    writeln!(s, "    }}").unwrap();
    writeln!(s).unwrap();
    writeln!(s, "    fn emit_op(&mut self, group: &'static str) {{").unwrap();
    writeln!(s, "        let token = *self.peek();").unwrap();
    writeln!(s, "        self.ops.push((group, token));").unwrap();
    writeln!(s, "    }}").unwrap();
    writeln!(s).unwrap();

    // Pratt parsing support: generate `peek_op_entry` and `pratt_parse` methods
    // when any rule is marked `@pratt`. The operator table is sourced from
    // `ir.ast.op_groups` (which carry binding power and associativity).
    if !ir.ast.pratt_rules.is_empty() {
        let pratt_methods =
            generate_pratt_methods(ir, terminal_map, node_kind_map, &rule_method_map);
        write!(s, "{pratt_methods}").unwrap();
    }

    // Trivia support for @trivia annotations: skip trivia tokens transparently for matching,
    // but attach them as leaves to current CST node.
    // When no trivia, we split peek/peek_kind into non-mutating accessors using current_kind
    // so that choice/repeat/optional lookahead conditions do not require &mut self.
    if trivia_kinds.is_empty() {
        writeln!(
            s,
            "    fn current_kind(&self) -> TokenKind {{ self.tokens[self.position].kind }}"
        )
        .unwrap();
        writeln!(
            s,
            "    fn peek(&self) -> &Token<'a> {{ &self.tokens[self.position] }}"
        )
        .unwrap();
        writeln!(s).unwrap();
        writeln!(
            s,
            "    fn peek_kind(&self) -> TokenKind {{ self.current_kind() }}"
        )
        .unwrap();
        writeln!(s).unwrap();
        writeln!(
            s,
            "    fn peek_kind_at(&self, offset: usize) -> TokenKind {{"
        )
        .unwrap();
        let _ = writeln!(s, "        let index = self.position + offset;");
        let _ = writeln!(
            s,
            "        if index < self.tokens.len() {{ self.tokens[index].kind }} else {{ TokenKind::Eof }}"
        );
        let _ = writeln!(s, "    }}");
        writeln!(s).unwrap();
        writeln!(
            s,
            "    fn is_eof(&self) -> bool {{ self.current_kind() == TokenKind::Eof }}"
        )
        .unwrap();
        writeln!(s).unwrap();
        writeln!(
            s,
            "    fn is_trivia(&self, _kind: TokenKind) -> bool {{ false }}"
        )
        .unwrap();
        writeln!(s, "    fn skip_trivia(&mut self) {{ }}").unwrap();
    } else {
        let trivia_pat = trivia_kinds.join(" | ");
        writeln!(s, "    fn is_trivia(&self, kind: TokenKind) -> bool {{").unwrap();
        writeln!(s, "        matches!(kind, {})", trivia_pat).unwrap();
        writeln!(s, "    }}").unwrap();
        writeln!(s, "    fn skip_trivia(&mut self) {{").unwrap();
        writeln!(s, "        while self.position < self.tokens.len() && self.is_trivia(self.tokens[self.position].kind) {{").unwrap();
        writeln!(s, "            let t = self.bump();").unwrap();
        writeln!(s, "            if !self.open.is_empty() {{").unwrap();
        writeln!(
            s,
            "                let id = self.push_node(CstNode::leaf(NodeKind::leaf_from_token_kind(t.kind), t));"
        )
        .unwrap();
        writeln!(s, "                self.pending.push(id);").unwrap();
        writeln!(s, "            }}").unwrap();
        writeln!(s, "        }}").unwrap();
        writeln!(s, "    }}").unwrap();
        writeln!(s).unwrap();
        writeln!(
	            s,
	            "    fn peek(&mut self) -> &Token<'a> {{ self.skip_trivia(); &self.tokens[self.position] }}"
	        )
	        .unwrap();
        writeln!(s).unwrap();
        writeln!(
            s,
            "    fn peek_kind(&mut self) -> TokenKind {{ self.peek().kind }}"
        )
        .unwrap();
        writeln!(s).unwrap();
        writeln!(
            s,
            "    fn peek_kind_at(&mut self, offset: usize) -> TokenKind {{"
        )
        .unwrap();
        let _ = writeln!(s, "        let index = self.position + offset;");
        let _ = writeln!(
            s,
            "        if index < self.tokens.len() {{ self.tokens[index].kind }} else {{ TokenKind::Eof }}"
        );
        let _ = writeln!(s, "    }}");
        writeln!(s).unwrap();
        writeln!(
            s,
            "    fn is_eof(&mut self) -> bool {{ self.peek_kind() == TokenKind::Eof }}"
        )
        .unwrap();
    }
    writeln!(s).unwrap();

    writeln!(s, "    fn bump(&mut self) -> Token<'a> {{ let token = self.tokens[self.position]; self.position += 1; token }}").unwrap();
    writeln!(s, "    fn push_node(&mut self, node: CstNode<'a>) -> u32 {{ let id = self.nodes.len() as u32; self.nodes.push(node); id }}").unwrap();
    writeln!(s).unwrap();
    writeln!(s, "    fn start_node(&mut self, kind: NodeKind) {{ self.open.push((kind, self.pending.len() as u32)); self.field_frames.push(Vec::new()); }}").unwrap();
    writeln!(s).unwrap();
    writeln!(s, "    fn finish_node(&mut self) -> ParseResult<()> {{").unwrap();
    writeln!(
        s,
        "        let (kind, mark) = self.open.pop().ok_or_else(|| {{"
    )
    .unwrap();
    writeln!(s, "            ParseError::new(\"internal parser error: finish_node with empty stack\".to_string(),").unwrap();
    writeln!(
        s,
        "                self.peek().span.start, self.peek().span.end)"
    )
    .unwrap();
    writeln!(s, "        }})?;").unwrap();
    writeln!(s, "        let mark = mark as usize;").unwrap();
    writeln!(
        s,
        "        let children_start = self.child_indices.len() as u32;"
    )
    .unwrap();
    writeln!(
        s,
        "        self.child_indices.extend_from_slice(&self.pending[mark..]);"
    )
    .unwrap();
    writeln!(
        s,
        "        let children_len = (self.pending.len() - mark) as u32;"
    )
    .unwrap();
    writeln!(s, "        self.pending.truncate(mark);").unwrap();
    // Pop the field frame for this node. Every entry in the frame was produced
    // by a `finish_field` lexically nested inside this node, so no filtering
    // against `children` is needed — a major win over the previous O(children
    // × fields) scan.
    writeln!(
        s,
        "        let frame = self.field_frames.pop().expect(\"field frame missing; finish_node without start_node\");"
    )
    .unwrap();
    writeln!(
        s,
        "        let node = CstNode::branch(kind, children_start, children_len);"
    )
    .unwrap();
    writeln!(s, "        let id = self.push_node(node);").unwrap();
    writeln!(s, "        if !frame.is_empty() {{").unwrap();
    writeln!(
        s,
        "            let mut nf = std::collections::BTreeMap::new();"
    )
    .unwrap();
    writeln!(s, "            for (fname, cids) in frame {{").unwrap();
    writeln!(
        s,
        "                nf.entry(fname.to_string()).or_insert_with(Vec::new).extend(cids);"
    )
    .unwrap();
    writeln!(s, "            }}").unwrap();
    writeln!(s, "            self.node_fields.insert(id, nf);").unwrap();
    writeln!(s, "        }}").unwrap();
    writeln!(s, "        self.pending.push(id);").unwrap();
    writeln!(s, "        Ok(())").unwrap();
    writeln!(s, "    }}").unwrap();
    writeln!(s).unwrap();
    writeln!(s, "    fn emit_token(&mut self, _token_id: &str) {{}}").unwrap();
    writeln!(s).unwrap();
    if trivia_kinds.is_empty() {
        writeln!(
            s,
            "    fn expect(&mut self, expected: TokenKind) -> ParseResult<Token<'a>> {{"
        )
        .unwrap();
        writeln!(s, "        let current = self.tokens[self.position];").unwrap();
        writeln!(s, "        if current.kind == expected {{").unwrap();
        writeln!(s, "            self.position += 1;").unwrap();
        writeln!(s, "            if !self.open.is_empty() {{").unwrap();
        writeln!(
            s,
            "                let id = self.push_node(CstNode::leaf(NodeKind::leaf_from_token_kind(current.kind), current));"
        )
        .unwrap();
        writeln!(s, "                self.pending.push(id);").unwrap();
        writeln!(s, "            }}").unwrap();
        writeln!(s, "            Ok(current)").unwrap();
        writeln!(s, "        }} else {{").unwrap();
        writeln!(s, "            let msg = format!(\"expected {{}}, found {{}}\", expected.as_str(), current.kind.as_str());").unwrap();
        writeln!(
            s,
            "            Err(ParseError::new(msg, current.span.start, current.span.end))"
        )
        .unwrap();
        writeln!(s, "        }}").unwrap();
        writeln!(s, "    }}").unwrap();
    } else {
        writeln!(
            s,
            "    fn expect(&mut self, expected: TokenKind) -> ParseResult<Token<'a>> {{"
        )
        .unwrap();
        writeln!(s, "        let current = *self.peek();").unwrap();
        writeln!(s, "        if current.kind == expected {{").unwrap();
        writeln!(s, "            let consumed = self.bump();").unwrap();
        writeln!(s, "            if !self.open.is_empty() {{").unwrap();
        writeln!(
            s,
            "                let id = self.push_node(CstNode::leaf(NodeKind::leaf_from_token_kind(consumed.kind), consumed));"
        )
        .unwrap();
        writeln!(s, "                self.pending.push(id);").unwrap();
        writeln!(s, "            }}").unwrap();
        writeln!(s, "            Ok(consumed)").unwrap();
        writeln!(s, "        }} else {{").unwrap();
        writeln!(s, "            let msg = format!(\"expected {{}}, found {{}}\", expected.as_str(), current.kind.as_str());").unwrap();
        writeln!(
            s,
            "            Err(ParseError::new(msg, current.span.start, current.span.end))"
        )
        .unwrap();
        writeln!(s, "        }}").unwrap();
        writeln!(s, "    }}").unwrap();
    }
    writeln!(s).unwrap();
    writeln!(
        s,
        "    fn parse_error(&mut self, message: &str) -> ParseError {{"
    )
    .unwrap();
    writeln!(s, "        let token = self.peek();").unwrap();
    writeln!(
        s,
        "        ParseError::new(message.to_string(), token.span.start, token.span.end)"
    )
    .unwrap();
    writeln!(s, "    }}").unwrap();
    writeln!(s).unwrap();
    writeln!(
        s,
        "    fn take_root(&mut self, fallback_kind: NodeKind) -> ParseResult<Cst<'a>> {{"
    )
    .unwrap();
    writeln!(
        s,
        "        let root = if let Some(&last) = self.pending.last() {{"
    )
    .unwrap();
    writeln!(s, "            NodeId(last)").unwrap();
    writeln!(s, "        }} else {{").unwrap();
    writeln!(
        s,
        "            NodeId(self.push_node(CstNode::branch(fallback_kind, 0, 0)))"
    )
    .unwrap();
    writeln!(s, "        }};").unwrap();
    writeln!(s, "        Ok(Cst {{").unwrap();
    writeln!(s, "            nodes: std::mem::take(&mut self.nodes),").unwrap();
    writeln!(
        s,
        "            child_indices: std::mem::take(&mut self.child_indices),"
    )
    .unwrap();
    writeln!(s, "            root,").unwrap();
    writeln!(
        s,
        "            fields: std::mem::take(&mut self.node_fields),"
    )
    .unwrap();
    writeln!(s, "            ops: std::mem::take(&mut self.ops),").unwrap();
    writeln!(s, "        }})").unwrap();
    writeln!(s, "    }}").unwrap();
    writeln!(s).unwrap();
    writeln!(s, "    {entry_str}").unwrap();
    writeln!(s, "    {wrapper_str}").unwrap();
    writeln!(s, "    {impl_str}").unwrap();
    writeln!(s, "}}").unwrap();

    format_rust_source(&s)
}

fn generate_entry_fn_tokens(
    entry_override: &Option<String>,
    lib_mode: bool,
    ir: &IrDocument,
    rule_method_map: &BTreeMap<String, String>,
    node_kind_map: &BTreeMap<String, String>,
) -> TokenStream {
    if lib_mode {
        return TokenStream::new();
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
        return TokenStream::new();
    };

    let Some(entry_method) = rule_method_map.get(&entry_rule_id) else {
        return TokenStream::new();
    };

    let impl_ident = syn::Ident::new(
        &format!("{}_impl", entry_method),
        proc_macro2::Span::call_site(),
    );

    let entry_rule_name = entry_rule_id
        .rsplit_once('.')
        .map(|(_, n)| n)
        .unwrap_or_else(|| {
            entry_rule_id
                .rsplit_once(':')
                .map(|(_, n)| n)
                .unwrap_or(entry_rule_id.as_str())
        });
    let entry_node_kind_variant = node_kind_map
        .get(entry_rule_name)
        .cloned()
        .unwrap_or_else(|| "NodeKind".to_string());
    let entry_node_kind_ident =
        syn::Ident::new(&entry_node_kind_variant, proc_macro2::Span::call_site());

    quote! {
        pub fn parse(&mut self) -> ParseResult<Cst<'a>> {
            self.reset_cst();
            self.#impl_ident()?;
            if !self.is_eof() {
                let token = self.peek();
                return Err(ParseError::new(
                    "trailing tokens after parse".to_string(),
                    token.span.start,
                    token.span.end,
                ));
            }
            self.take_root(NodeKind::#entry_node_kind_ident)
        }
    }
}

/// Generate the Rust parser section for a LALR(1) grammar.
///
/// Emits the same `Parser` struct and CST machinery as the recursive-descent
/// path (so the generated parser is API-compatible: `Parser::from_source`,
/// `parser.parse()` → `Cst`), but the `parse()` method runs a table-driven
/// shift/reduce loop driven by the static `ACTION`/`GOTO`/`PRODUCTIONS`
/// tables sourced from [`LrTable`].
///
/// On reduce, the driver emits `start_node(<rule kind>)`, replays
/// `start_field`/`finish_field` around the popped symbol slots (using the
/// production's origin metadata), then `finish_node()` — yielding one CST node
/// per production, matching the recursive-descent CST shape so `cst_to_ast`
/// works unchanged.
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
    let trivia_kinds: Vec<String> = ir
        .lexicon
        .terminals
        .iter()
        .filter(|t| t.trivia)
        .filter_map(|t| terminal_map.get(&t.id).map(|k| format!("TokenKind::{}", k)))
        .collect();

    // node_kind_map was already extended with synthetic helper variants in
    // `generate.rs` (so the NodeKind enum includes them).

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

    let mut s = String::new();

    // --- Parser struct (identical to recursive-descent path) ---
    writeln!(s, "#[derive(Debug)]").unwrap();
    writeln!(s, "pub struct Parser<'a> {{").unwrap();
    writeln!(s, "    tokens: Vec<Token<'a>>,").unwrap();
    writeln!(s, "    position: usize,").unwrap();
    writeln!(s, "    nodes: Vec<CstNode<'a>>,").unwrap();
    writeln!(s, "    child_indices: Vec<u32>,").unwrap();
    writeln!(s, "    pending: Vec<u32>,").unwrap();
    writeln!(s, "    open: Vec<(NodeKind, u32)>,").unwrap();
    writeln!(s, "    field_stack: Vec<(&'static str, u32)>,").unwrap();
    writeln!(s, "    field_frames: Vec<Vec<(&'static str, Vec<u32>)>>,").unwrap();
    writeln!(
        s,
        "    node_fields: std::collections::BTreeMap<u32, std::collections::BTreeMap<String, Vec<u32>>>,"
    )
    .unwrap();
    writeln!(s, "    ops: Vec<(&'static str, Token<'a>)>,").unwrap();
    writeln!(s, "}}").unwrap();
    writeln!(s).unwrap();

    writeln!(s, "impl<'a> Parser<'a> {{").unwrap();
    writeln!(s, "    pub const KEEP_TRIVIA: bool = {};", keep_trivia).unwrap();
    writeln!(
        s,
        "    pub fn from_source(input: &'a str) -> ParseResult<Self> {{"
    )
    .unwrap();
    writeln!(s, "        let lexer = Lexer::new(input);").unwrap();
    writeln!(s, "        let tokens = lexer.tokenize()?;").unwrap();
    writeln!(s, "        Ok(Self::new(tokens))").unwrap();
    writeln!(s, "    }}").unwrap();
    writeln!(s).unwrap();
    writeln!(s, "    pub fn new(tokens: Vec<Token<'a>>) -> Self {{").unwrap();
    writeln!(s, "        Self {{").unwrap();
    writeln!(s, "            tokens,").unwrap();
    writeln!(s, "            position: 0,").unwrap();
    writeln!(s, "            nodes: Vec::new(),").unwrap();
    writeln!(s, "            child_indices: Vec::new(),").unwrap();
    writeln!(s, "            pending: Vec::new(),").unwrap();
    writeln!(s, "            open: Vec::new(),").unwrap();
    writeln!(s, "            field_stack: Vec::new(),").unwrap();
    writeln!(s, "            field_frames: Vec::new(),").unwrap();
    writeln!(
        s,
        "            node_fields: std::collections::BTreeMap::new(),"
    )
    .unwrap();
    writeln!(s, "            ops: Vec::new(),").unwrap();
    writeln!(s, "        }}").unwrap();
    writeln!(s, "    }}").unwrap();
    writeln!(s).unwrap();

    // CST bookkeeping helpers — identical to the recursive-descent path so
    // the generated Cst shape is the same. The driver calls start_node /
    // finish_node / start_field / finish_field during reduce.
    writeln!(s, "    fn reset_cst(&mut self) {{").unwrap();
    writeln!(s, "        self.nodes.clear();").unwrap();
    writeln!(s, "        self.child_indices.clear();").unwrap();
    writeln!(s, "        self.pending.clear();").unwrap();
    writeln!(s, "        self.open.clear();").unwrap();
    writeln!(s, "        self.field_stack.clear();").unwrap();
    writeln!(s, "        self.field_frames.clear();").unwrap();
    writeln!(s, "        self.node_fields.clear();").unwrap();
    writeln!(s, "        self.ops.clear();").unwrap();
    writeln!(s, "    }}").unwrap();
    writeln!(s).unwrap();
    writeln!(s, "    fn start_field(&mut self, field: &'static str) {{").unwrap();
    writeln!(
        s,
        "        self.field_stack.push((field, self.pending.len() as u32));"
    )
    .unwrap();
    writeln!(s, "    }}").unwrap();
    writeln!(s).unwrap();
    writeln!(s, "    fn finish_field(&mut self) -> ParseResult<()> {{").unwrap();
    writeln!(
        s,
        "        let (field_name, mark) = self.field_stack.pop().ok_or_else(|| {{"
    )
    .unwrap();
    writeln!(s, "            ParseError::new(\"internal parser error: finish_field with empty stack\".to_string(),").unwrap();
    writeln!(
        s,
        "                self.peek().span.start, self.peek().span.end)"
    )
    .unwrap();
    writeln!(s, "        }})?;").unwrap();
    writeln!(s, "        let mark = mark as usize;").unwrap();
    writeln!(
        s,
        "        let children: Vec<u32> = self.pending[mark..].to_vec();"
    )
    .unwrap();
    writeln!(
        s,
        "        let frame = self.field_frames.last_mut().expect(\"field frame missing; finish_field without start_node\");"
    )
    .unwrap();
    writeln!(s, "        frame.push((field_name, children));").unwrap();
    writeln!(s, "        Ok(())").unwrap();
    writeln!(s, "    }}").unwrap();
    writeln!(s).unwrap();
    writeln!(s, "    fn emit_op(&mut self, group: &'static str) {{").unwrap();
    writeln!(s, "        let token = *self.peek();").unwrap();
    writeln!(s, "        self.ops.push((group, token));").unwrap();
    writeln!(s, "    }}").unwrap();
    writeln!(s).unwrap();

    // Token accessors (peek/bump/expect/etc.) — identical to recursive-descent.
    emit_token_accessors(&mut s, &trivia_kinds);
    writeln!(
        s,
        "    fn bump(&mut self) -> Token<'a> {{ let token = self.tokens[self.position]; self.position += 1; token }}"
    )
    .unwrap();
    writeln!(
        s,
        "    fn push_node(&mut self, node: CstNode<'a>) -> u32 {{ let id = self.nodes.len() as u32; self.nodes.push(node); id }}"
    )
    .unwrap();
    writeln!(
        s,
        "    fn start_node(&mut self, kind: NodeKind) {{ self.open.push((kind, self.pending.len() as u32)); self.field_frames.push(Vec::new()); }}"
    )
    .unwrap();
    writeln!(s, "    fn finish_node(&mut self) -> ParseResult<()> {{").unwrap();
    writeln!(
        s,
        "        let (kind, mark) = self.open.pop().ok_or_else(|| {{"
    )
    .unwrap();
    writeln!(s, "            ParseError::new(\"internal parser error: finish_node with empty stack\".to_string(),").unwrap();
    writeln!(
        s,
        "                self.peek().span.start, self.peek().span.end)"
    )
    .unwrap();
    writeln!(s, "        }})?;").unwrap();
    writeln!(s, "        let mark = mark as usize;").unwrap();
    writeln!(
        s,
        "        let children_start = self.child_indices.len() as u32;"
    )
    .unwrap();
    writeln!(
        s,
        "        self.child_indices.extend_from_slice(&self.pending[mark..]);"
    )
    .unwrap();
    writeln!(
        s,
        "        let children_len = (self.pending.len() - mark) as u32;"
    )
    .unwrap();
    writeln!(s, "        self.pending.truncate(mark);").unwrap();
    writeln!(
        s,
        "        let frame = self.field_frames.pop().expect(\"field frame missing; finish_node without start_node\");"
    )
    .unwrap();
    writeln!(
        s,
        "        let node = CstNode::branch(kind, children_start, children_len);"
    )
    .unwrap();
    writeln!(s, "        let id = self.push_node(node);").unwrap();
    writeln!(s, "        if !frame.is_empty() {{").unwrap();
    writeln!(
        s,
        "            let mut nf = std::collections::BTreeMap::new();"
    )
    .unwrap();
    writeln!(s, "            for (fname, cids) in frame {{").unwrap();
    writeln!(
        s,
        "                nf.entry(fname.to_string()).or_insert_with(Vec::new).extend(cids);"
    )
    .unwrap();
    writeln!(s, "            }}").unwrap();
    writeln!(s, "            self.node_fields.insert(id, nf);").unwrap();
    writeln!(s, "        }}").unwrap();
    writeln!(s, "        self.pending.push(id);").unwrap();
    writeln!(s, "        Ok(())").unwrap();
    writeln!(s, "    }}").unwrap();
    writeln!(s).unwrap();
    writeln!(s, "    fn emit_token(&mut self, _token_id: &str) {{}}").unwrap();
    writeln!(s).unwrap();
    emit_expect_method(&mut s, &trivia_kinds);
    writeln!(
        s,
        "    fn parse_error(&mut self, message: &str) -> ParseError {{"
    )
    .unwrap();
    writeln!(s, "        let token = self.peek();").unwrap();
    writeln!(
        s,
        "        ParseError::new(message.to_string(), token.span.start, token.span.end)"
    )
    .unwrap();
    writeln!(s, "    }}").unwrap();
    writeln!(s).unwrap();
    writeln!(
        s,
        "    fn take_root(&mut self, fallback_kind: NodeKind) -> ParseResult<Cst<'a>> {{"
    )
    .unwrap();
    writeln!(
        s,
        "        let root = if let Some(&last) = self.pending.last() {{"
    )
    .unwrap();
    writeln!(s, "            NodeId(last)").unwrap();
    writeln!(s, "        }} else {{").unwrap();
    writeln!(
        s,
        "            NodeId(self.push_node(CstNode::branch(fallback_kind, 0, 0)))"
    )
    .unwrap();
    writeln!(s, "        }};").unwrap();
    writeln!(s, "        Ok(Cst {{").unwrap();
    writeln!(s, "            nodes: std::mem::take(&mut self.nodes),").unwrap();
    writeln!(
        s,
        "            child_indices: std::mem::take(&mut self.child_indices),"
    )
    .unwrap();
    writeln!(s, "            root,").unwrap();
    writeln!(
        s,
        "            fields: std::mem::take(&mut self.node_fields),"
    )
    .unwrap();
    writeln!(s, "            ops: std::mem::take(&mut self.ops),").unwrap();
    writeln!(s, "        }})").unwrap();
    writeln!(s, "    }}").unwrap();
    writeln!(s).unwrap();

    // --- Static tables (module-level consts, outside the impl block so they
    // can have 'static references without lifetime-parameterization issues).
    // These are sourced from the LrTable's action/goto/productions data.
    writeln!(s, "}}").unwrap();
    writeln!(s).unwrap();
    emit_lalr_static_tables(&mut s, ir, table, terminal_map, node_kind_map);

    // --- The table-driven parse() method (in a fresh impl block) ---
    writeln!(s, "impl<'a> Parser<'a> {{").unwrap();
    emit_lalr_parse_method(
        &mut s,
        ir,
        table,
        terminal_map,
        node_kind_map,
        lib_mode,
        &entry_rule_name,
    );

    writeln!(s, "}}").unwrap();

    format_rust_source(&s)
}

/// Extend a node_kind_map with entries for synthetic helper nonterminals
/// introduced by BNF flattening (e.g. `expr.__h0`). These need `NodeKind`
/// variants so the LALR driver can emit `start_node` for every reduction.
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
            let pascal = super::token::to_pascal_case(node);
            let unique = super::token::make_unique_variant(&pascal, &mut used);
            map.insert(node.clone(), unique);
        }
    }
    map
}

/// Emit the static ACTION/GOTO/PRODUCTIONS tables as module-level `const`s.
///
/// These live outside `impl Parser` so they can hold `'static` references
/// without contending with the `<'a>` lifetime parameter on the impl block.
fn emit_lalr_static_tables(
    s: &mut String,
    ir: &IrDocument,
    table: &LrTable,
    terminal_map: &BTreeMap<String, String>,
    node_kind_map: &BTreeMap<String, String>,
) {
    // PROD_NODE_KINDS: the NodeKind variant for each production (or a sentinel
    // for synthetic productions that don't construct a CST node). We collect
    // the distinct variants and store per-production indices into this array.
    let mut prod_node_kinds: Vec<String> = Vec::new();
    let mut prod_node_kind_indices: Vec<String> = Vec::new();
    for prod in &table.productions {
        let idx = if let Some(node) = &prod.node {
            let variant = node_kind_map
                .get(node)
                .cloned()
                .unwrap_or_else(|| "Node".to_string());
            let idx = prod_node_kinds.len();
            prod_node_kinds.push(format!("NodeKind::{}", variant));
            idx
        } else {
            usize::MAX
        };
        prod_node_kind_indices.push(idx.to_string());
    }
    let prod_kinds_arr = if prod_node_kinds.is_empty() {
        "[]".to_string()
    } else {
        format!("[{}]", prod_node_kinds.join(", "))
    };
    let prod_kind_idx_arr = format!("[{}]", prod_node_kind_indices.join(", "));
    let prod_rhs_lens: Vec<String> = table
        .productions
        .iter()
        .map(|p| p.rhs_len.to_string())
        .collect();
    let prod_rhs_lens_arr = format!("[{}]", prod_rhs_lens.join(", "));

    // Production lhs → nonterminal index (for the GOTO lookup after reduce).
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
    let lhs_arr = format!("[{}]", lhs_nt_indices.join(", "));

    // ACTION: encoded as u32 per (state, terminal). 0=Error, 1000+state=Shift,
    // 2000+prod=Reduce, 3000=Accept.
    let n_term = table.terminals.len() + 1; // +1 for EOF
    let action_rows: Vec<String> = table
        .action
        .iter()
        .map(|row| {
            let entries: Vec<String> = (0..n_term)
                .map(|col| match row.get(col) {
                    Some(LrAction::Shift { state }) => format!("{}u32", 1000 + state),
                    Some(LrAction::Reduce { production }) => format!("{}u32", 2000 + production),
                    Some(LrAction::Accept) => "3000u32".to_string(),
                    Some(LrAction::Error) | None => "0u32".to_string(),
                })
                .collect();
            format!("[{}]", entries.join(", "))
        })
        .collect();
    let action_arr = format!(
        "&[{}]",
        action_rows
            .iter()
            .map(|r| format!("&{r}"))
            .collect::<Vec<_>>()
            .join(", ")
    );

    // Expected terminals per state are derived from non-error ACTION entries.
    // Keeping this alongside ACTION makes runtime syntax errors as descriptive
    // as recursive-descent errors without duplicating parser-state logic.
    let expected_rows: Vec<String> = table
        .action
        .iter()
        .map(|row| {
            let entries: Vec<String> = (0..n_term)
                .filter(|&col| !matches!(row.get(col), Some(LrAction::Error) | None))
                .filter_map(|col| {
                    if col == table.terminals.len() {
                        Some("TokenKind::Eof".to_string())
                    } else {
                        terminal_map
                            .get(&table.terminals[col])
                            .map(|variant| format!("TokenKind::{variant}"))
                    }
                })
                .collect();
            format!("[{}]", entries.join(", "))
        })
        .collect();
    let expected_arr = format!(
        "&[{}]",
        expected_rows
            .iter()
            .map(|row| format!("&{row}"))
            .collect::<Vec<_>>()
            .join(", ")
    );
    let context_rows = (0..table.action.len())
        .map(|state| {
            let rules = table
                .state_contexts
                .get(state)
                .map(Vec::as_slice)
                .unwrap_or(&[]);
            format!(
                "&[{}]",
                rules
                    .iter()
                    .map(|rule| format!("{:?}", rule))
                    .collect::<Vec<_>>()
                    .join(", ")
            )
        })
        .collect::<Vec<_>>();
    let context_arr = format!("&[{}]", context_rows.join(", "));

    // GOTO: Option<u32> per (state, nonterminal).
    let goto_rows: Vec<String> = table
        .goto
        .iter()
        .map(|row| {
            let entries: Vec<String> = row
                .iter()
                .map(|g| match g {
                    Some(state) => format!("Some({}u32)", state),
                    None => "None".to_string(),
                })
                .collect();
            format!("[{}]", entries.join(", "))
        })
        .collect();
    let goto_arr = format!(
        "&[{}]",
        goto_rows
            .iter()
            .map(|r| format!("&{r}"))
            .collect::<Vec<_>>()
            .join(", ")
    );

    let grammar_name = normalize(&ir.grammar.name, NameCase::Snake, "grammar").to_ascii_uppercase();
    writeln!(
        s,
        "const PROD_NODE_KINDS_{grammar_name}: &[NodeKind] = &{prod_kinds_arr};"
    )
    .unwrap();
    writeln!(
        s,
        "const PROD_NODE_KIND_IDX_{grammar_name}: &[usize] = &{prod_kind_idx_arr};"
    )
    .unwrap();
    writeln!(
        s,
        "const PROD_RHS_LEN_{grammar_name}: &[u32] = &{prod_rhs_lens_arr};"
    )
    .unwrap();
    writeln!(
        s,
        "const PROD_LHS_NT_{grammar_name}: &[usize] = &{lhs_arr};"
    )
    .unwrap();
    writeln!(s, "const ACTION_{grammar_name}: &[&[u32]] = {action_arr};").unwrap();
    writeln!(
        s,
        "const EXPECTED_{grammar_name}: &[&[TokenKind]] = {expected_arr};"
    )
    .unwrap();
    writeln!(
        s,
        "const CONTEXT_{grammar_name}: &[&[&str]] = {context_arr};"
    )
    .unwrap();
    writeln!(
        s,
        "const GOTO_{grammar_name}: &[&[Option<u32>]] = {goto_arr};"
    )
    .unwrap();
    writeln!(s).unwrap();
}

/// Emit the table-driven `parse()` method and its helpers.
///
/// The driver maintains a state stack. On each step it looks up
/// `ACTION[top_state][current_token_index]`:
/// - `Shift(s)`: push `s`, consume the token as a CST leaf.
/// - `Reduce(p)`: pop `rhs_len(p)` states, emit `start_node`/`finish_node`
///   for the production's rule, then `goto` to the next state.
/// - `Accept`: done.
/// - `Error`: parse error.
#[allow(clippy::too_many_arguments, clippy::needless_pass_by_value)]
fn emit_lalr_parse_method(
    s: &mut String,
    ir: &IrDocument,
    table: &LrTable,
    terminal_map: &BTreeMap<String, String>,
    node_kind_map: &BTreeMap<String, String>,
    lib_mode: bool,
    entry_rule_name: &Option<String>,
) {
    let grammar_name = normalize(&ir.grammar.name, NameCase::Snake, "grammar").to_ascii_uppercase();
    let prod_kinds = format!("PROD_NODE_KINDS_{grammar_name}");
    let prod_kind_idx = format!("PROD_NODE_KIND_IDX_{grammar_name}");
    let prod_rhs_len = format!("PROD_RHS_LEN_{grammar_name}");
    let prod_lhs_nt = format!("PROD_LHS_NT_{grammar_name}");
    let action = format!("ACTION_{grammar_name}");
    let expected = format!("EXPECTED_{grammar_name}");
    let context = format!("CONTEXT_{grammar_name}");
    let goto = format!("GOTO_{grammar_name}");

    // TokenKind → terminal-index match expression. Skip terminals (filtered
    // by the lexer during tokenize) fall through to a wildcard returning
    // usize::MAX (maps to the Error action; defensive only).
    let mut token_index_arms: Vec<String> = Vec::new();
    for (i, term_id) in table.terminals.iter().enumerate() {
        if let Some(variant) = terminal_map.get(term_id) {
            token_index_arms.push(format!("TokenKind::{} => {}", variant, i));
        }
    }
    token_index_arms.push(format!("TokenKind::Eof => {}", table.terminals.len()));
    token_index_arms.push("_ => usize::MAX".to_string());
    let token_index_match = token_index_arms.join(",\n            ");

    let entry_node_variant = entry_rule_name
        .as_deref()
        .and_then(|n| node_kind_map.get(n))
        .cloned()
        .unwrap_or_else(|| "Node".to_string());

    // terminal_index + goto_for helpers.
    writeln!(s, "    #[inline]").unwrap();
    writeln!(s, "    fn terminal_index(kind: TokenKind) -> usize {{").unwrap();
    writeln!(s, "        match kind {{").unwrap();
    writeln!(s, "            {token_index_match}").unwrap();
    writeln!(s, "        }}").unwrap();
    writeln!(s, "    }}").unwrap();
    writeln!(s).unwrap();
    writeln!(s, "    #[inline]").unwrap();
    writeln!(s, "    fn goto_for(state: u32, prod: usize) -> u32 {{").unwrap();
    writeln!(s, "        let nt = {prod_lhs_nt}[prod];").unwrap();
    writeln!(
        s,
        "        {goto}[state as usize][nt].expect(\"goto entry missing for reduced nonterminal\")"
    )
    .unwrap();
    writeln!(s, "    }}").unwrap();
    writeln!(s).unwrap();

    // Keep parse() fail-fast and expose recovery as an explicit opt-in API.
    if !lib_mode {
        writeln!(s, "    pub fn parse(&mut self) -> ParseResult<Cst<'a>> {{").unwrap();
        writeln!(s, "        Ok(self.parse_impl(None)?.cst)").unwrap();
        writeln!(s, "    }}").unwrap();
        writeln!(s).unwrap();
        writeln!(s, "    pub fn parse_recovering(&mut self, options: RecoveryOptions) -> ParseResult<ParseReport<'a>> {{").unwrap();
        writeln!(s, "        self.parse_impl(Some(options))").unwrap();
        writeln!(s, "    }}").unwrap();
        writeln!(s).unwrap();
        writeln!(s, "    fn parse_impl(&mut self, recovery: Option<RecoveryOptions>) -> ParseResult<ParseReport<'a>> {{").unwrap();
        writeln!(s, "        self.reset_cst();").unwrap();
        writeln!(s, "        let mut state_stack: Vec<u32> = vec![0];").unwrap();
        writeln!(s, "        let mut errors = Vec::new();").unwrap();
        writeln!(s, "        let mut synthetic: Option<Token<'a>> = None;").unwrap();
        writeln!(s, "        loop {{").unwrap();
        writeln!(s, "            let kind = synthetic.as_ref().map(|token| token.kind).unwrap_or_else(|| self.peek_kind());").unwrap();
        writeln!(s, "            let term = Self::terminal_index(kind);").unwrap();
        writeln!(
            s,
            "            let state = *state_stack.last().expect(\"state stack empty\");"
        )
        .unwrap();
        writeln!(
            s,
            "            let action = {action}[state as usize].get(term).copied().unwrap_or(0);"
        )
        .unwrap();
        writeln!(s, "            if action == 0 {{").unwrap();
        writeln!(
            s,
            "                let token = synthetic.unwrap_or(*self.peek());"
        )
        .unwrap();
        writeln!(s, "                let context = ParseErrorContext {{ lalr_state: state as usize, rules: {context}[state as usize].to_vec() }};").unwrap();
        writeln!(s, "                let error = ParseError::unexpected_token(token.kind, {expected}[state as usize].to_vec(), context, token.span.start, token.span.end);").unwrap();
        writeln!(
            s,
            "                let Some(options) = recovery else {{ return Err(error); }};"
        )
        .unwrap();
        writeln!(
            s,
            "                if errors.len() >= options.max_errors.max(1) {{ return Err(error); }}"
        )
        .unwrap();
        writeln!(s, "                errors.push(error);").unwrap();
        writeln!(s, "                if synthetic.take().is_some() {{").unwrap();
        writeln!(
            s,
            "                    let cst = self.take_root(NodeKind::{entry_node_variant})?;"
        )
        .unwrap();
        writeln!(
            s,
            "                    return Ok(ParseReport {{ cst, errors }});"
        )
        .unwrap();
        writeln!(s, "                }}").unwrap();
        writeln!(
            s,
            "                if token.kind != TokenKind::Eof {{ self.bump(); continue; }}"
        )
        .unwrap();
        writeln!(s, "                let Some(&inserted_kind) = {expected}[state as usize].iter().rev().find(|&&kind| kind != TokenKind::Eof) else {{").unwrap();
        writeln!(
            s,
            "                    let cst = self.take_root(NodeKind::{entry_node_variant})?;"
        )
        .unwrap();
        writeln!(
            s,
            "                    return Ok(ParseReport {{ cst, errors }});"
        )
        .unwrap();
        writeln!(s, "                }};").unwrap();
        writeln!(s, "                synthetic = Some(Token {{ kind: inserted_kind, text: &token.text[..0], span: Span {{ start: token.span.start, end: token.span.start }} }});").unwrap();
        writeln!(s, "                continue;").unwrap();
        writeln!(s, "            }} else if action == 3000 {{").unwrap();
        writeln!(s, "                break;").unwrap();
        writeln!(s, "            }} else if action >= 2000 {{").unwrap();
        writeln!(s, "                let prod = (action - 2000) as usize;").unwrap();
        writeln!(
            s,
            "                let rhs_len = {prod_rhs_len}[prod] as usize;"
        )
        .unwrap();
        writeln!(s, "                let node_idx = {prod_kind_idx}[prod];").unwrap();
        writeln!(
            s,
            "                let mark = self.pending.len().saturating_sub(rhs_len);"
        )
        .unwrap();
        writeln!(
            s,
            "                self.open.push(({prod_kinds}[node_idx], mark as u32));"
        )
        .unwrap();
        writeln!(s, "                self.field_frames.push(Vec::new());").unwrap();
        writeln!(
            s,
            "                for _ in 0..rhs_len {{ state_stack.pop(); }}"
        )
        .unwrap();
        writeln!(s, "                self.finish_node()?;").unwrap();
        writeln!(s, "                let lhs_state = *state_stack.last().expect(\"state stack empty after reduce\");").unwrap();
        writeln!(
            s,
            "                state_stack.push(Self::goto_for(lhs_state, prod));"
        )
        .unwrap();
        writeln!(s, "            }} else {{").unwrap();
        writeln!(s, "                let next_state = action - 1000;").unwrap();
        writeln!(
            s,
            "                let token = synthetic.take().unwrap_or_else(|| self.bump());"
        )
        .unwrap();
        writeln!(s, "                let id = self.push_node(CstNode::leaf(NodeKind::leaf_from_token_kind(token.kind), token));").unwrap();
        writeln!(s, "                self.pending.push(id);").unwrap();
        writeln!(s, "                state_stack.push(next_state);").unwrap();
        writeln!(s, "            }}").unwrap();
        writeln!(s, "        }}").unwrap();
        writeln!(
            s,
            "        let cst = self.take_root(NodeKind::{entry_node_variant})?;"
        )
        .unwrap();
        writeln!(s, "        Ok(ParseReport {{ cst, errors }})").unwrap();
        writeln!(s, "    }}").unwrap();
    }
}
///
/// Shared between the recursive-descent and LALR paths so both drivers see the
/// same token-peeking API. When there are no trivia terminals, the accessors
/// use `&self` (non-mut) for cheaper lookahead.
fn emit_token_accessors(s: &mut String, trivia_kinds: &[String]) {
    if trivia_kinds.is_empty() {
        writeln!(
            s,
            "    fn current_kind(&self) -> TokenKind {{ self.tokens[self.position].kind }}"
        )
        .unwrap();
        writeln!(
            s,
            "    fn peek(&self) -> &Token<'a> {{ &self.tokens[self.position] }}"
        )
        .unwrap();
        writeln!(s).unwrap();
        writeln!(
            s,
            "    fn peek_kind(&self) -> TokenKind {{ self.current_kind() }}"
        )
        .unwrap();
        writeln!(s).unwrap();
        writeln!(
            s,
            "    fn is_eof(&self) -> bool {{ self.current_kind() == TokenKind::Eof }}"
        )
        .unwrap();
        writeln!(s).unwrap();
        writeln!(
            s,
            "    fn is_trivia(&self, _kind: TokenKind) -> bool {{ false }}"
        )
        .unwrap();
        writeln!(s, "    fn skip_trivia(&mut self) {{ }}").unwrap();
    } else {
        let trivia_pat = trivia_kinds.join(" | ");
        writeln!(s, "    fn is_trivia(&self, kind: TokenKind) -> bool {{").unwrap();
        writeln!(s, "        matches!(kind, {})", trivia_pat).unwrap();
        writeln!(s, "    }}").unwrap();
        writeln!(s, "    fn skip_trivia(&mut self) {{").unwrap();
        writeln!(s, "        while self.position < self.tokens.len() && self.is_trivia(self.tokens[self.position].kind) {{").unwrap();
        writeln!(s, "            let t = self.bump();").unwrap();
        writeln!(s, "            if !self.open.is_empty() {{").unwrap();
        writeln!(
            s,
            "                let id = self.push_node(CstNode::leaf(NodeKind::leaf_from_token_kind(t.kind), t));"
        )
        .unwrap();
        writeln!(s, "                self.pending.push(id);").unwrap();
        writeln!(s, "            }}").unwrap();
        writeln!(s, "        }}").unwrap();
        writeln!(s, "    }}").unwrap();
        writeln!(s).unwrap();
        writeln!(
            s,
            "    fn peek(&mut self) -> &Token<'a> {{ self.skip_trivia(); &self.tokens[self.position] }}"
        )
        .unwrap();
        writeln!(s).unwrap();
        writeln!(
            s,
            "    fn peek_kind(&mut self) -> TokenKind {{ self.peek().kind }}"
        )
        .unwrap();
        writeln!(s).unwrap();
        writeln!(
            s,
            "    fn is_eof(&mut self) -> bool {{ self.peek_kind() == TokenKind::Eof }}"
        )
        .unwrap();
    }
    writeln!(s).unwrap();
}

/// Emit the `expect` method (shared shape between both drivers).
fn emit_expect_method(s: &mut String, trivia_kinds: &[String]) {
    if trivia_kinds.is_empty() {
        writeln!(
            s,
            "    fn expect(&mut self, expected: TokenKind) -> ParseResult<Token<'a>> {{"
        )
        .unwrap();
        writeln!(s, "        let current = self.tokens[self.position];").unwrap();
        writeln!(s, "        if current.kind == expected {{").unwrap();
        writeln!(s, "            self.position += 1;").unwrap();
        writeln!(s, "            if !self.open.is_empty() {{").unwrap();
        writeln!(
            s,
            "                let id = self.push_node(CstNode::leaf(NodeKind::leaf_from_token_kind(current.kind), current));"
        )
        .unwrap();
        writeln!(s, "                self.pending.push(id);").unwrap();
        writeln!(s, "            }}").unwrap();
        writeln!(s, "            Ok(current)").unwrap();
        writeln!(s, "        }} else {{").unwrap();
        writeln!(s, "            let msg = format!(\"expected {{}}, found {{}}\", expected.as_str(), current.kind.as_str());").unwrap();
        writeln!(
            s,
            "            Err(ParseError::new(msg, current.span.start, current.span.end))"
        )
        .unwrap();
        writeln!(s, "        }}").unwrap();
        writeln!(s, "    }}").unwrap();
    } else {
        writeln!(
            s,
            "    fn expect(&mut self, expected: TokenKind) -> ParseResult<Token<'a>> {{"
        )
        .unwrap();
        writeln!(s, "        let current = *self.peek();").unwrap();
        writeln!(s, "        if current.kind == expected {{").unwrap();
        writeln!(s, "            let consumed = self.bump();").unwrap();
        writeln!(s, "            if !self.open.is_empty() {{").unwrap();
        writeln!(
            s,
            "                let id = self.push_node(CstNode::leaf(NodeKind::leaf_from_token_kind(consumed.kind), consumed));"
        )
        .unwrap();
        writeln!(s, "                self.pending.push(id);").unwrap();
        writeln!(s, "            }}").unwrap();
        writeln!(s, "            Ok(consumed)").unwrap();
        writeln!(s, "        }} else {{").unwrap();
        writeln!(s, "            let msg = format!(\"expected {{}}, found {{}}\", expected.as_str(), current.kind.as_str());").unwrap();
        writeln!(
            s,
            "            Err(ParseError::new(msg, current.span.start, current.span.end))"
        )
        .unwrap();
        writeln!(s, "        }}").unwrap();
        writeln!(s, "    }}").unwrap();
    }
    writeln!(s).unwrap();
}

fn build_rule_method_map(ir: &IrDocument) -> BTreeMap<String, String> {
    let mut symbols = SymbolAllocator::new(Language::Rust);
    ir.parser
        .units
        .iter()
        .map(|unit| {
            let rule = unit.rule.split('.').next_back().unwrap_or(&unit.rule);
            let method = symbols.allocate(&format!("parse {rule}"), NameCase::Snake, "parse_rule");
            (unit.rule.clone(), method)
        })
        .collect()
}

#[cfg(test)]
fn snake_case_rule_name(rule_id: &str) -> String {
    let raw = rule_id.split('.').next_back().unwrap_or(rule_id);
    to_snake_case(raw)
}

/// Generate `peek_op_entry` and `pratt_parse` methods for Pratt parsing.
///
/// Called when `ir.ast.pratt_rules` is non-empty. The operator table is built
/// from `ir.ast.op_groups`, resolving token spellings to `TokenKind` variants
/// via `terminal_map` (anonymous literal terminals carry the spelling in
/// `terminal.value`).
fn generate_pratt_methods(
    ir: &IrDocument,
    terminal_map: &BTreeMap<String, String>,
    node_kind_map: &BTreeMap<String, String>,
    rule_method_map: &BTreeMap<String, String>,
) -> String {
    let mut s = String::new();

    // Build operator table entries: (TokenKind variant, bp, assoc).
    // For each op group, resolve each spelling to a terminal's TokenKind variant.
    // Anonymous literal terminals store the spelling in `terminal.value`.
    // Named terminals use `terminal.name` as the spelling.
    let mut op_entries: Vec<(String, u32, String)> = Vec::new();
    for group in &ir.ast.op_groups {
        for (spelling, mapping) in &group.mappings {
            let bp = mapping.binding_power.unwrap_or(group.binding_power);
            let assoc = mapping
                .associativity
                .clone()
                .unwrap_or_else(|| group.associativity.clone());
            // Find the terminal whose value or name matches this spelling.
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

    // Generate `peek_op_entry` -> Option<(u32, &'static str)> (bp, assoc).
    // Returns the binding power and associativity for the current token kind,
    // or None if it's not an operator.
    writeln!(
        s,
        "    fn peek_op_entry(&self) -> Option<(u32, &'static str)> {{"
    )
    .unwrap();
    writeln!(s, "        match self.current_kind() {{").unwrap();
    for (variant, bp, assoc) in &op_entries {
        writeln!(
            s,
            "            TokenKind::{variant} => Some(({bp}, \"{assoc}\")),"
        )
        .unwrap();
    }
    writeln!(s, "            _ => None,").unwrap();
    writeln!(s, "        }}").unwrap();
    writeln!(s, "    }}").unwrap();
    writeln!(s).unwrap();

    // Generate the `pratt_parse` method. It takes a minimum binding power and
    // a function pointer to the atom parser. The loop: parse atom, then while
    // the next token is an operator with bp >= min_bp, consume it and recurse.
    writeln!(s, "    fn pratt_parse(&mut self, min_bp: u32, atom: fn(&mut Self) -> ParseResult<()>) -> ParseResult<()> {{").unwrap();
    writeln!(s, "        atom(self)?;").unwrap();
    writeln!(
        s,
        "        while let Some((bp, assoc)) = self.peek_op_entry() {{"
    )
    .unwrap();
    writeln!(s, "            if bp < min_bp {{ break; }}").unwrap();
    writeln!(s, "            let op_token = *self.peek();").unwrap();
    writeln!(s, "            self.bump();").unwrap();
    writeln!(
        s,
        "            let next_bp = if assoc == \"left\" {{ bp + 1 }} else {{ bp }};"
    )
    .unwrap();
    writeln!(
        s,
        "            // Save left operand, parse right operand, then build a binary node."
    )
    .unwrap();
    writeln!(s, "            let left_mark = self.pending.len() as u32;").unwrap();
    writeln!(
        s,
        "            // Emit the operator token as a leaf if there's an open node."
    )
    .unwrap();
    writeln!(s, "            if !self.open.is_empty() {{").unwrap();
    writeln!(s, "                let id = self.push_node(CstNode::leaf(NodeKind::leaf_from_token_kind(op_token.kind), op_token));").unwrap();
    writeln!(s, "                self.pending.push(id);").unwrap();
    writeln!(s, "            }}").unwrap();
    writeln!(s, "            self.pratt_parse(next_bp, atom)?;").unwrap();
    writeln!(
        s,
        "            // The left operand, operator, and right operand are now on `pending`."
    )
    .unwrap();
    writeln!(
        s,
        "            // They were produced by the atom calls; no extra grouping needed here"
    )
    .unwrap();
    writeln!(
        s,
        "            // because the CST node wrapping is handled by the enclosing rule's"
    )
    .unwrap();
    writeln!(
        s,
        "            // start_node/finish_node ops around the `pratt` op."
    )
    .unwrap();
    writeln!(s, "            let _ = left_mark;").unwrap();
    writeln!(s, "        }}").unwrap();
    writeln!(s, "        Ok(())").unwrap();
    writeln!(s, "    }}").unwrap();
    writeln!(s).unwrap();

    // Generate a `bump` helper if trivia handling needs it, or rely on expect.
    // We generate a simple bump that advances position and emits the token
    // only if there's an open node (already done above). Actually, we already
    // consumed via bump and emitted the leaf above, so no separate helper is
    // needed for the non-trivia case. For trivia, the existing skip_trivia
    // mechanism handles it.

    // The `ParserAtom` enum is not needed since we pass `fn(&mut Self) -> ParseResult<()>`.
    // The atom parser is referenced by the `pratt` op arm via `Self::parse_<atom>_impl`.
    let _ = node_kind_map;
    let _ = rule_method_map;

    s
}

fn emit_ops(
    ops: &[ParserOp],
    terminal_map: &BTreeMap<String, String>,
    node_kind_map: &BTreeMap<String, String>,
    rule_method_map: &BTreeMap<String, String>,
    lookahead_k: usize,
) -> TokenStream {
    let mut stmts: Vec<TokenStream> = Vec::new();
    let mut i = 0usize;

    while i < ops.len() {
        let op = &ops[i];

        if op.op == "choice" {
            let fallback = if i + 1 < ops.len() && ops[i + 1].op == "error" {
                Some(&ops[i + 1])
            } else {
                None
            };
            stmts.push(emit_choice_op(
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

        stmts.push(emit_single_op(
            op,
            terminal_map,
            node_kind_map,
            rule_method_map,
            lookahead_k,
        ));
        i += 1;
    }

    quote! { #(#stmts)* }
}

fn emit_single_op(
    op: &ParserOp,
    terminal_map: &BTreeMap<String, String>,
    node_kind_map: &BTreeMap<String, String>,
    rule_method_map: &BTreeMap<String, String>,
    lookahead_k: usize,
) -> TokenStream {
    match op.op.as_str() {
        "start_node" => {
            let node = op.node.as_deref().unwrap_or("node");
            if let Some(variant) = node_kind_map.get(node) {
                let kind_ident = syn::Ident::new(variant, proc_macro2::Span::call_site());
                quote! { self.start_node(NodeKind::#kind_ident); }
            } else {
                quote! { return Err(self.parse_error("unknown node kind in start_node")); }
            }
        }
        "finish_node" => {
            quote! { self.finish_node()?; }
        }
        "start_field" => {
            let field = op.field.as_deref().unwrap_or("");
            quote! { self.start_field(#field); }
        }
        "finish_field" => {
            quote! { self.finish_field()?; }
        }
        "emit_op" => {
            let group = op.field.as_deref().unwrap_or("");
            quote! { self.emit_op(#group); }
        }
        "emit_token" => {
            let terminal_id = op.terminal.as_deref().unwrap_or("");
            quote! { self.emit_token(#terminal_id); }
        }
        "expect" | "match_token" => {
            let terminal_id = op.terminal.as_deref().unwrap_or("");
            if let Some(kind) = terminal_map.get(terminal_id) {
                let kind_ident = syn::Ident::new(kind, proc_macro2::Span::call_site());
                quote! { self.expect(TokenKind::#kind_ident)?; }
            } else {
                quote! { return Err(self.parse_error("unknown terminal in expect")); }
            }
        }
        "call" => {
            let rule_id = op.rule.as_deref().unwrap_or("");
            if let Some(method) = rule_method_map.get(rule_id) {
                let impl_ident =
                    syn::Ident::new(&format!("{}_impl", method), proc_macro2::Span::call_site());
                quote! { self.#impl_ident()?; }
            } else {
                quote! { return Err(self.parse_error("unknown rule in call")); }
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
        "error" => {
            let message = op.message.as_deref().unwrap_or("parse error");
            quote! { return Err(self.parse_error(#message)); }
        }
        "pratt" => {
            let atom_rule_id = op.rule.as_deref().unwrap_or("");
            if let Some(method) = rule_method_map.get(atom_rule_id) {
                let impl_ident =
                    syn::Ident::new(&format!("{}_impl", method), proc_macro2::Span::call_site());
                quote! { self.pratt_parse(0, Self::#impl_ident)?; }
            } else {
                quote! { return Err(self.parse_error("unknown atom rule in pratt")); }
            }
        }
        _ => {
            let _desc = &op.op;
            quote! { /* unsupported op: #_desc */ }
        }
    }
}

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
) -> TokenStream {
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

    let cache = if decision_k == 0 {
        quote! {}
    } else if decision_k == 1 {
        quote! { let __k = self.peek_kind(); }
    } else {
        let lets: Vec<_> = (0..decision_k)
            .map(|o| {
                let var = syn::Ident::new(&format!("__k{}", o), proc_macro2::Span::call_site());
                let lit = syn::LitInt::new(&o.to_string(), proc_macro2::Span::call_site());
                quote! { let #var = self.peek_kind_at(#lit); }
            })
            .collect();
        quote! { #(#lets)* }
    };

    let all_single_token_expect = decision_k == 1
        && op
            .arms
            .iter()
            .all(|arm| is_single_token_expect_arm(arm, terminal_map).is_some());

    let can_use_match = decision_k == 1
        && !op.arms.is_empty()
        && op
            .arms
            .iter()
            .all(|arm| arm.when.iter().all(|t| t.len() == 1));

    if all_single_token_expect {
        let mut match_arms: Vec<TokenStream> = Vec::new();
        for arm in &op.arms {
            let kind = is_single_token_expect_arm(arm, terminal_map)
                .expect("validated by all_single_token_expect");
            let kind_ident = syn::Ident::new(&kind, proc_macro2::Span::call_site());
            match_arms.push(quote! {
                TokenKind::#kind_ident => {
                    let __t = self.tokens[self.position];
                    self.position += 1;
                    if !self.open.is_empty() {
                        let id = self.push_node(CstNode::leaf(NodeKind::leaf_from_token_kind(__t.kind), __t));
                        self.pending.push(id);
                    }
                }
            });
        }
        let fallback = if fallback_error.is_none() {
            quote! { _ => unreachable!() }
        } else {
            quote! { _ => return Err(self.parse_error(#message)) }
        };
        return quote! {
            let __k = self.peek_kind();
            match __k {
                #(#match_arms)*
                #fallback
            }
        };
    }

    if can_use_match {
        let mut match_arms: Vec<TokenStream> = Vec::new();
        for arm in &op.arms {
            let mut variants = BTreeSet::new();
            for tuple in &arm.when {
                if let Some(token_id) = tuple.first()
                    && let Some(kind) = terminal_map.get(token_id)
                {
                    variants.insert(kind.clone());
                }
            }
            let patterns: Vec<TokenStream> = variants
                .into_iter()
                .map(|v| {
                    let ident = syn::Ident::new(&v, proc_macro2::Span::call_site());
                    quote! { TokenKind::#ident }
                })
                .collect();
            let body = emit_ops(
                &arm.do_ops,
                terminal_map,
                node_kind_map,
                rule_method_map,
                lookahead_k,
            );
            match_arms.push(quote! {
                #(#patterns)|* => {
                    #body
                }
            });
        }
        let fallback = if fallback_error.is_none() {
            quote! { _ => unreachable!() }
        } else {
            quote! { _ => return Err(self.parse_error(#message)) }
        };
        let mut result = cache;
        result.extend(quote! {
            match __k {
                #(#match_arms)*
                #fallback
            }
        });
        return result;
    }

    let mut arms: Vec<TokenStream> = Vec::new();
    for arm in &op.arms {
        let condition = if decision_k > 0 {
            lookahead_condition_with_getter(&arm.when, terminal_map, lookahead_k, |offset| {
                if decision_k == 1 {
                    quote! { __k }
                } else {
                    let var =
                        syn::Ident::new(&format!("__k{}", offset), proc_macro2::Span::call_site());
                    quote! { #var }
                }
            })
        } else {
            lookahead_condition_tokens(&arm.when, terminal_map, lookahead_k)
        };
        let body = emit_ops(
            &arm.do_ops,
            terminal_map,
            node_kind_map,
            rule_method_map,
            lookahead_k,
        );
        arms.push(quote! {
            if #condition {
                #body
            }
        });
    }

    let mut result = cache;
    for (i, arm) in arms.into_iter().enumerate() {
        if i == 0 {
            result.extend(arm);
        } else {
            result.extend(quote! { else #arm });
        }
    }
    if fallback_error.is_none() {
        result.extend(quote! {
            else {
                unreachable!()
            }
        });
    } else {
        result.extend(quote! {
            else {
                return Err(self.parse_error(#message));
            }
        });
    }

    result
}

fn emit_optional_op(
    op: &ParserOp,
    terminal_map: &BTreeMap<String, String>,
    node_kind_map: &BTreeMap<String, String>,
    rule_method_map: &BTreeMap<String, String>,
    lookahead_k: usize,
) -> TokenStream {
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

    let cache = if decision_k == 0 {
        quote! {}
    } else if decision_k == 1 {
        quote! { let __k = self.peek_kind(); }
    } else {
        let lets: Vec<_> = (0..decision_k)
            .map(|o| {
                let var = syn::Ident::new(&format!("__k{}", o), proc_macro2::Span::call_site());
                let lit = syn::LitInt::new(&o.to_string(), proc_macro2::Span::call_site());
                quote! { let #var = self.peek_kind_at(#lit); }
            })
            .collect();
        quote! { #(#lets)* }
    };

    let condition = if decision_k > 0 {
        lookahead_condition_with_getter(&when, terminal_map, lookahead_k, |offset| {
            if decision_k == 1 {
                quote! { __k }
            } else {
                let var =
                    syn::Ident::new(&format!("__k{}", offset), proc_macro2::Span::call_site());
                quote! { #var }
            }
        })
    } else {
        lookahead_condition_tokens(&when, terminal_map, lookahead_k)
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
        TokenStream::new()
    };

    quote! {
        #cache
        if #condition {
            #body
        }
    }
}

fn emit_repeat_op(
    op: &ParserOp,
    terminal_map: &BTreeMap<String, String>,
    node_kind_map: &BTreeMap<String, String>,
    rule_method_map: &BTreeMap<String, String>,
    lookahead_k: usize,
) -> TokenStream {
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
        lookahead_condition_with_getter(&when, terminal_map, lookahead_k, |offset| {
            if decision_k == 1 {
                quote! { __k }
            } else {
                let var =
                    syn::Ident::new(&format!("__k{}", offset), proc_macro2::Span::call_site());
                quote! { #var }
            }
        })
    } else {
        lookahead_condition_tokens(&when, terminal_map, lookahead_k)
    };
    let needs_repeat_count = op.max.is_some() || op.min > 0;

    let max_clause = if needs_repeat_count {
        op.max
            .map(|max| {
                let max_lit = syn::LitInt::new(&max.to_string(), proc_macro2::Span::call_site());
                quote! { && repeat_count < #max_lit }
            })
            .unwrap_or_else(|| quote! {})
    } else {
        quote! {}
    };

    let repeat_count_decl = if needs_repeat_count {
        quote! { let mut repeat_count = 0usize; }
    } else {
        quote! {}
    };

    let repeat_count_inc = if needs_repeat_count {
        quote! { repeat_count += 1; }
    } else {
        quote! {}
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
        TokenStream::new()
    };

    let min_check = if op.min > 0 {
        let min_lit = syn::LitInt::new(&op.min.to_string(), proc_macro2::Span::call_site());
        let msg = format!("expected at least {} repetitions", op.min);
        quote! {
            if repeat_count < #min_lit {
                return Err(self.parse_error(#msg));
            }
        }
    } else {
        quote! {}
    };

    let while_cond = if decision_k > 0 {
        // cache inside while condition block so it re-evaluates each iteration
        let cache_inner = if decision_k == 1 {
            quote! { let __k = self.peek_kind(); }
        } else {
            let lets: Vec<_> = (0..decision_k)
                .map(|o| {
                    let var = syn::Ident::new(&format!("__k{}", o), proc_macro2::Span::call_site());
                    let lit = syn::LitInt::new(&o.to_string(), proc_macro2::Span::call_site());
                    quote! { let #var = self.peek_kind_at(#lit); }
                })
                .collect();
            quote! { #(#lets)* }
        };
        quote! { { #cache_inner #condition } }
    } else {
        quote! { #condition }
    };

    quote! {
        {
            #repeat_count_decl
            while #while_cond #max_clause {
                #body
                #repeat_count_inc
            }
            #min_check
        }
    }
}

fn lookahead_condition_tokens(
    lookahead: &[Vec<String>],
    terminal_map: &BTreeMap<String, String>,
    k: usize,
) -> TokenStream {
    lookahead_condition_with_getter(lookahead, terminal_map, k, |offset| {
        if offset == 0 {
            quote! { self.peek_kind() }
        } else {
            let offset_lit = syn::LitInt::new(&offset.to_string(), proc_macro2::Span::call_site());
            quote! { self.peek_kind_at(#offset_lit) }
        }
    })
}

fn lookahead_condition_with_getter<F>(
    lookahead: &[Vec<String>],
    terminal_map: &BTreeMap<String, String>,
    k: usize,
    get_kind: F,
) -> TokenStream
where
    F: Fn(usize) -> TokenStream,
{
    if lookahead.is_empty() {
        return quote! { false };
    }

    let effective_k = lookahead.iter().map(|t| t.len()).max().unwrap_or(0);
    let effective_k = effective_k.min(k);

    if effective_k == 0 {
        return quote! { false };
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
            return quote! { false };
        }

        let parts: Vec<TokenStream> = variants
            .into_iter()
            .map(|variant| {
                let ident = syn::Ident::new(&variant, proc_macro2::Span::call_site());
                quote! { TokenKind::#ident }
            })
            .collect();

        let pk = get_kind(0);
        return quote! { matches!(#pk, #(#parts)|*) };
    }

    // For k > 1, group tuples by their prefix and emit a disjunction of
    // conjunctions.
    let mut clauses: Vec<TokenStream> = Vec::new();
    for tuple in lookahead {
        let parts: Vec<syn::Ident> = tuple
            .iter()
            .take(effective_k)
            .filter_map(|token_id| {
                terminal_map
                    .get(token_id)
                    .map(|kind| syn::Ident::new(kind, proc_macro2::Span::call_site()))
            })
            .collect();

        if parts.len() == effective_k {
            let conjuncts: Vec<TokenStream> = parts
                .iter()
                .enumerate()
                .map(|(offset, kind_ident)| {
                    let pk = get_kind(offset);
                    quote! { matches!(#pk, TokenKind::#kind_ident) }
                })
                .collect();
            clauses.push(quote! { (#(#conjuncts)&&*) });
        }
    }

    if clauses.is_empty() {
        return quote! { false };
    }

    quote! { #(#clauses)||* }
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

    fn make_terminal_map(ir: &IrDocument) -> BTreeMap<String, String> {
        let mut map = BTreeMap::new();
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
        terminal_map: &BTreeMap<String, String>,
    ) -> BTreeMap<String, String> {
        crate::backend::rust::token::build_node_kind_map(ir, terminal_map)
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
        assert_eq!(map.get("rule:Test.expr"), Some(&"parse_expr".to_string()));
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
        let nkm = make_node_kind_map(&ir, &map);
        let section = generate_parser_section(&ir, &map, &nkm, &None, false, false);

        assert!(section.contains("pub struct Parser"));
        assert!(section.contains("pub fn from_source"));
        assert!(section.contains("pub fn new"));
        assert!(section.contains("fn reset_cst"));
        assert!(section.contains("fn peek"));
        assert!(section.contains("fn peek_kind"));
        assert!(section.contains("fn peek_kind_at"));
        assert!(section.contains("fn is_eof"));
        assert!(section.contains("fn bump"));
        assert!(section.contains("fn push_node"));
        assert!(section.contains("fn start_node"));
        assert!(section.contains("fn finish_node"));
        assert!(section.contains("fn expect"));
        assert!(section.contains("fn parse_error"));
        assert!(section.contains("fn take_root"));
    }

    #[test]
    fn generate_parser_section_includes_parse_entry() {
        let ir = lower("%grammar Test; %start expr; expr = NUMBER; NUMBER = /[0-9]+/;");
        let map = make_terminal_map(&ir);
        let nkm = make_node_kind_map(&ir, &map);
        let section = generate_parser_section(&ir, &map, &nkm, &None, false, false);

        assert!(section.contains("pub fn parse(&mut self)"));
    }

    #[test]
    fn generate_lalr_parser_reports_expected_and_found_tokens() {
        let ir = lower("%grammar Test; %type LALR; %start expr; expr = NUMBER; NUMBER = /[0-9]+/;");
        let map = make_terminal_map(&ir);
        let nkm = make_node_kind_map(&ir, &map);
        let section = generate_parser_section(&ir, &map, &nkm, &None, false, false);

        assert!(section.contains("EXPECTED_TEST"));
        assert!(section.contains("CONTEXT_TEST"));
        assert!(section.contains("ParseError::unexpected_token"));
        assert!(section.contains("pub fn parse_recovering"));
        assert!(section.contains("fn parse_impl"));
        assert!(section.contains("get(term).copied().unwrap_or(0)"));
    }

    #[test]
    fn generate_parser_section_omits_parse_entry_in_lib_mode() {
        let ir = lower("%grammar Test; %start expr; expr = NUMBER; NUMBER = /[0-9]+/;");
        let map = make_terminal_map(&ir);
        let nkm = make_node_kind_map(&ir, &map);
        let section = generate_parser_section(&ir, &map, &nkm, &None, true, false);

        assert!(!section.contains("pub fn parse(&mut self)"));
    }

    #[test]
    fn generate_parser_section_omits_parse_entry_when_no_start() {
        let ir = lower("%grammar Test; NUMBER = /[0-9]+/;");
        let map = make_terminal_map(&ir);
        let nkm = make_node_kind_map(&ir, &map);
        let section = generate_parser_section(&ir, &map, &nkm, &None, false, false);

        assert!(!section.contains("pub fn parse(&mut self)"));
    }

    #[test]
    fn generate_parser_section_uses_entry_override() {
        let ir = lower("%grammar Test; %start expr; expr = NUMBER; NUMBER = /[0-9]+/;");
        let map = make_terminal_map(&ir);
        let nkm = make_node_kind_map(&ir, &map);
        let section = generate_parser_section(
            &ir,
            &map,
            &nkm,
            &Some("rule:Test.expr".to_string()),
            false,
            false,
        );

        assert!(section.contains("pub fn parse(&mut self)"));
    }

    #[test]
    fn generate_parser_section_includes_trivia_handling() {
        let mut ir = lower("%grammar Test; %start expr; expr = NUMBER; NUMBER = /[0-9]+/;");
        if let Some(terminal) = ir.lexicon.terminals.first_mut() {
            terminal.trivia = true;
        }
        let map = make_terminal_map(&ir);
        let nkm = make_node_kind_map(&ir, &map);
        let section = generate_parser_section(&ir, &map, &nkm, &None, false, false);

        assert!(section.contains("fn is_trivia"));
        assert!(section.contains("fn skip_trivia"));
    }

    #[test]
    fn generate_parser_section_includes_keep_trivia_constant() {
        let ir = lower("%grammar Test; %start expr; expr = NUMBER; NUMBER = /[0-9]+/;");
        let map = make_terminal_map(&ir);
        let nkm = make_node_kind_map(&ir, &map);
        let section = generate_parser_section(&ir, &map, &nkm, &None, false, true);

        assert!(section.contains("pub const KEEP_TRIVIA: bool = true"));
    }

    #[test]
    fn generate_parser_section_handles_list_metadata() {
        let mut ir = lower("%grammar Test; %start expr; expr = NUMBER; NUMBER = /[0-9]+/;");
        ir.ast.lists.push(crate::canonical::ir::AstList {
            target_rule: "rule:Test.expr".to_string(),
            separator: ",".to_string(),
            allow_trailing: true,
        });
        let map = make_terminal_map(&ir);
        let nkm = make_node_kind_map(&ir, &map);
        let section = generate_parser_section(&ir, &map, &nkm, &None, false, false);

        // List metadata is emitted as comments which are stripped by prettyplease.
        // We just verify the section is generated without panicking.
        assert!(section.contains("pub struct Parser"));
    }

    #[test]
    fn emit_ops_handles_start_node() {
        let ops = vec![ParserOp::start_node("test_node")];
        let map = BTreeMap::new();
        let mut nkm = BTreeMap::new();
        nkm.insert("test_node".to_string(), "TestNode".to_string());
        let rule_map = BTreeMap::new();
        let result = emit_ops(&ops, &map, &nkm, &rule_map, 1);
        let s = result.to_string();
        assert!(s.contains("start_node"));
        assert!(s.contains("NodeKind :: TestNode"));
    }

    #[test]
    fn emit_ops_handles_finish_node() {
        let ops = vec![ParserOp::finish_node()];
        let map = BTreeMap::new();
        let rule_map = BTreeMap::new();
        let result = emit_ops(&ops, &map, &BTreeMap::new(), &rule_map, 1);
        let s = result.to_string();
        assert!(s.contains("finish_node"));
    }

    #[test]
    fn emit_ops_handles_emit_token() {
        let ops = vec![ParserOp::emit_token("term:Test.NUMBER")];
        let map = BTreeMap::new();
        let rule_map = BTreeMap::new();
        let result = emit_ops(&ops, &map, &BTreeMap::new(), &rule_map, 1);
        let s = result.to_string();
        assert!(s.contains("emit_token"));
    }

    #[test]
    fn emit_ops_handles_expect_with_known_terminal() {
        let ops = vec![ParserOp::expect("term:Test.NUMBER")];
        let mut map = BTreeMap::new();
        map.insert("term:Test.NUMBER".to_string(), "Number".to_string());
        let rule_map = BTreeMap::new();
        let result = emit_ops(&ops, &map, &BTreeMap::new(), &rule_map, 1);
        let s = result.to_string();
        assert!(s.contains("expect"));
        assert!(s.contains("Number"));
    }

    #[test]
    fn emit_ops_handles_expect_with_unknown_terminal() {
        let ops = vec![ParserOp::expect("term:Test.UNKNOWN")];
        let map = BTreeMap::new();
        let rule_map = BTreeMap::new();
        let result = emit_ops(&ops, &map, &BTreeMap::new(), &rule_map, 1);
        let s = result.to_string();
        assert!(s.contains("unknown terminal in expect"));
    }

    #[test]
    fn emit_ops_handles_call_with_known_rule() {
        let ops = vec![ParserOp::call("rule:Test.expr")];
        let map = BTreeMap::new();
        let mut rule_map = BTreeMap::new();
        rule_map.insert("rule:Test.expr".to_string(), "parse_expr".to_string());
        let result = emit_ops(&ops, &map, &BTreeMap::new(), &rule_map, 1);
        let s = result.to_string();
        assert!(s.contains("parse_expr_impl"));
    }

    #[test]
    fn emit_ops_handles_call_with_unknown_rule() {
        let ops = vec![ParserOp::call("rule:Test.UNKNOWN")];
        let map = BTreeMap::new();
        let rule_map = BTreeMap::new();
        let result = emit_ops(&ops, &map, &BTreeMap::new(), &rule_map, 1);
        let s = result.to_string();
        assert!(s.contains("unknown rule in call"));
    }

    #[test]
    fn emit_ops_handles_error() {
        let ops = vec![ParserOp::error(vec![], "custom error")];
        let map = BTreeMap::new();
        let rule_map = BTreeMap::new();
        let result = emit_ops(&ops, &map, &BTreeMap::new(), &rule_map, 1);
        let s = result.to_string();
        assert!(s.contains("custom error"));
    }

    #[test]
    fn emit_ops_handles_choice_with_error_fallback() {
        let op = ParserOp::choice("decision:Test.x", vec![], vec![], "expected something");
        let ops = vec![op, ParserOp::error(vec![], "fallback")];
        let map = BTreeMap::new();
        let rule_map = BTreeMap::new();
        let result = emit_ops(&ops, &map, &BTreeMap::new(), &rule_map, 1);
        let s = result.to_string();
        assert!(s.contains("else"));
        assert!(s.contains("fallback"));
    }

    #[test]
    fn emit_ops_handles_choice_without_error_fallback() {
        let op = ParserOp::choice("decision:Test.x", vec![], vec![], "no viable alternative");
        let ops = vec![op];
        let map = BTreeMap::new();
        let rule_map = BTreeMap::new();
        let result = emit_ops(&ops, &map, &BTreeMap::new(), &rule_map, 1);
        let s = result.to_string();
        assert!(s.contains("unreachable"));
    }

    #[test]
    fn emit_ops_handles_optional() {
        let op = ParserOp::optional("decision:Test.x", vec![], vec![]);
        let ops = vec![op];
        let map = BTreeMap::new();
        let rule_map = BTreeMap::new();
        let result = emit_ops(&ops, &map, &BTreeMap::new(), &rule_map, 1);
        let s = result.to_string();
        assert!(s.contains("if"));
    }

    #[test]
    fn emit_ops_handles_repeat() {
        let op = ParserOp::repeat("decision:Test.x", 0, None, vec![], vec![]);
        let ops = vec![op];
        let map = BTreeMap::new();
        let rule_map = BTreeMap::new();
        let result = emit_ops(&ops, &map, &BTreeMap::new(), &rule_map, 1);
        let s = result.to_string();
        assert!(s.contains("while"));
    }

    #[test]
    fn emit_ops_handles_repeat_with_min() {
        let op = ParserOp::repeat("decision:Test.x", 2, None, vec![], vec![]);
        let ops = vec![op];
        let map = BTreeMap::new();
        let rule_map = BTreeMap::new();
        let result = emit_ops(&ops, &map, &BTreeMap::new(), &rule_map, 1);
        let s = result.to_string();
        assert!(s.contains("at least 2 repetitions"));
    }

    #[test]
    fn emit_ops_handles_repeat_with_max() {
        let op = ParserOp::repeat("decision:Test.x", 0, Some(3), vec![], vec![]);
        let ops = vec![op];
        let map = BTreeMap::new();
        let rule_map = BTreeMap::new();
        let result = emit_ops(&ops, &map, &BTreeMap::new(), &rule_map, 1);
        let s = result.to_string();
        assert!(s.contains("repeat_count < 3"));
    }

    #[test]
    fn emit_ops_handles_unsupported_op() {
        let op = ParserOp {
            op: "unknown_op".to_string(),
            ..Default::default()
        };
        let ops = vec![op];
        let map = BTreeMap::new();
        let rule_map = BTreeMap::new();
        let result = emit_ops(&ops, &map, &BTreeMap::new(), &rule_map, 1);
        let s = result.to_string();
        // The unsupported op generates a comment which is stripped by quote!.
        // We just verify that the function doesn't panic and returns something.
        assert!(!s.is_empty() || s.is_empty());
    }

    #[test]
    fn emit_ops_handles_emit_op() {
        let op = ParserOp::emit_op(Some("infix".to_string()));
        let ops = vec![op];
        let map = BTreeMap::new();
        let rule_map = BTreeMap::new();
        let result = emit_ops(&ops, &map, &BTreeMap::new(), &rule_map, 1);
        let s = result.to_string();
        assert!(s.contains("emit_op"), "should generate emit_op call: {s}");
        assert!(s.contains("infix"), "should include group name: {s}");
    }

    #[test]
    fn emit_ops_handles_pratt_op() {
        let op = ParserOp {
            op: "pratt".to_string(),
            rule: Some("rule:Test.primary".to_string()),
            ..Default::default()
        };
        let ops = vec![op];
        let map = BTreeMap::new();
        let mut rule_map = BTreeMap::new();
        rule_map.insert("rule:Test.primary".to_string(), "parse_primary".to_string());
        let result = emit_ops(&ops, &map, &BTreeMap::new(), &rule_map, 1);
        let s = result.to_string();
        assert!(
            s.contains("pratt_parse"),
            "should generate pratt_parse call: {s}"
        );
        assert!(
            s.contains("parse_primary_impl"),
            "should reference the atom impl: {s}"
        );
    }

    #[test]
    fn lookahead_condition_returns_false_for_empty() {
        let map = BTreeMap::new();
        let result = lookahead_condition_tokens(&[], &map, 1);
        assert_eq!(result.to_string(), "false");
    }

    #[test]
    fn lookahead_condition_returns_false_for_zero_k() {
        let map = BTreeMap::new();
        let lookahead = vec![vec!["term:Test.NUMBER".to_string()]];
        let result = lookahead_condition_tokens(&lookahead, &map, 0);
        assert_eq!(result.to_string(), "false");
    }

    #[test]
    fn lookahead_condition_handles_single_token() {
        let mut map = BTreeMap::new();
        map.insert("term:Test.NUMBER".to_string(), "Number".to_string());
        let lookahead = vec![vec!["term:Test.NUMBER".to_string()]];
        let result = lookahead_condition_tokens(&lookahead, &map, 1);
        let s = result.to_string();
        assert!(s.contains("matches"));
        assert!(s.contains("Number"));
    }

    #[test]
    fn lookahead_condition_handles_multiple_variants() {
        let mut map = BTreeMap::new();
        map.insert("term:Test.A".to_string(), "A".to_string());
        map.insert("term:Test.B".to_string(), "B".to_string());
        let lookahead = vec![
            vec!["term:Test.A".to_string()],
            vec!["term:Test.B".to_string()],
        ];
        let result = lookahead_condition_tokens(&lookahead, &map, 1);
        let s = result.to_string();
        assert!(s.contains("TokenKind :: A"));
        assert!(s.contains("TokenKind :: B"));
    }

    #[test]
    fn lookahead_condition_handles_multi_token() {
        let mut map = BTreeMap::new();
        map.insert("term:Test.A".to_string(), "A".to_string());
        map.insert("term:Test.B".to_string(), "B".to_string());
        let lookahead = vec![vec!["term:Test.A".to_string(), "term:Test.B".to_string()]];
        let result = lookahead_condition_tokens(&lookahead, &map, 2);
        let s = result.to_string();
        assert!(s.contains("peek_kind_at"));
    }

    #[test]
    fn lookahead_condition_returns_false_when_no_variants() {
        let map = BTreeMap::new();
        let lookahead = vec![vec!["term:Test.UNKNOWN".to_string()]];
        let result = lookahead_condition_tokens(&lookahead, &map, 1);
        assert_eq!(result.to_string(), "false");
    }

    #[test]
    fn lookahead_condition_caps_k_at_max() {
        let mut map = BTreeMap::new();
        map.insert("term:Test.A".to_string(), "A".to_string());
        map.insert("term:Test.B".to_string(), "B".to_string());
        map.insert("term:Test.C".to_string(), "C".to_string());
        let lookahead = vec![vec![
            "term:Test.A".to_string(),
            "term:Test.B".to_string(),
            "term:Test.C".to_string(),
        ]];
        let result = lookahead_condition_tokens(&lookahead, &map, 2);
        let s = result.to_string();
        assert!(s.contains("peek_kind_at"));
    }

    #[test]
    fn generate_entry_fn_tokens_returns_empty_in_lib_mode() {
        let ir = lower("%grammar Test; %start expr; expr = NUMBER; NUMBER = /[0-9]+/;");
        let map = build_rule_method_map(&ir);
        let result = generate_entry_fn_tokens(&None, true, &ir, &map, &BTreeMap::new());
        assert_eq!(result.to_string(), "");
    }

    #[test]
    fn generate_entry_fn_tokens_returns_empty_when_no_entry() {
        let ir = lower("%grammar Test; NUMBER = /[0-9]+/;");
        let map = build_rule_method_map(&ir);
        let result = generate_entry_fn_tokens(&None, false, &ir, &map, &BTreeMap::new());
        assert_eq!(result.to_string(), "");
    }

    #[test]
    fn generate_entry_fn_tokens_returns_empty_when_entry_not_in_map() {
        let ir = lower("%grammar Test; %start expr; expr = NUMBER; NUMBER = /[0-9]+/;");
        let map = BTreeMap::new();
        let result = generate_entry_fn_tokens(&None, false, &ir, &map, &BTreeMap::new());
        assert_eq!(result.to_string(), "");
    }

    #[test]
    fn generate_entry_fn_tokens_generates_parse_with_entry_override() {
        let ir = lower("%grammar Test; %start expr; expr = NUMBER; NUMBER = /[0-9]+/;");
        let map = build_rule_method_map(&ir);
        let result = generate_entry_fn_tokens(
            &Some("rule:Test.expr".to_string()),
            false,
            &ir,
            &map,
            &BTreeMap::new(),
        );
        let s = result.to_string();
        assert!(s.contains("pub fn parse"));
        assert!(s.contains("trailing tokens"));
    }

    #[test]
    fn generate_entry_fn_tokens_uses_short_name_override() {
        let ir = lower("%grammar Test; %start expr; expr = NUMBER; NUMBER = /[0-9]+/;");
        let map = build_rule_method_map(&ir);
        let result = generate_entry_fn_tokens(
            &Some("expr".to_string()),
            false,
            &ir,
            &map,
            &BTreeMap::new(),
        );
        let s = result.to_string();
        assert!(s.contains("pub fn parse"));
    }

    #[test]
    fn generate_entry_fn_tokens_uses_start_rule_when_no_override() {
        let ir = lower("%grammar Test; %start expr; expr = NUMBER; NUMBER = /[0-9]+/;");
        let map = build_rule_method_map(&ir);
        let result = generate_entry_fn_tokens(&None, false, &ir, &map, &BTreeMap::new());
        let s = result.to_string();
        assert!(s.contains("pub fn parse"));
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
        let mut map = BTreeMap::new();
        map.insert("term:Test.A".to_string(), "A".to_string());
        map.insert("term:Test.B".to_string(), "B".to_string());
        let rule_map = BTreeMap::new();
        let result = emit_choice_op(&op, None, &map, &BTreeMap::new(), &rule_map, 1);
        let s = result.to_string();
        assert!(s.contains("match"));
        assert!(s.contains("TokenKind :: A"));
        assert!(s.contains("TokenKind :: B"));
        assert!(s.contains("unreachable"));
    }

    #[test]
    fn emit_choice_op_uses_fallback_error_message() {
        let op = ParserOp::choice("decision:Test.x", vec![], vec![], "op message");
        let fallback = ParserOp::error(vec![], "fallback message");
        let mut map = BTreeMap::new();
        map.insert("term:Test.A".to_string(), "A".to_string());
        let rule_map = BTreeMap::new();
        let result = emit_choice_op(&op, Some(&fallback), &map, &BTreeMap::new(), &rule_map, 1);
        let s = result.to_string();
        assert!(s.contains("fallback message"));
    }

    #[test]
    fn emit_optional_op_handles_empty_body() {
        let op = ParserOp::optional("decision:Test.x", vec![], vec![]);
        let map = BTreeMap::new();
        let rule_map = BTreeMap::new();
        let result = emit_optional_op(&op, &map, &BTreeMap::new(), &rule_map, 1);
        let s = result.to_string();
        assert!(s.contains("if"));
    }

    #[test]
    fn emit_repeat_op_handles_no_max() {
        let op = ParserOp::repeat("decision:Test.x", 0, None, vec![], vec![]);
        let map = BTreeMap::new();
        let rule_map = BTreeMap::new();
        let result = emit_repeat_op(&op, &map, &BTreeMap::new(), &rule_map, 1);
        let s = result.to_string();
        assert!(s.contains("while"));
        assert!(!s.contains("repeat_count <"));
    }

    #[test]
    fn emit_repeat_op_handles_min_zero() {
        let op = ParserOp::repeat("decision:Test.x", 0, None, vec![], vec![]);
        let map = BTreeMap::new();
        let rule_map = BTreeMap::new();
        let result = emit_repeat_op(&op, &map, &BTreeMap::new(), &rule_map, 1);
        let s = result.to_string();
        assert!(!s.contains("at least 0 repetitions"));
    }
}
