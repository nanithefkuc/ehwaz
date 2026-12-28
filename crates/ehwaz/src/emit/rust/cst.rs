use std::fmt::Write;

use crate::emit::symbols::{Language, string_literal};
use crate::plan::{CompiledGrammar, EnginePlan};

use super::names::RustNames;

pub(super) fn emit_cst(out: &mut String, compiled: &CompiledGrammar, names: &RustNames) {
    emit_token_kind(out, compiled, names);
    emit_node_kind(out, compiled, names);
    emit_field_id(out, compiled, names);
    emit_runtime_cst(
        out,
        names,
        matches!(compiled.engine, EnginePlan::Packrat(_)),
    );
}

fn emit_token_kind(out: &mut String, compiled: &CompiledGrammar, names: &RustNames) {
    let eof_var = &names.eof_variant;
    let eof_kind = compiled.lex.eof_kind;

    writeln!(
        out,
        "#[allow(dead_code)]
#[repr(u16)]
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum TokenKind {{"
    )
    .ok();
    for (idx, var) in names.token_variants.iter().enumerate() {
        writeln!(out, "    {var} = {idx},").ok();
    }
    writeln!(out, "    {eof_var} = {eof_kind},").ok();
    writeln!(out, "}}").ok();

    writeln!(
        out,
        "#[allow(dead_code)]
impl TokenKind {{
    #[inline]
    pub const fn as_u16(self) -> u16 {{
        self as u16
    }}

    #[inline]
    pub const fn from_u16(raw: u16) -> Option<Self> {{
        match raw {{"
    )
    .ok();
    for (idx, var) in names.token_variants.iter().enumerate() {
        writeln!(out, "            {idx} => Some(Self::{var}),").ok();
    }
    writeln!(
        out,
        "            {eof_kind} => Some(Self::{eof_var}),
            _ => None,
        }}
    }}

    #[inline]
    pub const fn from_u16_lossy(raw: u16) -> Self {{
        match raw {{"
    )
    .ok();
    for (idx, var) in names.token_variants.iter().enumerate() {
        writeln!(out, "            {idx} => Self::{var},").ok();
    }
    writeln!(
        out,
        "            _ => Self::{eof_var},
        }}
    }}

    #[inline]
    pub const fn as_str(self) -> &'static str {{
        match self {{"
    )
    .ok();
    for (idx, var) in names.token_variants.iter().enumerate() {
        let lit = string_literal(Language::Rust, &compiled.lex.terminals[idx].name);
        writeln!(out, "            Self::{var} => {lit},").ok();
    }
    writeln!(
        out,
        "            Self::{eof_var} => \"EOF\",
        }}
    }}

    #[inline]
    pub const fn display(self) -> &'static str {{
        match self {{"
    )
    .ok();
    for (idx, var) in names.token_variants.iter().enumerate() {
        let info = &compiled.lex.terminals[idx];
        let disp = if info.display.is_empty() {
            &info.name
        } else {
            &info.display
        };
        let lit = string_literal(Language::Rust, disp);
        writeln!(out, "            Self::{var} => {lit},").ok();
    }
    writeln!(
        out,
        "            Self::{eof_var} => \"<EOF>\",
        }}
    }}
}}"
    )
    .ok();
}

fn emit_node_kind(out: &mut String, compiled: &CompiledGrammar, names: &RustNames) {
    let err_var = &names.node_kind_variants[0];

    writeln!(
        out,
        "#[allow(dead_code)]
#[repr(u32)]
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum NodeKind {{"
    )
    .ok();
    for (idx, var) in names.node_kind_variants.iter().enumerate() {
        writeln!(out, "    {var} = {idx},").ok();
    }
    writeln!(out, "}}").ok();

    writeln!(
        out,
        "#[allow(dead_code)]
impl NodeKind {{
    #[inline]
    pub const fn as_u32(self) -> u32 {{
        self as u32
    }}

    #[inline]
    pub const fn from_u32(raw: u32) -> Self {{"
    )
    .ok();
    if names.node_kind_variants.len() <= 1 {
        writeln!(
            out,
            "        let _ = raw;
        Self::{err_var}"
        )
        .ok();
    } else {
        writeln!(out, "        match raw {{").ok();
        for (idx, var) in names.node_kind_variants.iter().enumerate() {
            writeln!(out, "            {idx} => Self::{var},").ok();
        }
        writeln!(
            out,
            "            _ => Self::{err_var},
        }}"
        )
        .ok();
    }
    writeln!(
        out,
        "    }}

    #[inline]
    pub const fn as_str(self) -> &'static str {{
        match self {{"
    )
    .ok();
    let err_raw = compiled
        .schema
        .node_kinds
        .values()
        .first()
        .map_or("Error", |nk| nk.name.as_str());
    let err_lit = string_literal(Language::Rust, err_raw);
    writeln!(out, "            Self::{err_var} => {err_lit},").ok();
    for (offset, var) in names.node_kind_variants.iter().enumerate().skip(1) {
        let raw_name = &compiled.schema.node_kinds.values()[offset].name;
        let lit = string_literal(Language::Rust, raw_name);
        writeln!(out, "            Self::{var} => {lit},").ok();
    }
    writeln!(
        out,
        "        }}
    }}
}}"
    )
    .ok();
}

fn emit_field_id(out: &mut String, compiled: &CompiledGrammar, names: &RustNames) {
    let none_var = &names.field_none_variant;

    writeln!(
        out,
        "#[allow(dead_code)]
#[repr(u32)]
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum FieldId {{
    {none_var} = u32::MAX,"
    )
    .ok();
    for (idx, var) in names.field_variants.iter().enumerate() {
        writeln!(out, "    {var} = {idx},").ok();
    }
    writeln!(out, "}}").ok();

    writeln!(
        out,
        "#[allow(dead_code)]
impl FieldId {{
    #[inline]
    pub const fn is_none(self) -> bool {{
        matches!(self, Self::{none_var})
    }}

    #[inline]
    pub const fn as_u32(self) -> u32 {{
        self as u32
    }}

    #[inline]
    pub const fn from_u32(raw: u32) -> Self {{"
    )
    .ok();
    if names.field_variants.is_empty() {
        writeln!(
            out,
            "        let _ = raw;
        Self::{none_var}"
        )
        .ok();
    } else {
        writeln!(out, "        match raw {{").ok();
        for (idx, var) in names.field_variants.iter().enumerate() {
            writeln!(out, "            {idx} => Self::{var},").ok();
        }
        writeln!(
            out,
            "            _ => Self::{none_var},
        }}"
        )
        .ok();
    }
    writeln!(
        out,
        "    }}

    #[inline]
    pub const fn as_str(self) -> &'static str {{
        match self {{
            Self::{none_var} => \"\","
    )
    .ok();
    for (idx, var) in names.field_variants.iter().enumerate() {
        let raw_name = &compiled.hir.fields.values()[idx];
        let lit = string_literal(Language::Rust, raw_name);
        writeln!(out, "            Self::{var} => {lit},").ok();
    }
    writeln!(
        out,
        "        }}
    }}
}}"
    )
    .ok();
}

fn emit_runtime_cst(out: &mut String, names: &RustNames, packrat: bool) {
    let nodes_per_token = if packrat { 2 } else { 1 };
    let edges_per_token = nodes_per_token + 1;
    let err_nk = &names.node_kind_variants[0];
    let none_fld = &names.field_none_variant;

    writeln!(
        out,
        "#[allow(dead_code)]
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct Span {{
    pub start: u32,
    pub end: u32,
}}

#[allow(dead_code)]
impl Span {{
    #[inline]
    pub const fn new(start: u32, end: u32) -> Self {{
        Self {{ start, end }}
    }}

    #[inline]
    pub const fn len(self) -> u32 {{
        self.end.saturating_sub(self.start)
    }}

    #[inline]
    pub const fn is_empty(self) -> bool {{
        self.end <= self.start
    }}

    #[inline]
    pub fn as_str<'src>(self, source: &'src str) -> &'src str {{
        let start = (self.start as usize).min(source.len());
        let end = (self.end as usize).clamp(start, source.len());
        source.get(start..end).unwrap_or(\"\")
    }}
}}

#[allow(dead_code)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Token {{
    pub kind: TokenKind,
    pub start: u32,
    pub end: u32,
}}

#[allow(dead_code)]
impl Token {{
    #[inline]
    pub const fn new(kind: TokenKind, start: u32, end: u32) -> Self {{
        Self {{ kind, start, end }}
    }}

    #[inline]
    pub const fn span(self) -> Span {{
        Span::new(self.start, self.end)
    }}

    #[inline]
    pub fn text(self, source: &str) -> &str {{
        let start = (self.start as usize).min(source.len());
        let end = (self.end as usize).clamp(start, source.len());
        source.get(start..end).unwrap_or(\"\")
    }}
}}

#[allow(dead_code)]
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct ElementId(pub u32);

#[allow(dead_code)]
impl ElementId {{
    const NODE_BIT: u32 = 1 << 31;

    #[inline]
    pub const fn token(idx: u32) -> Self {{
        Self(idx)
    }}

    #[inline]
    pub const fn node(idx: u32) -> Self {{
        Self(idx | Self::NODE_BIT)
    }}

    #[inline]
    pub const fn is_node(self) -> bool {{
        (self.0 & Self::NODE_BIT) != 0
    }}

    #[inline]
    pub const fn is_token(self) -> bool {{
        (self.0 & Self::NODE_BIT) == 0
    }}

    #[inline]
    pub const fn index(self) -> usize {{
        (self.0 & !Self::NODE_BIT) as usize
    }}
}}

#[allow(dead_code)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Edge {{
    pub child: ElementId,
    pub field: FieldId,
}}

#[allow(dead_code)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct NodeData {{
    pub kind: NodeKind,
    pub first_edge: u32,
    pub edge_count: u32,
    pub span: Span,
}}

#[allow(dead_code)]
#[derive(Debug, Clone)]
pub struct Tree<'src> {{
    pub source: &'src str,
    pub tokens: Vec<Token>,
    pub trivia_mask: Vec<bool>,
    pub nodes: Vec<NodeData>,
    pub edges: Vec<Edge>,
    pub root: u32,
}}

#[allow(dead_code)]
impl<'src> Tree<'src> {{
    #[inline]
    pub fn source(&self) -> &'src str {{
        self.source
    }}

    #[inline]
    pub fn root_node(&self) -> Node<'_, 'src> {{
        Node {{
            tree: self,
            index: self.root,
        }}
    }}

    #[inline]
    pub fn get_node(&self, index: u32) -> Node<'_, 'src> {{
        Node {{ tree: self, index }}
    }}

    #[inline]
    pub fn token_text(&self, tok_idx: u32) -> &'src str {{
        self.tokens
            .get(tok_idx as usize)
            .map_or(\"\", |t| t.text(self.source))
    }}

    #[inline]
    pub fn is_trivia(&self, tok_idx: usize) -> bool {{
        self.trivia_mask.get(tok_idx).copied().unwrap_or(false)
    }}

    #[inline]
    pub fn node(&self, node_idx: u32) -> &NodeData {{
        &self.nodes[node_idx as usize]
    }}

    #[inline]
    pub fn node_edges(&self, node_idx: u32) -> &[Edge] {{
        let Some(node) = self.nodes.get(node_idx as usize) else {{
            return &[];
        }};
        let start = node.first_edge as usize;
        let end = start.saturating_add(node.edge_count as usize).min(self.edges.len());
        if start >= end {{
            return &[];
        }}
        &self.edges[start..end]
    }}

    #[inline]
    pub fn node_span(&self, node_idx: u32) -> Span {{
        self.nodes.get(node_idx as usize).map_or(Span::new(0, 0), |n| n.span)
    }}

    #[inline]
    pub fn node_text(&self, node_idx: u32) -> &'src str {{
        self.node_span(node_idx).as_str(self.source)
    }}

    pub fn format_sexpr(&self) -> String {{
        let mut out = String::new();
        self.write_node_sexpr(&mut out, self.root);
        out
    }}

    fn write_node_sexpr(&self, out: &mut String, node_idx: u32) {{
        let kind_name = self
            .nodes
            .get(node_idx as usize)
            .map_or(\"Error\", |n| n.kind.as_str());
        out.push('(');
        out.push_str(kind_name);

        for &edge in self.node_edges(node_idx) {{
            if edge.child.is_token() && self.is_trivia(edge.child.index()) {{
                continue;
            }}
            out.push(' ');
            if !edge.field.is_none() {{
                out.push_str(edge.field.as_str());
                out.push('=');
            }}
            if edge.child.is_node() {{
                self.write_node_sexpr(out, edge.child.index() as u32);
            }} else {{
                let text = self.token_text(edge.child.index() as u32);
                out.push('\"');
                for ch in text.chars() {{
                    match ch {{
                        '\"' => out.push_str(\"\\\\\\\"\"),
                        '\\\\' => out.push_str(\"\\\\\\\\\"),
                        '\\n' => out.push_str(\"\\\\n\"),
                        '\\r' => out.push_str(\"\\\\r\"),
                        '\\t' => out.push_str(\"\\\\t\"),
                        c => out.push(c),
                    }}
                }}
                out.push('\"');
            }}
        }}

        out.push(')');
    }}
}}

#[allow(dead_code)]
#[derive(Debug, Clone, Copy)]
pub struct Node<'tree, 'src> {{
    tree: &'tree Tree<'src>,
    index: u32,
}}

#[allow(dead_code)]
impl<'tree, 'src> Node<'tree, 'src> {{
    #[inline]
    pub fn tree(self) -> &'tree Tree<'src> {{
        self.tree
    }}

    #[inline]
    pub fn index(self) -> u32 {{
        self.index
    }}

    #[inline]
    pub fn kind(self) -> NodeKind {{
        self.tree
            .nodes
            .get(self.index as usize)
            .map_or(NodeKind::{err_nk}, |n| n.kind)
    }}

    #[inline]
    pub fn span(self) -> Span {{
        self.tree.node_span(self.index)
    }}

    #[inline]
    pub fn text(self) -> &'src str {{
        self.tree.node_text(self.index)
    }}

    #[inline]
    pub fn edges(self) -> &'tree [Edge] {{
        self.tree.node_edges(self.index)
    }}

    #[inline]
    pub fn children(self) -> impl Iterator<Item = Node<'tree, 'src>> {{
        self.edges()
            .iter()
            .filter(|e| e.child.is_node())
            .map(move |e| self.tree.get_node(e.child.index() as u32))
    }}

    pub fn child_node(self, field: FieldId) -> Option<Node<'tree, 'src>> {{
        for &edge in self.edges() {{
            if edge.field == field && edge.child.is_node() {{
                return Some(self.tree.get_node(edge.child.index() as u32));
            }}
        }}
        None
    }}

    #[inline]
    pub fn child_nodes(self, field: FieldId) -> impl Iterator<Item = Node<'tree, 'src>> {{
        self.edges()
            .iter()
            .filter(move |e| e.field == field && e.child.is_node())
            .map(move |e| self.tree.get_node(e.child.index() as u32))
    }}

    pub fn child_token(self, field: FieldId) -> Option<&'src str> {{
        for &edge in self.edges() {{
            if edge.field == field
                && edge.child.is_token()
                && !self.tree.is_trivia(edge.child.index())
            {{
                return Some(self.tree.token_text(edge.child.index() as u32));
            }}
        }}
        None
    }}

    #[inline]
    pub fn child_tokens(self, field: FieldId) -> impl Iterator<Item = &'src str> {{
        self.edges().iter().filter_map(move |e| {{
            if e.field == field
                && e.child.is_token()
                && !self.tree.is_trivia(e.child.index())
            {{
                Some(self.tree.token_text(e.child.index() as u32))
            }} else {{
                None
            }}
        }})
    }}

    pub fn format_sexpr(self) -> String {{
        let mut out = String::new();
        self.tree.write_node_sexpr(&mut out, self.index);
        out
    }}
}}

/// A parse attempt owns one reducer. Tokens include trivia and trailing
/// sentinels during reduce; finish receives the final tokens and trivia mask.
/// Return a node handle below 2^31. Do not publish side effects until finish:
/// a GLR hybrid restart or Packrat diagnostic retry starts a fresh instance.
/// Packrat also reduces speculative branches and can replay child handles.
/// Keep handles valid for the whole attempt; only report semantic errors
/// reachable from the final root. Output can carry these separately from ParseError.
#[allow(dead_code)]
pub trait Reducer {{
    type Output<'src>;
    /// Opt into bounded GLR lookahead when conflicts are present.
    const LOOKAHEAD: bool = false;
    fn new(cap: usize) -> Self;
    fn reduce(&mut self, source: &str, tokens: &[Token], kind: NodeKind, rhs: &[Edge]) -> u32;
    fn finish(self, source: &str, tokens: Vec<Token>, trivia: Vec<bool>, root: u32) -> Self::Output<'_>;
}}

#[derive(Debug)]
pub struct Cst {{
    nodes: Vec<NodeData>,
    edges: Vec<Edge>,
}}

impl Reducer for Cst {{
    type Output<'src> = Tree<'src>;

    fn new(cap: usize) -> Self {{
        Self {{
            nodes: Vec::with_capacity(cap.saturating_mul({nodes_per_token}).saturating_add(16)),
            edges: Vec::with_capacity(cap.saturating_mul({edges_per_token}).saturating_add(16)),
        }}
    }}

    #[inline]
    fn reduce(&mut self, _: &str, tokens: &[Token], kind: NodeKind, rhs: &[Edge]) -> u32 {{
        let node_id = self.nodes.len() as u32;
        let first_edge = self.edges.len() as u32;
        let child_span = |edge: Edge| {{
            let index = edge.child.index();
            if edge.child.is_node() {{
                self.nodes[index].span
            }} else {{
                tokens[index].span()
            }}
        }};
        let span = if let [child] = rhs {{
            self.edges.push(*child);
            let s = child_span(*child);
            if s.start <= s.end {{ s }} else {{ Span::new(0, 0) }}
        }} else {{
            let mut left = u32::MAX;
            let mut right = 0;
            for &edge in rhs {{
                let s = child_span(edge);
                if s.start <= s.end && s.end != 0 {{
                    left = left.min(s.start);
                    right = right.max(s.end);
                }}
            }}
            self.edges.extend_from_slice(rhs);
            Span::new(left.min(right), right)
        }};
        self.nodes.push(NodeData {{ kind, first_edge, edge_count: rhs.len() as u32, span }});
        node_id
    }}

    fn finish(self, source: &str, tokens: Vec<Token>, trivia_mask: Vec<bool>, root: u32) -> Tree<'_> {{
        Tree {{ source, tokens, trivia_mask, nodes: self.nodes, edges: self.edges, root }}
    }}
}}

pub type TreeBuilder<'src> = Builder<'src, Cst>;

#[allow(dead_code)]
#[derive(Debug)]
pub struct Builder<'src, R> {{
    source: &'src str,
    tokens: Vec<Token>,
    trivia_mask: Vec<bool>,
    reducer: R,
    pending: Vec<Edge>,
    sentinel_count: usize,
}}

#[allow(dead_code)]
impl<'src, R: Reducer> Builder<'src, R> {{
    pub fn new(source: &'src str, tokens: Vec<Token>, trivia_mask: Vec<bool>) -> Self {{
        Self::new_with_sentinels(source, tokens, trivia_mask, 0)
    }}

    fn new_with_sentinels(
        source: &'src str,
        tokens: Vec<Token>,
        trivia_mask: Vec<bool>,
        sentinel_count: usize,
    ) -> Self {{
        let cap = tokens.len().saturating_sub(sentinel_count);
        Self::new_with_cap_and_sentinels(source, tokens, trivia_mask, cap, sentinel_count)
    }}

    fn new_with_cap_and_sentinels(
        source: &'src str,
        tokens: Vec<Token>,
        trivia_mask: Vec<bool>,
        cap: usize,
        sentinel_count: usize,
    ) -> Self {{
        Self {{
            source,
            tokens,
            trivia_mask,
            reducer: R::new(cap),
            pending: Vec::with_capacity((cap / 8).clamp(64, 4096)),
            sentinel_count,
        }}
    }}

    #[inline(always)]
    pub fn pending_len(&self) -> usize {{
        self.pending.len()
    }}

    #[inline(always)]
    pub fn mark(&self) -> u32 {{
        self.pending.len() as u32
    }}

    #[inline(always)]
    pub fn token(&self, tok_idx: u32) -> Token {{
        self.tokens[tok_idx as usize]
    }}

    #[inline(always)]
    pub fn tokens(&self) -> &[Token] {{
        &self.tokens
    }}

    #[inline(always)]
    pub fn push_token(&mut self, tok_idx: u32, field: FieldId) {{
        self.pending.push(Edge {{
            child: ElementId::token(tok_idx),
            field,
        }});
    }}

    #[inline(always)]
    pub fn push_node(&mut self, node_idx: u32, field: FieldId) {{
        self.pending.push(Edge {{
            child: ElementId::node(node_idx),
            field,
        }});
    }}

    #[inline(always)]
    pub fn truncate_pending(&mut self, mark: u32) {{
        self.pending.truncate(mark as usize);
    }}

    #[inline(always)]
    pub fn pending_slice(&self, start: u32, end: u32) -> &[Edge] {{
        let s = (start as usize).min(self.pending.len());
        let e = (end as usize).clamp(s, self.pending.len());
        &self.pending[s..e]
    }}

    #[inline(always)]
    pub fn push_edge(&mut self, edge: Edge) {{
        self.pending.push(edge);
    }}

    #[inline(always)]
    pub fn tag_at(&mut self, idx: u32, field: FieldId) {{
        if !field.is_none() {{
            if let Some(edge) = self.pending.get_mut(idx as usize) {{
                if edge.field.is_none() {{
                    edge.field = field;
                }}
            }}
        }}
    }}

    #[inline(always)]
    pub fn tag_range(&mut self, start: u32, end: u32, field: FieldId) {{
        if field.is_none() {{
            return;
        }}
        let s = start as usize;
        let e = (end as usize).min(self.pending.len());
        if s >= e {{
            return;
        }}
        for edge in &mut self.pending[s..e] {{
            if edge.field.is_none() {{
                edge.field = field;
            }}
        }}
    }}

    // Keep the span loop out of individual grammar arms.
    #[inline(never)]
    pub fn wrap_with_field(&mut self, mark: u32, kind: NodeKind, field: FieldId) -> u32 {{
        let start = (mark as usize).min(self.pending.len());
        let rhs = &self.pending[start..];
        let node_id = self.reducer.reduce(self.source, &self.tokens, kind, rhs);
        let parent = Edge {{ child: ElementId::node(node_id), field }};
        if rhs.len() == 1 {{
            self.pending[start] = parent;
        }} else {{
            self.pending.truncate(start);
            self.pending.push(parent);
        }}
        node_id
    }}

    #[inline(always)]
    pub fn wrap(&mut self, mark: u32, kind: NodeKind) -> u32 {{
        self.wrap_with_field(mark, kind, FieldId::{none_fld})
    }}

    #[inline]
    pub fn finish(mut self, root: u32) -> R::Output<'src> {{
        if self.sentinel_count > 0 {{
            let new_len = self.tokens.len().saturating_sub(self.sentinel_count);
            self.tokens.truncate(new_len);
        }}
        self.reducer.finish(self.source, self.tokens, self.trivia_mask, root)
    }}

    #[inline]
    pub fn finish_top(mut self) -> R::Output<'src> {{
        let root = if self.pending.len() == 1 && self.pending[0].child.is_node() {{
            self.pending.pop().expect(\"len is 1\").child.index() as u32
        }} else {{
            self.wrap(0, NodeKind::{err_nk})
        }};
        self.finish(root)
    }}

    #[inline]
    pub fn into_tokens(self) -> (Vec<Token>, Vec<bool>) {{
        (self.tokens, self.trivia_mask)
    }}
}}

#[allow(dead_code)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ParseError {{
    pub code: &'static str,
    pub message: String,
    pub start: u32,
    pub end: u32,
    pub found: Option<String>,
    pub expected: Vec<String>,
    pub rules: Vec<String>,
}}

#[allow(dead_code)]
impl ParseError {{
    pub fn line_col(&self, source: &str) -> (u32, u32) {{
        let byte = (self.start as usize).min(source.len());
        let mut clamped = byte;
        while clamped > 0 && !source.is_char_boundary(clamped) {{
            clamped -= 1;
        }}
        let prefix = &source[..clamped];
        let line = prefix.bytes().filter(|&b| b == b'\\n').count() as u32 + 1;
        let line_start = prefix.rfind('\\n').map_or(0, |i| i + 1);
        let col = prefix[line_start..].chars().count() as u32 + 1;
        (line, col)
    }}
}}

impl std::fmt::Display for ParseError {{
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {{
        write!(f, \"[{{}}] {{}}\", self.code, self.message)?;
        if !self.expected.is_empty() {{
            write!(f, \" (expected: {{}})\", self.expected.join(\", \"))?;
        }}
        Ok(())
    }}
}}

impl std::error::Error for ParseError {{}}

#[allow(dead_code)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct RecoveryOptions {{
    pub max_errors: usize,
}}

impl Default for RecoveryOptions {{
    fn default() -> Self {{
        Self {{ max_errors: 64 }}
    }}
}}

#[allow(dead_code)]
#[derive(Debug, Clone)]
pub struct ParseReport<'src> {{
    pub tree: Tree<'src>,
    pub errors: Vec<ParseError>,
}}

#[allow(dead_code)]
impl<'src> ParseReport<'src> {{
    #[inline]
    pub fn has_errors(&self) -> bool {{
        !self.errors.is_empty()
    }}

    #[inline]
    pub fn tree(&self) -> &Tree<'src> {{
        &self.tree
    }}

    #[inline]
    pub fn into_tree(self) -> Tree<'src> {{
        self.tree
    }}

    #[inline]
    pub fn errors(&self) -> &[ParseError] {{
        &self.errors
    }}
}}"
    )
    .ok();
}
