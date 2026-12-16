use crate::arena::{FieldId, NodeKindId};
use crate::hir::Hir;
use crate::schema::Schema;
use std::fmt::Write;

/// Compact token stored by value inside `Tree::tokens`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Token {
    pub kind: u16,
    pub start: u32,
    pub end: u32,
}

impl Token {
    pub const fn new(kind: u16, start: u32, end: u32) -> Self {
        Self { kind, start, end }
    }

    pub fn text(self, source: &str) -> &str {
        let start = (self.start as usize).min(source.len());
        let end = (self.end as usize).clamp(start, source.len());
        source.get(start..end).unwrap_or("")
    }
}

/// Tagged child handle distinguishing a token leaf from a branch node.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct ElementId(pub u32);

impl ElementId {
    const NODE_BIT: u32 = 1 << 31;

    #[inline]
    pub const fn token(idx: u32) -> Self {
        debug_assert!(idx < Self::NODE_BIT);
        Self(idx)
    }

    #[inline]
    pub const fn node(idx: u32) -> Self {
        debug_assert!(idx < Self::NODE_BIT);
        Self(idx | Self::NODE_BIT)
    }

    #[inline]
    pub const fn is_node(self) -> bool {
        (self.0 & Self::NODE_BIT) != 0
    }

    #[inline]
    pub const fn is_token(self) -> bool {
        (self.0 & Self::NODE_BIT) == 0
    }

    #[inline]
    pub const fn index(self) -> usize {
        (self.0 & !Self::NODE_BIT) as usize
    }
}

/// Parent-to-child edge carrying an optional field label.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Edge {
    pub child: ElementId,
    pub field: FieldId,
}

/// Flat branch node header pointing into `Tree::edges`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct NodeData {
    pub kind: NodeKindId,
    pub first_edge: u32,
    pub edge_count: u32,
}

/// Strategy-independent concrete syntax tree with field-labelled edges.
#[derive(Debug, Clone)]
pub struct Tree<'src> {
    pub source: &'src str,
    pub tokens: Vec<Token>,
    pub trivia_mask: Vec<bool>,
    pub nodes: Vec<NodeData>,
    pub edges: Vec<Edge>,
    pub root: u32,
}

impl<'src> Tree<'src> {
    pub fn token_text(&self, tok_idx: u32) -> &'src str {
        self.tokens
            .get(tok_idx as usize)
            .map(|t| t.text(self.source))
            .unwrap_or("")
    }

    pub fn node(&self, node_idx: u32) -> &NodeData {
        &self.nodes[node_idx as usize]
    }

    pub fn node_edges(&self, node_idx: u32) -> &[Edge] {
        let node = &self.nodes[node_idx as usize];
        let start = node.first_edge as usize;
        let end = start + node.edge_count as usize;
        &self.edges[start..end]
    }

    /// Compute the byte range spanned by a node's subtree.
    pub fn node_span(&self, node_idx: u32) -> (u32, u32) {
        let mut min_start = u32::MAX;
        let mut max_end = 0u32;
        for edge in self.node_edges(node_idx) {
            let (s, e) = match edge.child.is_node() {
                true => self.node_span(edge.child.index() as u32),
                false => {
                    let tok = self.tokens[edge.child.index()];
                    (tok.start, tok.end)
                }
            };
            if s <= e && (s != 0 || e != 0) {
                min_start = min_start.min(s);
                max_end = max_end.max(e);
            }
        }
        if min_start == u32::MAX {
            (0, 0)
        } else {
            (min_start, max_end)
        }
    }

    pub fn node_text(&self, node_idx: u32) -> &'src str {
        let (start, end) = self.node_span(node_idx);
        let s = (start as usize).min(self.source.len());
        let e = (end as usize).clamp(s, self.source.len());
        self.source.get(s..e).unwrap_or("")
    }
}

/// Shared CST builder used by LL, Pratt, and LALR parsers/interpreters.
#[derive(Debug)]
pub struct TreeBuilder<'src> {
    source: &'src str,
    tokens: Vec<Token>,
    trivia_mask: Vec<bool>,
    nodes: Vec<NodeData>,
    edges: Vec<Edge>,
    pending: Vec<Edge>,
}

impl<'src> TreeBuilder<'src> {
    pub fn new(source: &'src str, tokens: Vec<Token>, trivia_mask: Vec<bool>) -> Self {
        Self {
            source,
            tokens,
            trivia_mask,
            nodes: Vec::new(),
            edges: Vec::new(),
            pending: Vec::new(),
        }
    }

    #[inline]
    pub fn pending_len(&self) -> usize {
        self.pending.len()
    }

    #[inline]
    pub fn mark(&self) -> u32 {
        self.pending.len() as u32
    }

    #[inline]
    pub fn push_token(&mut self, tok_idx: u32, field: FieldId) {
        self.pending.push(Edge {
            child: ElementId::token(tok_idx),
            field,
        });
    }

    #[inline]
    pub fn push_node(&mut self, node_idx: u32, field: FieldId) {
        self.pending.push(Edge {
            child: ElementId::node(node_idx),
            field,
        });
    }

    #[inline]
    pub fn truncate_pending(&mut self, mark: u32) {
        self.pending.truncate(mark as usize);
    }

    #[inline]
    pub fn pending_slice(&self, start: u32, end: u32) -> &[Edge] {
        let s = (start as usize).min(self.pending.len());
        let e = (end as usize).clamp(s, self.pending.len());
        &self.pending[s..e]
    }

    #[inline]
    pub fn push_edge(&mut self, edge: Edge) {
        self.pending.push(edge);
    }

    /// Assign `field` to every pending edge in `start..end` that does not yet have a field,
    /// or overwrite when explicit labeling wraps an expression.
    pub fn tag_range(&mut self, start: u32, end: u32, field: FieldId) {
        if field.is_none() {
            return;
        }
        let s = start as usize;
        let e = (end as usize).min(self.pending.len());
        for edge in &mut self.pending[s..e] {
            if edge.field.is_none() {
                edge.field = field;
            }
        }
    }

    /// Wrap all pending edges from `mark..pending.len()` into a new node and
    /// replace that slice in `pending` with the newly created node edge.
    pub fn wrap(&mut self, mark: u32, kind: NodeKindId) -> u32 {
        let start = mark as usize;
        let first_edge = self.edges.len() as u32;
        let edge_count = (self.pending.len().saturating_sub(start)) as u32;
        self.edges.extend(self.pending.drain(start..));
        let node_id = self.nodes.len() as u32;
        self.nodes.push(NodeData {
            kind,
            first_edge,
            edge_count,
        });
        self.pending.push(Edge {
            child: ElementId::node(node_id),
            field: FieldId::NONE,
        });
        node_id
    }

    pub fn finish(self, root: u32) -> Tree<'src> {
        Tree {
            source: self.source,
            tokens: self.tokens,
            trivia_mask: self.trivia_mask,
            nodes: self.nodes,
            edges: self.edges,
            root,
        }
    }

    /// Finalize when the root node is still sitting at the end of `pending`.
    pub fn finish_top(mut self) -> Tree<'src> {
        let root = self
            .pending
            .pop()
            .filter(|e| e.child.is_node())
            .map(|e| e.child.index() as u32)
            .unwrap_or_else(|| {
                // Wrap remaining tokens/nodes into node 0 fallback if needed.
                let mark = 0;
                self.wrap(mark, NodeKindId(0))
            });
        self.finish(root)
    }
}

/// Canonical S-expression tree formatter used for cross-engine conformance checks.
///
/// Omits trivia tokens and prints logical node kinds, field-labelled edges, and
/// non-trivia leaf tokens deterministically so LL+Pratt and LALR outputs compare equal.
pub fn format_sexpr(tree: &Tree<'_>, hir: &Hir, schema: &Schema) -> String {
    let mut out = String::new();
    write_node_sexpr(&mut out, tree, tree.root, hir, schema);
    out
}

fn write_node_sexpr(out: &mut String, tree: &Tree<'_>, node_idx: u32, hir: &Hir, schema: &Schema) {
    let node = tree.node(node_idx);
    let kind_name = schema
        .node_kinds
        .get(node.kind)
        .map(|k| k.name.as_str())
        .unwrap_or("Error");
    out.push('(');
    out.push_str(kind_name);

    for &edge in tree.node_edges(node_idx) {
        if edge.child.is_token() {
            let tok_idx = edge.child.index();
            if tree.trivia_mask.get(tok_idx).copied().unwrap_or(false) {
                continue;
            }
        }
        out.push(' ');
        if !edge.field.is_none() {
            let fname = hir
                .fields
                .get(edge.field)
                .map(|f| f.as_str())
                .unwrap_or("_");
            out.push_str(fname);
            out.push('=');
        }
        if edge.child.is_node() {
            write_node_sexpr(out, tree, edge.child.index() as u32, hir, schema);
        } else {
            let text = tree.token_text(edge.child.index() as u32);
            out.push('"');
            for ch in text.chars() {
                match ch {
                    '"' => out.push_str("\\\""),
                    '\\' => out.push_str("\\\\"),
                    '\n' => out.push_str("\\n"),
                    '\r' => out.push_str("\\r"),
                    '\t' => out.push_str("\\t"),
                    c => out.push(c),
                }
            }
            out.push('"');
        }
    }

    out.push(')');
}

/// Format a parse error or token list helper without allocating unneeded structure.
pub fn escape_sexpr_str(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if c.is_control() => {
                write!(out, "\\u{{{:x}}}", c as u32).ok();
            }
            c => out.push(c),
        }
    }
    out
}
