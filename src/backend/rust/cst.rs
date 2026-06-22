use std::fmt::Write;

use super::generate::format_rust_source;

/// Region markers for the Rust CST section.
pub const CST_REGION_START: &str = "// <ehwaz:region cst:start>";
pub const CST_REGION_END: &str = "// <ehwaz:region cst:end>";

/// Generate the Rust CST section (ParseError, NodeId, CstNode, Cst).
pub fn generate_cst_section() -> String {
    let mut s = String::new();
    writeln!(s, "#[derive(Debug, Clone)]").unwrap();
    writeln!(s, "pub struct ParseError {{").unwrap();
    writeln!(s, "    pub message: String,").unwrap();
    writeln!(s, "    pub span: Span,").unwrap();
    writeln!(s, "}}").unwrap();
    writeln!(s, "impl ParseError {{").unwrap();
    writeln!(
        s,
        "    fn new(message: String, start: usize, end: usize) -> Self {{"
    )
    .unwrap();
    writeln!(s, "        Self {{ message, span: Span {{ start, end }} }}").unwrap();
    writeln!(s, "    }}").unwrap();
    writeln!(s, "}}").unwrap();
    writeln!(s).unwrap();
    writeln!(s, "pub type ParseResult<T> = Result<T, ParseError>;").unwrap();
    writeln!(s).unwrap();
    writeln!(s, "#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]").unwrap();
    writeln!(s, "pub struct NodeId(pub u32);").unwrap();
    writeln!(s).unwrap();
    writeln!(s, "#[derive(Debug, Clone, Copy)]").unwrap();
    writeln!(s, "pub struct CstNode<'a> {{").unwrap();
    writeln!(s, "    pub kind: &'static str,").unwrap();
    writeln!(s, "    pub token: Option<Token<'a>>,").unwrap();
    writeln!(s, "    children_start: u32,").unwrap();
    writeln!(s, "    children_len: u32,").unwrap();
    writeln!(s, "}}").unwrap();
    writeln!(s, "impl<'a> CstNode<'a> {{").unwrap();
    writeln!(s, "    fn branch(kind: &'static str) -> Self {{").unwrap();
    writeln!(
        s,
        "        Self {{ kind, token: None, children_start: 0, children_len: 0 }}"
    )
    .unwrap();
    writeln!(s, "    }}").unwrap();
    writeln!(s, "    fn leaf(token: Token<'a>) -> Self {{").unwrap();
    writeln!(s, "        Self {{ kind: token.kind.as_str(), token: Some(token), children_start: 0, children_len: 0 }}").unwrap();
    writeln!(s, "    }}").unwrap();
    writeln!(
        s,
        "    pub fn child_count(&self) -> usize {{ self.children_len as usize }}"
    )
    .unwrap();
    writeln!(s, "}}").unwrap();
    writeln!(s).unwrap();
    writeln!(s, "#[derive(Debug, Clone)]").unwrap();
    writeln!(s, "pub struct Cst<'a> {{").unwrap();
    writeln!(s, "    nodes: Vec<CstNode<'a>>,").unwrap();
    writeln!(s, "    child_indices: Vec<u32>,").unwrap();
    writeln!(s, "    root: NodeId,").unwrap();
    writeln!(s, "    pub fields: std::collections::BTreeMap<u32, std::collections::BTreeMap<String, Vec<u32>>>,").unwrap();
    writeln!(s, "    pub ops: Vec<(&'static str, Token<'a>)>,").unwrap();
    writeln!(s, "}}").unwrap();
    writeln!(s, "impl<'a> Cst<'a> {{").unwrap();
    writeln!(s, "    pub fn root(&self) -> NodeId {{ self.root }}").unwrap();
    writeln!(
        s,
        "    pub fn node(&self, id: NodeId) -> &CstNode<'a> {{ &self.nodes[id.0 as usize] }}"
    )
    .unwrap();
    writeln!(
        s,
        "    pub fn kind(&self, id: NodeId) -> &'static str {{ self.nodes[id.0 as usize].kind }}"
    )
    .unwrap();
    writeln!(
        s,
        "    pub fn children(&self, id: NodeId) -> impl Iterator<Item = NodeId> + '_ {{"
    )
    .unwrap();
    writeln!(s, "        let node = &self.nodes[id.0 as usize];").unwrap();
    writeln!(s, "        let start = node.children_start as usize;").unwrap();
    writeln!(s, "        let end = start + node.children_len as usize;").unwrap();
    writeln!(
        s,
        "        self.child_indices[start..end].iter().copied().map(NodeId)"
    )
    .unwrap();
    writeln!(s, "    }}").unwrap();
    writeln!(s, "    pub fn node_fields(&self, id: NodeId) -> Option<&std::collections::BTreeMap<String, Vec<u32>>> {{").unwrap();
    writeln!(s, "        self.fields.get(&id.0)").unwrap();
    writeln!(s, "    }}").unwrap();
    writeln!(s, "}}").unwrap();
    format_rust_source(&s)
}
