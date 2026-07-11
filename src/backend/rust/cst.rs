use std::fmt::Write;

use super::generate::format_rust_source;

/// Region markers for the Rust CST section.
pub const CST_REGION_START: &str = "// <ehwaz:region cst:start>";
pub const CST_REGION_END: &str = "// <ehwaz:region cst:end>";

/// Generate the Rust CST section (ParseError, NodeId, CstNode, Cst).
pub fn generate_cst_section() -> String {
    let mut s = String::new();
    writeln!(s, "#[derive(Debug, Clone, PartialEq, Eq)]").unwrap();
    writeln!(s, "pub struct ParseErrorContext {{").unwrap();
    writeln!(s, "    pub lalr_state: usize,").unwrap();
    writeln!(s, "    pub rules: Vec<&'static str>,").unwrap();
    writeln!(s, "}}").unwrap();
    writeln!(s).unwrap();
    writeln!(s, "#[derive(Debug, Clone)]").unwrap();
    writeln!(s, "pub struct ParseError {{").unwrap();
    writeln!(s, "    pub code: &'static str,").unwrap();
    writeln!(s, "    pub message: String,").unwrap();
    writeln!(s, "    pub span: Span,").unwrap();
    writeln!(s, "    pub found: Option<TokenKind>,").unwrap();
    writeln!(s, "    pub expected: Vec<TokenKind>,").unwrap();
    writeln!(s, "    pub context: Option<ParseErrorContext>,").unwrap();
    writeln!(s, "}}").unwrap();
    writeln!(s, "impl ParseError {{").unwrap();
    writeln!(
        s,
        "    fn new(message: String, start: usize, end: usize) -> Self {{"
    )
    .unwrap();
    writeln!(s, "        Self {{").unwrap();
    writeln!(s, "            code: \"EHWAZ_PARSE_ERROR\",").unwrap();
    writeln!(s, "            message,").unwrap();
    writeln!(s, "            span: Span {{ start, end }},").unwrap();
    writeln!(s, "            found: None,").unwrap();
    writeln!(s, "            expected: Vec::new(),").unwrap();
    writeln!(s, "            context: None,").unwrap();
    writeln!(s, "        }}").unwrap();
    writeln!(s, "    }}").unwrap();
    writeln!(s, "    fn unexpected_token(found: TokenKind, expected: Vec<TokenKind>, context: ParseErrorContext, start: usize, end: usize) -> Self {{").unwrap();
    writeln!(s, "        let labels = expected.iter().map(|kind| format!(\"'{{}}'\", kind.as_str())).collect::<Vec<_>>();").unwrap();
    writeln!(s, "        let expectation = match labels.as_slice() {{ [] => \"a valid token\".to_string(), [only] => only.clone(), _ => format!(\"one of {{}}\", labels.join(\", \")) }};").unwrap();
    writeln!(s, "        let rule_context = if context.rules.is_empty() {{ String::new() }} else {{ format!(\" while parsing {{}}\", context.rules.join(\" or \")) }};").unwrap();
    writeln!(s, "        let message = format!(\"expected {{}}, found '{{}}'{{}} (LALR state {{}})\", expectation, found.as_str(), rule_context, context.lalr_state);").unwrap();
    writeln!(s, "        Self {{ code: \"EHWAZ_PARSE_UNEXPECTED_TOKEN\", message, span: Span {{ start, end }}, found: Some(found), expected, context: Some(context) }}").unwrap();
    writeln!(s, "    }}").unwrap();
    writeln!(s, "}}").unwrap();
    writeln!(s).unwrap();
    writeln!(s, "pub type ParseResult<T> = Result<T, ParseError>;").unwrap();
    writeln!(s).unwrap();
    writeln!(s, "#[derive(Debug, Clone, Copy, PartialEq, Eq)]").unwrap();
    writeln!(s, "pub struct RecoveryOptions {{").unwrap();
    writeln!(s, "    pub max_errors: usize,").unwrap();
    writeln!(s, "}}").unwrap();
    writeln!(s, "impl Default for RecoveryOptions {{").unwrap();
    writeln!(
        s,
        "    fn default() -> Self {{ Self {{ max_errors: 16 }} }}"
    )
    .unwrap();
    writeln!(s, "}}").unwrap();
    writeln!(s).unwrap();
    writeln!(s, "#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]").unwrap();
    writeln!(s, "pub struct NodeId(pub u32);").unwrap();
    writeln!(s).unwrap();
    writeln!(s, "#[derive(Debug, Clone, Copy)]").unwrap();
    writeln!(s, "pub struct CstNode<'a> {{").unwrap();
    writeln!(s, "    pub kind: NodeKind,").unwrap();
    writeln!(s, "    pub data: CstNodeData<'a>,").unwrap();
    writeln!(s, "}}").unwrap();
    writeln!(s).unwrap();
    writeln!(s, "#[derive(Debug, Clone, Copy)]").unwrap();
    writeln!(s, "pub enum CstNodeData<'a> {{").unwrap();
    writeln!(
        s,
        "    Branch {{ children_start: u32, children_len: u32 }},"
    )
    .unwrap();
    writeln!(s, "    Leaf {{ token: Token<'a> }},").unwrap();
    writeln!(s, "}}").unwrap();
    writeln!(s, "impl<'a> CstNode<'a> {{").unwrap();
    writeln!(
        s,
        "    fn branch(kind: NodeKind, children_start: u32, children_len: u32) -> Self {{"
    )
    .unwrap();
    writeln!(
        s,
        "        Self {{ kind, data: CstNodeData::Branch {{ children_start, children_len }} }}"
    )
    .unwrap();
    writeln!(s, "    }}").unwrap();
    writeln!(
        s,
        "    fn leaf(kind: NodeKind, token: Token<'a>) -> Self {{"
    )
    .unwrap();
    writeln!(
        s,
        "        Self {{ kind, data: CstNodeData::Leaf {{ token }} }}"
    )
    .unwrap();
    writeln!(s, "    }}").unwrap();
    writeln!(
        s,
        "    pub fn child_count(&self) -> usize {{ match self.data {{ CstNodeData::Branch {{ children_len, .. }} => children_len as usize, _ => 0 }} }}"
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
    writeln!(s, "#[derive(Debug)]").unwrap();
    writeln!(s, "pub struct ParseReport<'a> {{").unwrap();
    writeln!(s, "    pub cst: Cst<'a>,").unwrap();
    writeln!(s, "    pub errors: Vec<ParseError>,").unwrap();
    writeln!(s, "}}").unwrap();
    writeln!(s).unwrap();
    writeln!(s, "impl<'a> Cst<'a> {{").unwrap();
    writeln!(s, "    pub fn root(&self) -> NodeId {{ self.root }}").unwrap();
    writeln!(
        s,
        "    pub fn node(&self, id: NodeId) -> &CstNode<'a> {{ &self.nodes[id.0 as usize] }}"
    )
    .unwrap();
    writeln!(
        s,
        "    pub fn kind(&self, id: NodeId) -> NodeKind {{ self.nodes[id.0 as usize].kind }}"
    )
    .unwrap();
    writeln!(
        s,
        "    pub fn children(&self, id: NodeId) -> impl Iterator<Item = NodeId> + '_ {{"
    )
    .unwrap();
    writeln!(s, "        let node = &self.nodes[id.0 as usize];").unwrap();
    writeln!(s, "        match node.data {{").unwrap();
    writeln!(
        s,
        "            CstNodeData::Branch {{ children_start, children_len }} => {{"
    )
    .unwrap();
    writeln!(s, "                let start = children_start as usize;").unwrap();
    writeln!(
        s,
        "                let end = start + children_len as usize;"
    )
    .unwrap();
    writeln!(
        s,
        "                self.child_indices[start..end].iter().copied().map(NodeId)"
    )
    .unwrap();
    writeln!(s, "            }}").unwrap();
    writeln!(s, "            _ => [].iter().copied().map(NodeId),").unwrap();
    writeln!(s, "        }}").unwrap();
    writeln!(s, "    }}").unwrap();
    writeln!(s, "    pub fn node_fields(&self, id: NodeId) -> Option<&std::collections::BTreeMap<String, Vec<u32>>> {{").unwrap();
    writeln!(s, "        self.fields.get(&id.0)").unwrap();
    writeln!(s, "    }}").unwrap();
    writeln!(s, "}}").unwrap();
    format_rust_source(&s)
}
