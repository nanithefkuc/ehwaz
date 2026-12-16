use std::fmt::Write;

use rustc_hash::FxHashSet;

use crate::arena::{Idx, NodeKindId, TypeId};
use crate::plan::CompiledGrammar;
use crate::schema::{Cardinality, FieldType, Schema, SchemaField, TypeDef, VariantKind};

use super::names::RustNames;

pub(super) fn emit_ast(out: &mut String, compiled: &CompiledGrammar, names: &RustNames) {
    let start_type = compiled
        .schema
        .rule_to_type
        .get(compiled.hir.start_rule.index())
        .copied()
        .flatten();

    let (root_ty, root_expr) = match start_type {
        Some(tid) => {
            let ty_name = names.type_name(tid).expect("valid start TypeId");
            (
                format!("{ty_name}<'_, 'src>"),
                format!("{ty_name}(self.tree.root_node())"),
            )
        }
        None => (
            "Node<'_, 'src>".to_string(),
            "self.tree.root_node()".to_string(),
        ),
    };

    writeln!(
        out,
        "#[allow(dead_code)]
#[derive(Debug, Clone)]
pub struct Parsed<'src> {{
    tree: Tree<'src>,
}}

#[allow(dead_code)]
impl<'src> Parsed<'src> {{
    #[inline]
    pub fn tree(&self) -> &Tree<'src> {{
        &self.tree
    }}

    #[inline]
    pub fn into_tree(self) -> Tree<'src> {{
        self.tree
    }}

    #[inline]
    pub fn root(&self) -> {root_ty} {{
        {root_expr}
    }}
}}

#[allow(dead_code)]
impl<'src> ParseReport<'src> {{
    #[inline]
    pub fn root(&self) -> {root_ty} {{
        {root_expr}
    }}
}}"
    )
    .ok();

    for (tid, td) in compiled.schema.types.iter() {
        match td {
            TypeDef::Struct(s) => {
                let struct_name = names.type_name(tid).expect("struct name");
                let methods = &names.struct_methods[&tid];
                emit_wrapper_struct(
                    out,
                    struct_name,
                    &s.fields,
                    methods,
                    |fi| names.struct_iterators.get(&(tid, fi)).map(String::as_str),
                    names,
                );
            }
            TypeDef::Enum(e) => {
                emit_enum_type(out, tid, e, compiled, names);
            }
        }
    }
}

fn emit_wrapper_struct<'a>(
    out: &mut String,
    struct_name: &str,
    fields: &[SchemaField],
    methods: &[String],
    iter_lookup: impl Fn(usize) -> Option<&'a str>,
    names: &RustNames,
) {
    writeln!(
        out,
        "#[allow(dead_code)]
#[derive(Debug, Clone, Copy)]
pub struct {struct_name}<'tree, 'src>(Node<'tree, 'src>);

#[allow(dead_code)]
impl<'tree, 'src> {struct_name}<'tree, 'src> {{
    #[inline]
    pub fn span(&self) -> Span {{
        self.0.span()
    }}

    #[inline]
    pub fn text(&self) -> &'src str {{
        self.0.text()
    }}

    #[inline]
    pub fn node(&self) -> Node<'tree, 'src> {{
        self.0
    }}"
    )
    .ok();

    let mut pending_iters: Vec<(String, &SchemaField)> = Vec::new();

    for (fi, field) in fields.iter().enumerate() {
        let method_name = &methods[fi];
        let fld_var = names.field_variant(field.field_id);

        match (field.ty, field.cardinality) {
            (FieldType::Token, Cardinality::One) => {
                writeln!(
                    out,
                    "    #[inline]
    pub fn {method_name}(&self) -> &'src str {{
        self.0.child_token(FieldId::{fld_var}).unwrap_or(\"\")
    }}"
                )
                .ok();
            }
            (FieldType::Token, Cardinality::Optional) => {
                writeln!(
                    out,
                    "    #[inline]
    pub fn {method_name}(&self) -> Option<&'src str> {{
        self.0.child_token(FieldId::{fld_var})
    }}"
                )
                .ok();
            }
            (FieldType::Token, Cardinality::Many | Cardinality::OneOrMore) => {
                let iter_name = iter_lookup(fi).expect("token iterator allocated");
                writeln!(
                    out,
                    "    #[inline]
    pub fn {method_name}(&self) -> {iter_name}<'tree, 'src> {{
        {iter_name} {{ node: self.0, pos: 0 }}
    }}"
                )
                .ok();
                pending_iters.push((iter_name.to_string(), field));
            }
            (FieldType::Node(target_tid), Cardinality::One) => {
                let target_name = names.type_name(target_tid).expect("target type name");
                writeln!(
                    out,
                    "    #[inline]
    pub fn {method_name}(&self) -> {target_name}<'tree, 'src> {{
        {target_name}(self.0.child_node(FieldId::{fld_var}).unwrap_or(self.0))
    }}"
                )
                .ok();
            }
            (FieldType::Node(target_tid), Cardinality::Optional) => {
                let target_name = names.type_name(target_tid).expect("target type name");
                writeln!(
                    out,
                    "    #[inline]
    pub fn {method_name}(&self) -> Option<{target_name}<'tree, 'src>> {{
        self.0.child_node(FieldId::{fld_var}).map({target_name})
    }}"
                )
                .ok();
            }
            (FieldType::Node(_), Cardinality::Many | Cardinality::OneOrMore) => {
                let iter_name = iter_lookup(fi).expect("node iterator allocated");
                writeln!(
                    out,
                    "    #[inline]
    pub fn {method_name}(&self) -> {iter_name}<'tree, 'src> {{
        {iter_name} {{ node: self.0, pos: 0 }}
    }}"
                )
                .ok();
                pending_iters.push((iter_name.to_string(), field));
            }
        }
    }

    writeln!(out, "}}").ok();

    for (iter_name, field) in pending_iters {
        let fld_var = names.field_variant(field.field_id);
        writeln!(
            out,
            "#[allow(dead_code)]
#[derive(Debug, Clone, Copy)]
pub struct {iter_name}<'tree, 'src> {{
    node: Node<'tree, 'src>,
    pos: usize,
}}"
        )
        .ok();

        match field.ty {
            FieldType::Token => {
                writeln!(
                    out,
                    "#[allow(dead_code)]
impl<'tree, 'src> Iterator for {iter_name}<'tree, 'src> {{
    type Item = &'src str;

    fn next(&mut self) -> Option<Self::Item> {{
        let edges = self.node.edges();
        while self.pos < edges.len() {{
            let edge = edges[self.pos];
            self.pos += 1;
            if edge.field == FieldId::{fld_var}
                && edge.child.is_token()
                && !self.node.tree().is_trivia(edge.child.index())
            {{
                return Some(self.node.tree().token_text(edge.child.index() as u32));
            }}
        }}
        None
    }}
}}"
                )
                .ok();
            }
            FieldType::Node(target_tid) => {
                let target_name = names.type_name(target_tid).expect("target type name");
                writeln!(
                    out,
                    "#[allow(dead_code)]
impl<'tree, 'src> Iterator for {iter_name}<'tree, 'src> {{
    type Item = {target_name}<'tree, 'src>;

    fn next(&mut self) -> Option<Self::Item> {{
        let edges = self.node.edges();
        while self.pos < edges.len() {{
            let edge = edges[self.pos];
            self.pos += 1;
            if edge.field == FieldId::{fld_var} && edge.child.is_node() {{
                return Some({target_name}(
                    self.node.tree().get_node(edge.child.index() as u32),
                ));
            }}
        }}
        None
    }}
}}"
                )
                .ok();
            }
        }
    }
}

fn emit_enum_type(
    out: &mut String,
    tid: TypeId,
    enum_def: &crate::schema::EnumDef,
    compiled: &CompiledGrammar,
    names: &RustNames,
) {
    let enum_name = names.type_name(tid).expect("enum name");
    let info = &names.enum_info[&tid];
    let kind_name = &info.kind_name;
    let err_var = &info.error_variant;

    // Emit `<Enum>` wrapper struct.
    writeln!(
        out,
        "#[allow(dead_code)]
#[derive(Debug, Clone, Copy)]
pub struct {enum_name}<'tree, 'src>(Node<'tree, 'src>);

#[allow(dead_code)]
impl<'tree, 'src> {enum_name}<'tree, 'src> {{
    #[inline]
    pub fn span(&self) -> Span {{
        self.0.span()
    }}

    #[inline]
    pub fn text(&self) -> &'src str {{
        self.0.text()
    }}

    #[inline]
    pub fn node(&self) -> Node<'tree, 'src> {{
        self.0
    }}

    pub fn kind(&self) -> {kind_name}<'tree, 'src> {{"
    )
    .ok();

    // Pre-collect inline node kinds so any recursive delegation back to `tid`
    // does not steal `tid`'s own direct inline variants.
    let mut direct_inline_nks = FxHashSet::default();
    for v in &enum_def.variants {
        if let VariantKind::Inline { node_kind, .. } = v.kind
            && node_kind != NodeKindId(0)
        {
            direct_inline_nks.insert(node_kind);
        }
    }

    let mut seen_nks = FxHashSet::default();
    let mut arms: Vec<(Vec<NodeKindId>, String)> = Vec::new();

    for (vi, v) in enum_def.variants.iter().enumerate() {
        let var_name = &info.variants[vi];
        match v.kind {
            VariantKind::Inline { node_kind, .. } => {
                if node_kind != NodeKindId(0) && seen_nks.insert(node_kind) {
                    let inline_struct = info.inline_structs[vi]
                        .as_deref()
                        .expect("inline variant struct");
                    arms.push((
                        vec![node_kind],
                        format!("{kind_name}::{var_name}({inline_struct}(self.0))"),
                    ));
                }
            }
            VariantKind::Delegate { target_type, .. } => {
                let mut visited = FxHashSet::default();
                visited.insert(tid);
                let mut reachable = Vec::new();
                collect_reachable_node_kinds(
                    &compiled.schema,
                    target_type,
                    &mut visited,
                    &mut reachable,
                );
                let unique_nks: Vec<NodeKindId> = reachable
                    .into_iter()
                    .filter(|&nk| {
                        nk != NodeKindId(0)
                            && !direct_inline_nks.contains(&nk)
                            && seen_nks.insert(nk)
                    })
                    .collect();
                if !unique_nks.is_empty() {
                    let target_name = names.type_name(target_type).expect("delegate target type");
                    arms.push((
                        unique_nks,
                        format!("{kind_name}::{var_name}({target_name}(self.0))"),
                    ));
                }
            }
        }
    }

    if arms.is_empty() {
        writeln!(out, "        {kind_name}::{err_var}(self.0)").ok();
    } else {
        writeln!(out, "        match self.0.kind() {{").ok();
        for (nks, rhs) in arms {
            write!(out, "            ").ok();
            for (i, nk) in nks.iter().enumerate() {
                if i > 0 {
                    out.push_str(" | ");
                }
                let nk_var = names.node_kind_variant(*nk).expect("valid NodeKindId");
                write!(out, "NodeKind::{nk_var}").ok();
            }
            writeln!(out, " => {rhs},").ok();
        }
        writeln!(out, "            _ => {kind_name}::{err_var}(self.0),").ok();
        writeln!(out, "        }}").ok();
    }

    writeln!(out, "    }}\n}}").ok();

    // Emit `<Enum>Kind<'tree, 'src>` enum.
    writeln!(
        out,
        "#[allow(dead_code)]
#[derive(Debug, Clone, Copy)]
pub enum {kind_name}<'tree, 'src> {{"
    )
    .ok();
    for (vi, v) in enum_def.variants.iter().enumerate() {
        let var_name = &info.variants[vi];
        let payload = match v.kind {
            VariantKind::Inline { .. } => info.inline_structs[vi]
                .as_deref()
                .expect("inline variant struct"),
            VariantKind::Delegate { target_type, .. } => {
                names.type_name(target_type).expect("delegate target type")
            }
        };
        writeln!(out, "    {var_name}({payload}<'tree, 'src>),").ok();
    }
    writeln!(out, "    {err_var}(Node<'tree, 'src>),").ok();
    writeln!(out, "}}").ok();

    // Emit inline variant wrapper structs and their field iterators.
    for (vi, v) in enum_def.variants.iter().enumerate() {
        let VariantKind::Inline { fields, .. } = &v.kind else {
            continue;
        };
        let inline_struct = info.inline_structs[vi]
            .as_deref()
            .expect("inline variant struct");
        let methods = &names.inline_methods[&(tid, vi)];
        emit_wrapper_struct(
            out,
            inline_struct,
            fields,
            methods,
            |fi| {
                names
                    .inline_iterators
                    .get(&(tid, vi, fi))
                    .map(String::as_str)
            },
            names,
        );
    }
}

fn collect_reachable_node_kinds(
    schema: &Schema,
    type_id: TypeId,
    visited: &mut FxHashSet<TypeId>,
    out: &mut Vec<NodeKindId>,
) {
    let Some(td) = schema.types.get(type_id) else {
        return;
    };
    match td {
        TypeDef::Struct(s) => {
            if s.node_kind != NodeKindId(0) {
                out.push(s.node_kind);
            }
        }
        TypeDef::Enum(e) => {
            for v in &e.variants {
                match v.kind {
                    VariantKind::Inline { node_kind, .. } => {
                        if node_kind != NodeKindId(0) {
                            out.push(node_kind);
                        }
                    }
                    VariantKind::Delegate { target_type, .. } => {
                        if visited.insert(target_type) {
                            collect_reachable_node_kinds(schema, target_type, visited, out);
                        }
                    }
                }
            }
        }
    }
}
