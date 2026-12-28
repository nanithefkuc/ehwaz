use rustc_hash::FxHashMap;

use crate::arena::{FieldId, Idx, NodeKindId, TermId, TypeId};
use crate::emit::symbols::{Language, NameCase, SymbolAllocator, normalize};
use crate::plan::CompiledGrammar;
use crate::schema::{Cardinality, TypeDef, VariantKind};

const CORE_RUNTIME_TYPES: &[&str] = &[
    "TokenKind",
    "NodeKind",
    "FieldId",
    "Span",
    "Token",
    "ElementId",
    "Edge",
    "NodeData",
    "Tree",
    "Node",
    "TreeBuilder",
    "Cst",
    "Builder",
    "Reducer",
    "ParseError",
    "RecoveryOptions",
    "ParseReport",
    "Parsed",
    "Lexer",
    "LlParser",
    "LrParser",
    "GlrParser",
    "PackratParser",
];

#[derive(Debug, Clone)]
pub(super) struct EnumNames {
    pub kind_name: String,
    pub error_variant: String,
    pub variants: Vec<String>,
    pub inline_structs: Vec<Option<String>>,
}

#[derive(Debug, Clone)]
pub(super) struct RustNames {
    pub token_variants: Vec<String>,
    pub eof_variant: String,
    pub node_kind_variants: Vec<String>,
    pub field_none_variant: String,
    pub field_variants: Vec<String>,
    pub type_names: Vec<String>,
    pub enum_info: FxHashMap<TypeId, EnumNames>,
    pub struct_methods: FxHashMap<TypeId, Vec<String>>,
    pub struct_iterators: FxHashMap<(TypeId, usize), String>,
    pub inline_methods: FxHashMap<(TypeId, usize), Vec<String>>,
    pub inline_iterators: FxHashMap<(TypeId, usize, usize), String>,
}

impl RustNames {
    pub(super) fn from_compiled(compiled: &CompiledGrammar) -> Self {
        let mut type_alloc = SymbolAllocator::new(Language::Rust);
        for &core in CORE_RUNTIME_TYPES {
            let allocated = type_alloc.allocate(core, NameCase::Pascal, core);
            debug_assert_eq!(allocated, core);
        }

        // 1. Allocate primary AST wrapper types (`<Struct>` and `<Enum>`).
        let mut type_names = Vec::with_capacity(compiled.schema.types.len());
        for (_tid, td) in compiled.schema.types.iter() {
            let name = type_alloc.allocate(td.name(), NameCase::Pascal, "Node");
            type_names.push(name);
        }

        // 2. Allocate enum `<Name>Kind` and variants + inline variant wrapper structs `<Enum><Var>`.
        let mut enum_info = FxHashMap::default();
        for (tid, td) in compiled.schema.types.iter() {
            let TypeDef::Enum(enum_def) = td else {
                continue;
            };
            let enum_name = &type_names[tid.index()];
            let kind_name =
                type_alloc.allocate(&format!("{enum_name}Kind"), NameCase::Pascal, "Kind");

            let mut var_alloc = SymbolAllocator::new(Language::Rust);
            let mut variants = Vec::with_capacity(enum_def.variants.len());
            let mut inline_structs = Vec::with_capacity(enum_def.variants.len());

            for v in &enum_def.variants {
                let var_name = var_alloc.allocate(&v.name, NameCase::Pascal, "Variant");
                match &v.kind {
                    VariantKind::Inline { .. } => {
                        let struct_name = type_alloc.allocate(
                            &format!("{enum_name}{var_name}"),
                            NameCase::Pascal,
                            "Variant",
                        );
                        inline_structs.push(Some(struct_name));
                    }
                    VariantKind::Delegate { .. } => {
                        inline_structs.push(None);
                    }
                }
                variants.push(var_name);
            }

            let error_variant =
                var_alloc.allocate("ErrorVariant", NameCase::Pascal, "ErrorVariant");

            enum_info.insert(
                tid,
                EnumNames {
                    kind_name,
                    error_variant,
                    variants,
                    inline_structs,
                },
            );
        }

        // 3. Allocate per-struct field getters and `<Owner><Field>Iter` iterator structs.
        let mut struct_methods = FxHashMap::default();
        let mut struct_iterators = FxHashMap::default();
        let mut inline_methods = FxHashMap::default();
        let mut inline_iterators = FxHashMap::default();

        for (tid, td) in compiled.schema.types.iter() {
            match td {
                TypeDef::Struct(struct_def) => {
                    let owner_name = &type_names[tid.index()];
                    let mut m_alloc = SymbolAllocator::new(Language::Rust);
                    m_alloc.allocate("span", NameCase::Snake, "span");
                    m_alloc.allocate("text", NameCase::Snake, "text");
                    m_alloc.allocate("node", NameCase::Snake, "node");

                    let mut methods = Vec::with_capacity(struct_def.fields.len());
                    for (fi, field) in struct_def.fields.iter().enumerate() {
                        let method = m_alloc.allocate(&field.name, NameCase::Snake, "field");
                        if matches!(
                            field.cardinality,
                            Cardinality::Many | Cardinality::OneOrMore
                        ) {
                            let field_pascal = normalize(&field.name, NameCase::Pascal, "Field");
                            let iter_name = type_alloc.allocate(
                                &format!("{owner_name}{field_pascal}Iter"),
                                NameCase::Pascal,
                                "Iter",
                            );
                            struct_iterators.insert((tid, fi), iter_name);
                        }
                        methods.push(method);
                    }
                    struct_methods.insert(tid, methods);
                }
                TypeDef::Enum(enum_def) => {
                    let info = &enum_info[&tid];
                    for (vi, v) in enum_def.variants.iter().enumerate() {
                        let VariantKind::Inline { fields, .. } = &v.kind else {
                            continue;
                        };
                        let owner_name = info.inline_structs[vi]
                            .as_deref()
                            .expect("inline variant has struct name");

                        let mut m_alloc = SymbolAllocator::new(Language::Rust);
                        m_alloc.allocate("span", NameCase::Snake, "span");
                        m_alloc.allocate("text", NameCase::Snake, "text");
                        m_alloc.allocate("node", NameCase::Snake, "node");

                        let mut methods = Vec::with_capacity(fields.len());
                        for (fi, field) in fields.iter().enumerate() {
                            let method = m_alloc.allocate(&field.name, NameCase::Snake, "field");
                            if matches!(
                                field.cardinality,
                                Cardinality::Many | Cardinality::OneOrMore
                            ) {
                                let field_pascal =
                                    normalize(&field.name, NameCase::Pascal, "Field");
                                let iter_name = type_alloc.allocate(
                                    &format!("{owner_name}{field_pascal}Iter"),
                                    NameCase::Pascal,
                                    "Iter",
                                );
                                inline_iterators.insert((tid, vi, fi), iter_name);
                            }
                            methods.push(method);
                        }
                        inline_methods.insert((tid, vi), methods);
                    }
                }
            }
        }

        // 4. Separate enum allocators: TokenKind, NodeKind, FieldId.
        let mut tok_alloc = SymbolAllocator::new(Language::Rust);
        let mut token_variants = Vec::with_capacity(compiled.lex.terminals.len());
        for term in &compiled.lex.terminals {
            token_variants.push(tok_alloc.allocate(&term.name, NameCase::Pascal, "Tok"));
        }
        let eof_variant = tok_alloc.allocate("Eof", NameCase::Pascal, "Eof");

        let mut nk_alloc = SymbolAllocator::new(Language::Rust);
        let mut node_kind_variants = Vec::with_capacity(compiled.schema.node_kinds.len().max(1));
        node_kind_variants.push(nk_alloc.allocate("Error", NameCase::Pascal, "Error"));
        for nk in compiled.schema.node_kinds.values().iter().skip(1) {
            node_kind_variants.push(nk_alloc.allocate(&nk.name, NameCase::Pascal, "Node"));
        }

        let mut fld_alloc = SymbolAllocator::new(Language::Rust);
        let field_none_variant = fld_alloc.allocate("None", NameCase::Pascal, "None");
        let mut field_variants = Vec::with_capacity(compiled.hir.fields.len());
        for (_, fname) in compiled.hir.fields.iter() {
            field_variants.push(fld_alloc.allocate(fname, NameCase::Pascal, "Field"));
        }

        Self {
            token_variants,
            eof_variant,
            node_kind_variants,
            field_none_variant,
            field_variants,
            type_names,
            enum_info,
            struct_methods,
            struct_iterators,
            inline_methods,
            inline_iterators,
        }
    }

    pub(super) fn token_variant(&self, tid: TermId) -> Option<&str> {
        self.token_variants.get(tid.index()).map(String::as_str)
    }

    pub(super) fn node_kind_variant(&self, nk: NodeKindId) -> Option<&str> {
        self.node_kind_variants.get(nk.index()).map(String::as_str)
    }

    pub(super) fn field_variant(&self, fid: FieldId) -> &str {
        if fid.is_none() {
            &self.field_none_variant
        } else {
            self.field_variants
                .get(fid.index())
                .map(String::as_str)
                .unwrap_or(&self.field_none_variant)
        }
    }

    pub(super) fn type_name(&self, tid: TypeId) -> Option<&str> {
        self.type_names.get(tid.index()).map(String::as_str)
    }
}
