use std::collections::BTreeSet;

use rustc_hash::{FxHashMap, FxHashSet};

use crate::arena::{ExprId, FieldId, FileId, Idx, ModeId, RuleId, TermId};
use crate::diagnostic::{Diagnostic, Diagnostics};
use crate::hir::{
    AltArm, ArmDisambig, Associativity, CountExpr, CountGuard, Expr, ExprKind, ExtentDir, Fragment,
    Hir, IndentAction, LexAction, LexMode, LexRule, MatchTrim, ModeEofAction, ModeTransition,
    OpArm, OpForm, OpRule, OpTier, RegexFlags, Rule, RuleBody, RuleVisibility, Terminal,
    TerminalKind, TierKind, TokenChannel,
};
use crate::span::{SourceMap, SourceProvider, Span};
use crate::stdlib;
use crate::syntax::{
    Arm, ArmDisambigAst, ChannelDecl, ChannelKind, ChannelTarget, CountExprAst, EofActionAst,
    ExtentDir as AstExtentDir, FallbackTargetAst, GrammarFile, Ident, Item, LexActionAst,
    MatchTrimAst, ModeDecl, ModeItem, ModeTransitionAst, PrecTier, RepeatKind,
    RuleBody as AstRuleBody, RuleDecl, SurfaceExpr, TerminalDecl, TerminalValue, TierFixity,
    UseDecl, UseTarget,
};

/// Lower raw grammar source starting at `root_path` into a resolved `Hir`.
pub fn lower_grammar(
    name: &str,
    root_path: &str,
    source: &str,
    provider: &dyn SourceProvider,
) -> Result<Hir, (SourceMap, Diagnostics)> {
    let mut files = SourceMap::new();
    let root_file = files.add_file(root_path, source);
    let root_ast = match crate::syntax::parse_grammar(root_file, source) {
        Ok(ast) => ast,
        Err(diags) => return Err((files, diags)),
    };
    lower_parsed(name, files, vec![root_ast], provider)
}

/// Lower pre-parsed `GrammarFile` ASTs into a resolved `Hir`.
///
/// `parsed_files[0]` is treated as the root file; any additional entries in
/// `parsed_files` act as pre-parsed import targets keyed by their `SourceMap` file name,
/// and any remaining `UseTarget::File` imports are resolved via `provider` and
/// `crate::syntax::parse_grammar`.
pub fn lower_parsed(
    name: &str,
    mut files: SourceMap,
    parsed_files: Vec<GrammarFile>,
    provider: &dyn SourceProvider,
) -> Result<Hir, (SourceMap, Diagnostics)> {
    let mut diags = Diagnostics::new();
    if parsed_files.is_empty() {
        diags.error("E2000", "no grammar files provided");
        return Err((files, diags));
    }

    let ordered_files = collect_grammar_files(&mut files, parsed_files, provider, &mut diags);
    if diags.has_errors() {
        return Err((files, diags));
    }

    let root_file_id = ordered_files[0].file;
    let mut ctx = LowerCtx::new(name, files, diags);
    ctx.lower_all(&ordered_files, root_file_id);

    if ctx.diags.has_errors() {
        Err((ctx.hir.files, ctx.diags))
    } else {
        Ok(ctx.hir)
    }
}

struct FileLoader<'a> {
    files: &'a mut SourceMap,
    preparsed_by_key: FxHashMap<String, GrammarFile>,
    provider: &'a dyn SourceProvider,
    ordered: Vec<GrammarFile>,
    visited: FxHashSet<String>,
    active_stack: Vec<(String, Span)>,
    diags: &'a mut Diagnostics,
}

impl<'a> FileLoader<'a> {
    fn visit_file(&mut self, gf: GrammarFile, canonical_key: String) {
        self.visited.insert(canonical_key.clone());
        self.active_stack.push((canonical_key, Span::dummy()));

        let importer_name = self.files.try_get(gf.file).map(|f| f.name.clone());
        let mut seen_in_file: FxHashMap<String, Span> = FxHashMap::default();

        for item in &gf.items {
            let Item::Use(UseDecl {
                target: UseTarget::File { path, path_span },
                ..
            }) = item
            else {
                continue;
            };

            let rel_key = normalize_rel_path(importer_name.as_deref(), path);
            let resolved = self.provider.resolve_import(importer_name.as_deref(), path);

            let (key, display_name, text_opt) = match resolved {
                Ok((resolved_name, text)) => {
                    let key = normalize_path(&resolved_name);
                    (key, resolved_name, Some(text))
                }
                Err(err) => {
                    if !self.preparsed_by_key.contains_key(&rel_key)
                        && !self.preparsed_by_key.contains_key(path)
                        && !self.active_stack.iter().any(|(k, _)| k == &rel_key)
                        && !self.visited.contains(&rel_key)
                    {
                        self.diags.push(
                            Diagnostic::error("E2001", format!("failed to import `{path}`: {err}"))
                                .with_label(*path_span, "unresolved import"),
                        );
                        continue;
                    }
                    (rel_key.clone(), path.clone(), None)
                }
            };

            if let Some(&prev_span) = seen_in_file.get(&key) {
                self.diags.push(
                    Diagnostic::error("E2002", format!("duplicate file import `{path}`"))
                        .with_label(*path_span, "duplicate import here")
                        .with_secondary(prev_span, "first imported here"),
                );
                continue;
            }
            seen_in_file.insert(key.clone(), *path_span);

            if let Some((_, first_span)) = self.active_stack.iter().find(|(k, _)| k == &key) {
                let mut diag = Diagnostic::error(
                    "E2003",
                    format!("cyclic file import involving `{display_name}`"),
                )
                .with_label(*path_span, "import creates a cycle");
                if !first_span.is_dummy() {
                    diag = diag.with_secondary(*first_span, "cycle begins here");
                }
                self.diags.push(diag);
                continue;
            }

            if self.visited.contains(&key) {
                continue;
            }

            let dep_gf = if let Some(existing) = self
                .preparsed_by_key
                .remove(&key)
                .or_else(|| self.preparsed_by_key.remove(&display_name))
                .or_else(|| self.preparsed_by_key.remove(&rel_key))
                .or_else(|| self.preparsed_by_key.remove(path))
            {
                existing
            } else if let Some(text) = text_opt {
                let fid = self.files.add_file(display_name, text);
                let src = self.files.get(fid).text.clone();
                match crate::syntax::parse_grammar(fid, &src) {
                    Ok(parsed) => parsed,
                    Err(parse_diags) => {
                        self.diags.extend(parse_diags.into_vec());
                        continue;
                    }
                }
            } else {
                continue;
            };

            if let Some(last) = self.active_stack.last_mut() {
                last.1 = *path_span;
            }
            self.visit_file(dep_gf, key);
        }

        self.active_stack.pop();
        self.ordered.push(gf);
    }
}

fn collect_grammar_files(
    files: &mut SourceMap,
    parsed_files: Vec<GrammarFile>,
    provider: &dyn SourceProvider,
    diags: &mut Diagnostics,
) -> Vec<GrammarFile> {
    let mut iter = parsed_files.into_iter();
    let root = iter.next().expect("non-empty checked above");

    let mut preparsed_by_key: FxHashMap<String, GrammarFile> = FxHashMap::default();
    for gf in iter {
        if let Some(sf) = files.try_get(gf.file) {
            let raw = sf.name.clone();
            let norm = normalize_path(&raw);
            preparsed_by_key.entry(raw).or_insert_with(|| gf.clone());
            preparsed_by_key.entry(norm).or_insert(gf);
        }
    }

    let root_key = files
        .try_get(root.file)
        .map(|f| normalize_path(&f.name))
        .unwrap_or_else(|| "<root>".to_string());

    let mut loader = FileLoader {
        files,
        preparsed_by_key,
        provider,
        ordered: Vec::new(),
        visited: FxHashSet::default(),
        active_stack: Vec::new(),
        diags,
    };
    loader.visit_file(root, root_key);

    // Put root file first so root-file ordering is preserved when selecting fallback start_rule.
    if let Some(root_gf) = loader.ordered.pop() {
        loader.ordered.insert(0, root_gf);
    }
    loader.ordered
}

fn normalize_path(path: &str) -> String {
    normalize_components(path.split(['/', '\\']))
}

fn normalize_rel_path(importer: Option<&str>, path: &str) -> String {
    let mut parts: Vec<&str> = Vec::new();
    let is_abs = path.starts_with('/') || path.starts_with('\\');
    if !is_abs
        && let Some(imp) = importer
        && let Some((dir, _)) = imp.rsplit_once(['/', '\\'])
    {
        parts.extend(dir.split(['/', '\\']));
    }
    parts.extend(path.split(['/', '\\']));
    let joined = normalize_components(parts.into_iter());
    if is_abs && !joined.starts_with('/') {
        format!("/{joined}")
    } else {
        joined
    }
}

fn normalize_components<'a>(comps: impl Iterator<Item = &'a str>) -> String {
    let mut stack: Vec<&'a str> = Vec::new();
    for seg in comps {
        match seg {
            "" | "." => {}
            ".." => {
                if let Some(&last) = stack.last() {
                    if last != ".." {
                        stack.pop();
                    } else {
                        stack.push("..");
                    }
                } else {
                    stack.push("..");
                }
            }
            other => stack.push(other),
        }
    }
    stack.join("/")
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
enum CanonExpr {
    Empty,
    Term(TermId),
    Rule(RuleId),
    Seq(Vec<CanonExpr>),
    Alt(Vec<CanonExpr>),
    Repeat {
        body: Box<CanonExpr>,
        min: u32,
        max: Option<u32>,
    },
    Label {
        field: String,
        body: Box<CanonExpr>,
    },
    And(Box<CanonExpr>),
    Not(Box<CanonExpr>),
    Adjacent,
}

#[derive(Debug, Clone)]
struct TemplateDef {
    decl: RuleDecl,
    param_names: Vec<String>,
}

#[derive(Debug, Clone)]
struct ConcreteRule {
    id: RuleId,
    decl: RuleDecl,
}

#[derive(Debug, Clone)]
struct DefinedItem {
    kind: ItemOrigin,
    span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum ItemOrigin {
    StdTerminal {
        module: &'static str,
        name: &'static str,
        term_id: TermId,
    },
    StdTemplate {
        name: &'static str,
    },
    UserTerminal,
    UserRule,
    UserTemplate,
}

struct LowerCtx {
    hir: Hir,
    diags: Diagnostics,

    // Symbol tables
    defined_names: FxHashMap<String, DefinedItem>,
    terminals_by_name: FxHashMap<String, TermId>,
    rules_by_name: FxHashMap<String, RuleId>,
    templates_by_name: FxHashMap<String, TemplateDef>,
    fragments_raw: FxHashMap<String, TerminalDecl>,
    fragments_order: Vec<String>,
    expanded_fragments: FxHashMap<String, (String, RegexFlags)>,

    // Pending declarations collected across files
    raw_terminals: Vec<TerminalDecl>,
    concrete_rules: Vec<ConcreteRule>,
    channel_decls: Vec<ChannelDecl>,
    mode_decls: Vec<ModeDecl>,

    // Modal lexer bookkeeping
    modes_by_name: FxHashMap<String, ModeId>,
    mode_only_terms: FxHashSet<TermId>,
    default_eof_action: EofActionAst,
    default_eof_span: Option<Span>,
    start_mode_span: Option<Span>,
    default_term_actions: FxHashMap<TermId, LexActionAst>,
    default_extra_terminals: Vec<TerminalDecl>,
    default_extra_channels: Vec<ChannelDecl>,
    named_normal_literals: FxHashMap<(String, bool), Option<TermId>>,

    // Channel origin spans for conflict diagnostics
    channel_spans: FxHashMap<TermId, (TokenChannel, Span)>,

    // Deduplication for promoted inline literals/regexes
    inline_literals: FxHashMap<(String, bool), TermId>,
    inline_regexes: FxHashMap<(String, RegexFlags), TermId>,
    anon_lit_counter: u32,
    anon_re_counter: u32,

    // Monomorphization state
    specialization_memo: FxHashMap<(String, Vec<CanonExpr>), RuleId>,
    active_specializations: Vec<(String, Span)>,
    used_rule_names: FxHashSet<String>,

    // Start rule tracking
    start_candidates: Vec<(RuleId, Span)>,
    first_root_non_inline: Option<RuleId>,
    first_any_non_inline: Option<RuleId>,
}

impl LowerCtx {
    fn new(name: &str, files: SourceMap, diags: Diagnostics) -> Self {
        Self {
            hir: Hir::new(name, files),
            diags,
            defined_names: FxHashMap::default(),
            terminals_by_name: FxHashMap::default(),
            rules_by_name: FxHashMap::default(),
            templates_by_name: FxHashMap::default(),
            fragments_raw: FxHashMap::default(),
            fragments_order: Vec::new(),
            expanded_fragments: FxHashMap::default(),
            raw_terminals: Vec::new(),
            concrete_rules: Vec::new(),
            channel_decls: Vec::new(),
            mode_decls: Vec::new(),
            modes_by_name: FxHashMap::default(),
            mode_only_terms: FxHashSet::default(),
            default_eof_action: EofActionAst::None,
            default_eof_span: None,
            start_mode_span: None,
            default_term_actions: FxHashMap::default(),
            default_extra_terminals: Vec::new(),
            default_extra_channels: Vec::new(),
            named_normal_literals: FxHashMap::default(),
            channel_spans: FxHashMap::default(),
            inline_literals: FxHashMap::default(),
            inline_regexes: FxHashMap::default(),
            anon_lit_counter: 0,
            anon_re_counter: 0,
            specialization_memo: FxHashMap::default(),
            active_specializations: Vec::new(),
            used_rule_names: FxHashSet::default(),
            start_candidates: Vec::new(),
            first_root_non_inline: None,
            first_any_non_inline: None,
        }
    }

    fn lower_all(&mut self, files: &[GrammarFile], root_file_id: FileId) {
        // Pass 1: Collect `use std.*`, terminals, fragments, rules, templates, and channels.
        for gf in files {
            self.collect_file_items(gf, gf.file == root_file_id);
        }

        // Pass 2: Expand all fragments and populate `hir.fragments`.
        self.expand_all_fragments();

        // Pass 3: Finalize named `TerminalDecl`s into `hir.terminals`.
        self.finalize_named_terminals();

        // Pass 3b: Register lexer mode names and any mode-only named terminals
        // so parser rules and `as`/`else:` actions can reference them.
        self.register_modes_and_mode_terminals();

        // Pass 4: Apply `skip` and `trivia` channels.
        let channels = std::mem::take(&mut self.channel_decls);
        for decl in channels {
            self.apply_channel_decl(&decl);
        }

        // Pass 5: Lower concrete rules (monomorphizing templates on demand).
        let rules = std::mem::take(&mut self.concrete_rules);
        let empty_env = FxHashMap::default();
        for cr in rules {
            let body = self.lower_rule_body(cr.id, &cr.decl.body, &empty_env);
            self.hir.rules[cr.id].body = body;
        }

        // Pass 6: Resolve `start_rule`.
        self.resolve_start_rule(root_file_id);

        // Pass 7: Lower lexer modes (DEFAULT + user-declared modes with inheritance).
        self.lower_lexer_modes();
    }

    fn collect_file_items(&mut self, gf: &GrammarFile, is_root: bool) {
        let mut file_std_imports: FxHashMap<(String, String), Span> = FxHashMap::default();

        for item in &gf.items {
            match item {
                Item::Use(use_decl) => {
                    if let UseTarget::Module { prefix, names } = &use_decl.target {
                        self.resolve_module_use(
                            prefix,
                            names,
                            use_decl.span,
                            &mut file_std_imports,
                        );
                    }
                }
                Item::Channel(ch) => {
                    self.channel_decls.push(ch.clone());
                }
                Item::Eof(eof_decl) => {
                    if let Some(prev) = self.default_eof_span {
                        self.diags.push(
                            Diagnostic::error("E2029", "duplicate top-level `eof` directive")
                                .with_label(eof_decl.span, "duplicate `eof` directive here")
                                .with_secondary(prev, "first defined here"),
                        );
                    } else {
                        self.default_eof_action = eof_decl.action.clone();
                        self.default_eof_span = Some(eof_decl.span);
                    }
                }
                Item::Terminal(term) => {
                    self.collect_terminal_decl(term);
                }
                Item::Mode(mode) => {
                    self.mode_decls.push(mode.clone());
                }
                Item::Rule(rule) => {
                    self.collect_rule_decl(rule, is_root);
                }
            }
        }
    }

    fn resolve_module_use(
        &mut self,
        prefix: &[Ident],
        names: &[Ident],
        decl_span: Span,
        file_std_imports: &mut FxHashMap<(String, String), Span>,
    ) {
        let module_path: String = prefix
            .iter()
            .map(|id| id.name.as_str())
            .collect::<Vec<_>>()
            .join(".");
        let prefix_span = prefix
            .iter()
            .fold(Span::dummy(), |acc, id| acc.merge(id.span));
        let mod_span = if prefix_span.is_dummy() {
            decl_span
        } else {
            prefix_span
        };

        if !stdlib::is_std_module(&module_path) {
            self.diags.push(
                Diagnostic::error("E2004", format!("unknown module `{module_path}`"))
                    .with_label(mod_span, "not a recognized `std` module"),
            );
            return;
        }

        if module_path == "std" {
            for ident in names {
                if ident.name == "*" {
                    for tpl in stdlib::all_templates() {
                        self.import_std_template(*tpl, ident.span, file_std_imports, true);
                    }
                    continue;
                }
                if let Some(tpl) = stdlib::lookup_template(&ident.name) {
                    self.import_std_template(tpl, ident.span, file_std_imports, false);
                } else {
                    let submod = format!("std.{}", ident.name);
                    let mut diag = Diagnostic::error(
                        "E2005",
                        format!("unknown item `{}` in module `std`", ident.name),
                    )
                    .with_label(ident.span, "not found in `std`");
                    if stdlib::is_std_module(&submod) {
                        diag = diag.with_note(format!(
                            "`{submod}` is a submodule; import specific items such as `use {submod}.*`"
                        ));
                    }
                    self.diags.push(diag);
                }
            }
            return;
        }

        let Some(mod_terms) = stdlib::lookup_module_terminals(&module_path) else {
            return;
        };

        for ident in names {
            if ident.name == "*" {
                for term in mod_terms {
                    self.import_std_terminal(*term, ident.span, file_std_imports, true);
                }
                continue;
            }
            if let Some(std_term) = stdlib::lookup_terminal(&module_path, &ident.name) {
                self.import_std_terminal(std_term, ident.span, file_std_imports, false);
            } else {
                self.diags.push(
                    Diagnostic::error(
                        "E2005",
                        format!(
                            "unknown terminal `{}` in module `{module_path}`",
                            ident.name
                        ),
                    )
                    .with_label(ident.span, "not found in module"),
                );
            }
        }
    }

    fn import_std_terminal(
        &mut self,
        std_term: stdlib::StdTerminal,
        span: Span,
        file_std_imports: &mut FxHashMap<(String, String), Span>,
        from_glob: bool,
    ) {
        let import_key = (std_term.module.to_string(), std_term.name.to_string());
        if let Some(&prev_span) = file_std_imports.get(&import_key) {
            if !from_glob {
                self.diags.push(
                    Diagnostic::error(
                        "E2006",
                        format!(
                            "duplicate import of `{}.{}`",
                            std_term.module, std_term.name
                        ),
                    )
                    .with_label(span, "duplicate import here")
                    .with_secondary(prev_span, "first imported here"),
                );
            }
            return;
        }
        file_std_imports.insert(import_key, span);

        if let Some(existing) = self.defined_names.get(std_term.name) {
            match &existing.kind {
                ItemOrigin::StdTerminal { module, name, .. }
                    if *module == std_term.module && *name == std_term.name =>
                {
                    // Same std terminal imported in another file: share seamlessly.
                    return;
                }
                ItemOrigin::StdTerminal { module, .. } => {
                    self.diags.push(
                        Diagnostic::error(
                            "E2007",
                            format!(
                                "conflicting import of `{}` from `{}` (already imported from `{module}`)",
                                std_term.name, std_term.module
                            ),
                        )
                        .with_label(span, "conflicting import")
                        .with_secondary(existing.span, "previously imported here"),
                    );
                    return;
                }
                _ => {
                    self.diags.push(
                        Diagnostic::error(
                            "E2007",
                            format!(
                                "imported terminal `{}` conflicts with existing definition",
                                std_term.name
                            ),
                        )
                        .with_label(span, "conflicts here")
                        .with_secondary(existing.span, "previously defined here"),
                    );
                    return;
                }
            }
        }

        let id = self.hir.terminals.alloc_with(|id| Terminal {
            id,
            name: std_term.name.to_string(),
            display: std_term.name.to_string(),
            kind: TerminalKind::Regex {
                pattern: std_term.pattern.to_string(),
                flags: RegexFlags::default(),
            },
            priority: std_term.priority,
            channel: TokenChannel::Normal,
            anonymous: false,
            span,
        });
        self.terminals_by_name.insert(std_term.name.to_string(), id);
        self.defined_names.insert(
            std_term.name.to_string(),
            DefinedItem {
                kind: ItemOrigin::StdTerminal {
                    module: std_term.module,
                    name: std_term.name,
                    term_id: id,
                },
                span,
            },
        );
    }

    fn import_std_template(
        &mut self,
        tpl: stdlib::StdTemplate,
        span: Span,
        file_std_imports: &mut FxHashMap<(String, String), Span>,
        from_glob: bool,
    ) {
        let import_key = (tpl.module.to_string(), tpl.name.to_string());
        if let Some(&prev_span) = file_std_imports.get(&import_key) {
            if !from_glob {
                self.diags.push(
                    Diagnostic::error(
                        "E2006",
                        format!("duplicate import of `{}.{}`", tpl.module, tpl.name),
                    )
                    .with_label(span, "duplicate import here")
                    .with_secondary(prev_span, "first imported here"),
                );
            }
            return;
        }
        file_std_imports.insert(import_key, span);

        if let Some(existing) = self.defined_names.get(tpl.name) {
            match &existing.kind {
                ItemOrigin::StdTemplate { name } if *name == tpl.name => {
                    return;
                }
                _ => {
                    self.diags.push(
                        Diagnostic::error(
                            "E2007",
                            format!(
                                "imported template `{}` conflicts with existing definition",
                                tpl.name
                            ),
                        )
                        .with_label(span, "conflicts here")
                        .with_secondary(existing.span, "previously defined here"),
                    );
                    return;
                }
            }
        }

        let decl = tpl.to_rule_decl(span);
        let param_names = tpl.params.iter().map(|s| (*s).to_string()).collect();
        self.templates_by_name
            .insert(tpl.name.to_string(), TemplateDef { decl, param_names });
        self.defined_names.insert(
            tpl.name.to_string(),
            DefinedItem {
                kind: ItemOrigin::StdTemplate { name: tpl.name },
                span,
            },
        );
    }

    fn collect_terminal_decl(&mut self, decl: &TerminalDecl) {
        if decl.is_fragment {
            if let Some(prev) = self.fragments_raw.get(&decl.name.name) {
                self.diags.push(
                    Diagnostic::error("E2008", format!("duplicate fragment `{}`", decl.name.name))
                        .with_label(decl.name.span, "redefined here")
                        .with_secondary(prev.name.span, "first defined here"),
                );
                return;
            }
            self.fragments_order.push(decl.name.name.clone());
            self.fragments_raw
                .insert(decl.name.name.clone(), decl.clone());
            return;
        }

        if let Some(prev) = self.defined_names.get(&decl.name.name) {
            self.diags.push(
                Diagnostic::error(
                    "E2008",
                    format!("duplicate definition of `{}`", decl.name.name),
                )
                .with_label(decl.name.span, "redefined here")
                .with_secondary(prev.span, "first defined here"),
            );
            return;
        }

        self.defined_names.insert(
            decl.name.name.clone(),
            DefinedItem {
                kind: ItemOrigin::UserTerminal,
                span: decl.name.span,
            },
        );
        self.raw_terminals.push(decl.clone());
    }

    fn collect_rule_decl(&mut self, decl: &RuleDecl, is_root: bool) {
        if let Some(prev) = self.defined_names.get(&decl.name.name) {
            self.diags.push(
                Diagnostic::error(
                    "E2008",
                    format!("duplicate definition of `{}`", decl.name.name),
                )
                .with_label(decl.name.span, "redefined here")
                .with_secondary(prev.span, "first defined here"),
            );
            return;
        }

        if !decl.params.is_empty() {
            if decl.is_start {
                self.diags.push(
                    Diagnostic::error(
                        "E2009",
                        format!(
                            "parameterized rule `{}` cannot be marked `start`",
                            decl.name.name
                        ),
                    )
                    .with_label(decl.name.span, "cannot be start rule"),
                );
            }

            let mut param_names = Vec::with_capacity(decl.params.len());
            let mut seen_params: FxHashMap<&str, Span> = FxHashMap::default();
            for p in &decl.params {
                if let Some(&prev_span) = seen_params.get(p.name.as_str()) {
                    self.diags.push(
                        Diagnostic::error(
                            "E2010",
                            format!(
                                "duplicate parameter `{}` in rule `{}`",
                                p.name, decl.name.name
                            ),
                        )
                        .with_label(p.span, "duplicate parameter")
                        .with_secondary(prev_span, "first declared here"),
                    );
                } else {
                    seen_params.insert(&p.name, p.span);
                }
                param_names.push(p.name.clone());
            }

            self.defined_names.insert(
                decl.name.name.clone(),
                DefinedItem {
                    kind: ItemOrigin::UserTemplate,
                    span: decl.name.span,
                },
            );
            self.templates_by_name.insert(
                decl.name.name.clone(),
                TemplateDef {
                    decl: decl.clone(),
                    param_names,
                },
            );
            return;
        }

        let placeholder_expr = self.hir.exprs.alloc(Expr {
            kind: ExprKind::Empty,
            span: decl.span,
        });
        let visibility = if decl.is_inline {
            RuleVisibility::Inline
        } else {
            RuleVisibility::Normal
        };
        let id = self.hir.rules.alloc_with(|id| Rule {
            id,
            name: decl.name.name.clone(),
            visibility,
            body: RuleBody::Ebnf(placeholder_expr),
            single_arm_disambig: ArmDisambig::default(),
            span: decl.span,
        });

        self.used_rule_names.insert(decl.name.name.clone());
        self.rules_by_name.insert(decl.name.name.clone(), id);
        self.defined_names.insert(
            decl.name.name.clone(),
            DefinedItem {
                kind: ItemOrigin::UserRule,
                span: decl.name.span,
            },
        );
        self.concrete_rules.push(ConcreteRule {
            id,
            decl: decl.clone(),
        });

        if decl.is_start {
            self.start_candidates.push((id, decl.name.span));
        }
        if !decl.is_inline {
            if is_root && self.first_root_non_inline.is_none() {
                self.first_root_non_inline = Some(id);
            }
            if self.first_any_non_inline.is_none() {
                self.first_any_non_inline = Some(id);
            }
        }
    }

    fn expand_all_fragments(&mut self) {
        let order = self.fragments_order.clone();
        let mut visiting: Vec<(String, Span)> = Vec::new();
        for name in order {
            let _ = self.expand_fragment_by_name(&name, Span::dummy(), &mut visiting);
        }
    }

    fn expand_fragment_by_name(
        &mut self,
        name: &str,
        ref_span: Span,
        visiting: &mut Vec<(String, Span)>,
    ) -> Option<(String, RegexFlags)> {
        if let Some(cached) = self.expanded_fragments.get(name) {
            return Some(cached.clone());
        }

        if let Some((_, first_span)) = visiting.iter().find(|(n, _)| n == name) {
            let mut diag = Diagnostic::error(
                "E2012",
                format!("cyclic fragment reference involving `{name}`"),
            )
            .with_label(ref_span, "cyclic reference here");
            if !first_span.is_dummy() && *first_span != ref_span {
                diag = diag.with_secondary(*first_span, "fragment defined here");
            }
            self.diags.push(diag);
            return None;
        }

        let decl = self.fragments_raw.get(name).cloned()?;

        visiting.push((name.to_string(), decl.name.span));

        let (expanded_pat, flags) = match &decl.value {
            TerminalValue::Literal {
                value,
                case_insensitive,
                ..
            } => {
                let pat = if *case_insensitive {
                    format!("(?i-u:{})", regex_syntax::escape(value))
                } else {
                    regex_syntax::escape(value)
                };
                (pat, RegexFlags::default())
            }
            TerminalValue::Regex {
                pattern,
                flags,
                span,
            } => {
                let parsed_flags = parse_regex_flags(flags, *span, &mut self.diags);
                let expanded =
                    self.expand_pattern_fragments_inner(pattern, parsed_flags, *span, visiting);
                (expanded, parsed_flags)
            }
        };

        visiting.pop();

        self.hir.fragments.alloc_with(|id| Fragment {
            id,
            name: decl.name.name.clone(),
            pattern: expanded_pat.clone(),
            flags,
            span: decl.span,
        });
        let res = (expanded_pat, flags);
        self.expanded_fragments
            .insert(name.to_string(), res.clone());
        Some(res)
    }

    fn expand_pattern_fragments(
        &mut self,
        pattern: &str,
        outer_flags: RegexFlags,
        span: Span,
    ) -> String {
        let mut visiting = Vec::new();
        self.expand_pattern_fragments_inner(pattern, outer_flags, span, &mut visiting)
    }

    fn expand_pattern_fragments_inner(
        &mut self,
        pattern: &str,
        outer_flags: RegexFlags,
        span: Span,
        visiting: &mut Vec<(String, Span)>,
    ) -> String {
        let bytes = pattern.as_bytes();
        let mut out = String::with_capacity(pattern.len());
        let mut i = 0;
        let mut class_depth: usize = 0;
        let mut class_start_pending = false;

        while i < bytes.len() {
            if class_depth > 0 {
                if class_start_pending && bytes[i] == b']' {
                    class_start_pending = false;
                    out.push(']');
                    i += 1;
                    continue;
                }
                class_start_pending = false;

                if bytes[i] == b'\\' {
                    out.push('\\');
                    i += 1;
                    if let Some(ch) = pattern[i..].chars().next() {
                        out.push(ch);
                        i += ch.len_utf8();
                    }
                } else if bytes[i] == b'[' {
                    class_depth += 1;
                    out.push('[');
                    i += 1;
                    if bytes.get(i) == Some(&b'^') {
                        out.push('^');
                        i += 1;
                    }
                    class_start_pending = true;
                } else if bytes[i] == b']' {
                    class_depth -= 1;
                    out.push(']');
                    i += 1;
                } else if let Some(ch) = pattern[i..].chars().next() {
                    out.push(ch);
                    i += ch.len_utf8();
                }
                continue;
            }

            if outer_flags.ignore_whitespace && bytes[i] == b'#' {
                if let Some(nl_rel) = pattern[i..].find('\n') {
                    out.push_str(&pattern[i..=i + nl_rel]);
                    i += nl_rel + 1;
                } else {
                    out.push_str(&pattern[i..]);
                    break;
                }
                continue;
            }

            if bytes[i] == b'\\' {
                if i + 1 >= bytes.len() {
                    out.push('\\');
                    break;
                }
                if bytes[i + 1] == b'Q' {
                    if let Some(end_rel) = pattern[i + 2..].find("\\E") {
                        let end = i + 2 + end_rel + 2;
                        out.push_str(&pattern[i..end]);
                        i = end;
                    } else {
                        out.push_str(&pattern[i..]);
                        break;
                    }
                    continue;
                }
                if (bytes[i + 1] == b'p'
                    || bytes[i + 1] == b'P'
                    || bytes[i + 1] == b'u'
                    || bytes[i + 1] == b'U'
                    || bytes[i + 1] == b'x')
                    && bytes.get(i + 2) == Some(&b'{')
                    && let Some(close_rel) = pattern[i + 3..].find('}')
                {
                    let end = i + 3 + close_rel + 1;
                    out.push_str(&pattern[i..end]);
                    i = end;
                    continue;
                }
                out.push('\\');
                i += 1;
                if let Some(ch) = pattern[i..].chars().next() {
                    out.push(ch);
                    i += ch.len_utf8();
                }
                continue;
            }

            if bytes[i] == b'[' {
                class_depth = 1;
                out.push('[');
                i += 1;
                if bytes.get(i) == Some(&b'^') {
                    out.push('^');
                    i += 1;
                }
                class_start_pending = true;
                continue;
            }

            if bytes[i] == b'{'
                && let Some(close_rel) = pattern[i + 1..].find('}')
            {
                let inner = &pattern[i + 1..i + 1 + close_rel];
                if is_fragment_ident(inner) {
                    if self.fragments_raw.contains_key(inner) {
                        if let Some((frag_pat, frag_flags)) =
                            self.expand_fragment_by_name(inner, span, visiting)
                        {
                            push_grouped_fragment(&mut out, &frag_pat, frag_flags, outer_flags);
                        }
                    } else {
                        let mut diag = Diagnostic::error(
                            "E2013",
                            format!("undefined fragment `{inner}` in regex pattern"),
                        )
                        .with_label(span, "references undefined fragment");
                        if self.terminals_by_name.contains_key(inner) {
                            diag = diag
                                .with_note(format!("`{inner}` is a terminal, not a `fragment`"));
                        }
                        self.diags.push(diag);
                    }
                    i += 1 + close_rel + 1;
                    continue;
                }
            }

            if let Some(ch) = pattern[i..].chars().next() {
                out.push(ch);
                i += ch.len_utf8();
            }
        }

        out
    }

    fn finalize_named_terminals(&mut self) {
        let raw = std::mem::take(&mut self.raw_terminals);
        for decl in raw {
            // Top-level aliased rules (`FOO = /.../ -> as BAR ...`) emit BAR rather
            // than allocating a new parser-visible `TermId`.
            if decl.action.as_ref().is_some_and(|a| a.alias.is_some()) {
                self.default_extra_terminals.push(decl);
                continue;
            }
            let lit_key = match &decl.value {
                TerminalValue::Literal {
                    value,
                    case_insensitive,
                    ..
                } => Some((
                    if *case_insensitive {
                        value.to_ascii_lowercase()
                    } else {
                        value.clone()
                    },
                    *case_insensitive,
                )),
                TerminalValue::Regex { .. } => None,
            };
            let (kind, display, priority) = match decl.value {
                TerminalValue::Literal {
                    value,
                    case_insensitive,
                    ..
                } => {
                    let display = format!("{value:?}");
                    let kind = if case_insensitive {
                        TerminalKind::CiLiteral(value)
                    } else {
                        TerminalKind::Literal(value)
                    };
                    (kind, display, 200)
                }
                TerminalValue::Regex {
                    pattern,
                    flags,
                    span,
                } => {
                    let parsed_flags = parse_regex_flags(&flags, span, &mut self.diags);
                    let expanded = self.expand_pattern_fragments(&pattern, parsed_flags, span);
                    (
                        TerminalKind::Regex {
                            pattern: expanded,
                            flags: parsed_flags,
                        },
                        decl.name.name.clone(),
                        100,
                    )
                }
            };

            let id = self.hir.terminals.alloc_with(|id| Terminal {
                id,
                name: decl.name.name.clone(),
                display,
                kind,
                priority,
                channel: TokenChannel::Normal,
                anonymous: false,
                span: decl.span,
            });
            self.terminals_by_name.insert(decl.name.name, id);
            if let Some(act) = decl.action {
                self.default_term_actions.insert(id, act);
            }
            if let Some(lit) = lit_key {
                self.named_normal_literals
                    .entry(lit)
                    .and_modify(|slot| *slot = None)
                    .or_insert(Some(id));
            }
        }
    }

    fn register_modes_and_mode_terminals(&mut self) {
        self.modes_by_name
            .insert("DEFAULT".to_string(), ModeId::from_index(0));
        let mut seen_mode_spans: FxHashMap<String, Span> = FxHashMap::default();
        let mut next_idx = 1usize;

        let mode_decls = self.mode_decls.clone();
        for m in &mode_decls {
            if m.name.name == "DEFAULT" {
                self.diags.push(
                    Diagnostic::error("E2008", "cannot redeclare built-in lexer mode `DEFAULT`")
                        .with_label(m.name.span, "reserved mode name"),
                );
                continue;
            }
            if let Some(&prev) = seen_mode_spans.get(&m.name.name) {
                self.diags.push(
                    Diagnostic::error("E2008", format!("duplicate lexer mode `{}`", m.name.name))
                        .with_label(m.name.span, "redefined here")
                        .with_secondary(prev, "first defined here"),
                );
                continue;
            }
            seen_mode_spans.insert(m.name.name.clone(), m.name.span);
            let mode_id = ModeId::from_index(next_idx);
            self.modes_by_name.insert(m.name.name.clone(), mode_id);
            next_idx += 1;
            if m.is_start {
                if let Some(prev) = self.start_mode_span {
                    self.diags.push(
                        Diagnostic::error("E2029", "duplicate `start mode` declaration")
                            .with_label(m.name.span, "second `start mode` here")
                            .with_secondary(prev, "first `start mode` declared here"),
                    );
                } else {
                    self.hir.start_mode = mode_id;
                    self.start_mode_span = Some(m.name.span);
                }
            }

            if let EofActionAst::Dedent { term, .. } = &m.eof_action {
                self.register_synthetic_terminal(term);
            }

            for item in &m.items {
                match item {
                    ModeItem::Channel(c) => {
                        if let Some(ref act) = c.action
                            && let Some(ref ind) = act.indent
                        {
                            self.register_synthetic_terminal(&ind.indent_term);
                            self.register_synthetic_terminal(&ind.dedent_term);
                        }
                    }
                    ModeItem::Terminal(t) => {
                        if let Some(ref act) = t.action
                            && let Some(ref ind) = act.indent
                        {
                            self.register_synthetic_terminal(&ind.indent_term);
                            self.register_synthetic_terminal(&ind.dedent_term);
                        }
                        if t.action.as_ref().is_some_and(|a| a.alias.is_some()) {
                            continue;
                        }
                        if self.terminals_by_name.contains_key(&t.name.name) {
                            continue;
                        }
                        let (kind, display, priority) = match &t.value {
                            TerminalValue::Literal {
                                value,
                                case_insensitive,
                                ..
                            } => (
                                if *case_insensitive {
                                    TerminalKind::CiLiteral(value.clone())
                                } else {
                                    TerminalKind::Literal(value.clone())
                                },
                                format!("{value:?}"),
                                200,
                            ),
                            TerminalValue::Regex {
                                pattern,
                                flags,
                                span,
                            } => {
                                let parsed_flags = parse_regex_flags(flags, *span, &mut self.diags);
                                let expanded =
                                    self.expand_pattern_fragments(pattern, parsed_flags, *span);
                                (
                                    TerminalKind::Regex {
                                        pattern: expanded,
                                        flags: parsed_flags,
                                    },
                                    t.name.name.clone(),
                                    100,
                                )
                            }
                        };
                        let id = self.hir.terminals.alloc_with(|id| Terminal {
                            id,
                            name: t.name.name.clone(),
                            display,
                            kind,
                            priority,
                            channel: TokenChannel::Normal,
                            anonymous: false,
                            span: t.span,
                        });
                        self.terminals_by_name.insert(t.name.name.clone(), id);
                        self.mode_only_terms.insert(id);
                    }
                }
            }
        }

        // Also register synthetic INDENT/DEDENT terminals referenced in top-level rules/channels/eof.
        if let EofActionAst::Dedent { term, .. } = self.default_eof_action.clone() {
            self.register_synthetic_terminal(&term);
        }
        let top_acts: Vec<LexActionAst> = self
            .default_term_actions
            .values()
            .cloned()
            .chain(
                self.default_extra_terminals
                    .iter()
                    .filter_map(|t| t.action.clone()),
            )
            .chain(self.channel_decls.iter().filter_map(|c| c.action.clone()))
            .collect();
        for act in top_acts {
            if let Some(ref ind) = act.indent {
                self.register_synthetic_terminal(&ind.indent_term);
                self.register_synthetic_terminal(&ind.dedent_term);
            }
        }
    }

    fn register_synthetic_terminal(&mut self, ident: &Ident) {
        if self.terminals_by_name.contains_key(&ident.name) {
            return;
        }
        let id = self.hir.terminals.alloc_with(|id| Terminal {
            id,
            name: ident.name.clone(),
            display: ident.name.clone(),
            kind: TerminalKind::Literal(String::new()),
            priority: 100,
            channel: TokenChannel::Normal,
            anonymous: false,
            span: ident.span,
        });
        self.terminals_by_name.insert(ident.name.clone(), id);
        self.mode_only_terms.insert(id);
    }

    fn apply_channel_decl(&mut self, decl: &ChannelDecl) {
        let target_channel = match decl.kind {
            ChannelKind::Skip => TokenChannel::Skip,
            ChannelKind::Trivia => TokenChannel::Trivia,
        };

        // Top-level channel rules with lexer actions or literal targets become
        // DEFAULT-mode lexer rules directly (without forcing a bogus normal terminal).
        let has_literal_target = decl
            .targets
            .iter()
            .any(|t| matches!(t, ChannelTarget::Literal { .. }));
        if decl.action.is_some() || has_literal_target {
            if decl.targets.len() == 1
                && let ChannelTarget::Ident(ident) = &decl.targets[0]
            {
                if let Some(&term_id) = self.terminals_by_name.get(&ident.name) {
                    self.assign_terminal_channel(term_id, target_channel, ident.span);
                    if let Some(act) = &decl.action {
                        self.default_term_actions.insert(term_id, act.clone());
                    }
                } else {
                    self.emit_undefined_channel_terminal(ident, target_channel);
                }
                return;
            }
            self.default_extra_channels.push(decl.clone());
            return;
        }

        for target in &decl.targets {
            match target {
                ChannelTarget::Ident(ident) => {
                    let Some(&term_id) = self.terminals_by_name.get(&ident.name) else {
                        self.emit_undefined_channel_terminal(ident, target_channel);
                        continue;
                    };
                    self.assign_terminal_channel(term_id, target_channel, ident.span);
                }
                ChannelTarget::Literal { .. } => unreachable!(),
                ChannelTarget::Regex {
                    pattern,
                    flags,
                    span,
                } => {
                    let term_id = self.promote_regex(pattern, flags, *span);
                    self.assign_terminal_channel(term_id, target_channel, *span);
                }
            }
        }
    }

    fn emit_undefined_channel_terminal(&mut self, ident: &Ident, target_channel: TokenChannel) {
        let mut diag = Diagnostic::error(
            "E2014",
            format!(
                "undefined terminal `{}` in `{}` channel",
                ident.name,
                channel_name(target_channel)
            ),
        )
        .with_label(ident.span, "undefined terminal");
        if self.fragments_raw.contains_key(&ident.name) {
            diag = diag.with_note(format!(
                "`{}` is a `fragment`, which does not produce tokens",
                ident.name
            ));
        } else if self.rules_by_name.contains_key(&ident.name)
            || self.templates_by_name.contains_key(&ident.name)
        {
            diag = diag.with_note(format!("`{}` is a rule, not a terminal", ident.name));
        } else if let Some(sug) = stdlib::suggest_std_import(&ident.name) {
            diag = diag.with_note(format!("help: import it with `use {sug}`"));
        }
        self.diags.push(diag);
    }

    fn assign_terminal_channel(&mut self, term_id: TermId, channel: TokenChannel, span: Span) {
        if let Some(&(prev_channel, prev_span)) = self.channel_spans.get(&term_id) {
            if prev_channel != channel {
                let term_name = self.hir.terminals[term_id].display.clone();
                self.diags.push(
                    Diagnostic::error(
                        "E2015",
                        format!(
                            "terminal `{term_name}` cannot be marked as both `{}` and `{}`",
                            channel_name(prev_channel),
                            channel_name(channel)
                        ),
                    )
                    .with_label(span, format!("marked `{}` here", channel_name(channel)))
                    .with_secondary(
                        prev_span,
                        format!("previously marked `{}` here", channel_name(prev_channel)),
                    ),
                );
            }
            return;
        }

        self.channel_spans.insert(term_id, (channel, span));
        self.hir.terminals[term_id].channel = channel;
        match channel {
            TokenChannel::Skip => self.hir.skip_terms.push(term_id),
            TokenChannel::Trivia => self.hir.trivia_terms.push(term_id),
            TokenChannel::Normal => {}
        }
    }

    fn promote_literal(&mut self, value: &str, case_insensitive: bool, span: Span) -> TermId {
        let key = (
            if case_insensitive {
                value.to_ascii_lowercase()
            } else {
                value.to_string()
            },
            case_insensitive,
        );
        if let Some(Some(named_id)) = self.named_normal_literals.get(&key)
            && self.hir.terminals[*named_id].channel == TokenChannel::Normal
        {
            return *named_id;
        }
        if let Some(&id) = self.inline_literals.get(&key) {
            return id;
        }
        let name = loop {
            let cand = format!("__lit_{}", self.anon_lit_counter);
            self.anon_lit_counter += 1;
            if !self.terminals_by_name.contains_key(&cand) {
                break cand;
            }
        };
        let display = format!("{value:?}");
        let kind = if case_insensitive {
            TerminalKind::CiLiteral(value.to_string())
        } else {
            TerminalKind::Literal(value.to_string())
        };
        let id = self.hir.terminals.alloc_with(|id| Terminal {
            id,
            name,
            display,
            kind,
            priority: 200,
            channel: TokenChannel::Normal,
            anonymous: true,
            span,
        });
        self.inline_literals.insert(key, id);
        id
    }

    fn promote_regex(&mut self, pattern: &str, flags_str: &str, span: Span) -> TermId {
        let flags = parse_regex_flags(flags_str, span, &mut self.diags);
        let expanded = self.expand_pattern_fragments(pattern, flags, span);
        let key = (expanded.clone(), flags);
        if let Some(&id) = self.inline_regexes.get(&key) {
            return id;
        }
        let name = loop {
            let cand = format!("__re_{}", self.anon_re_counter);
            self.anon_re_counter += 1;
            if !self.terminals_by_name.contains_key(&cand) {
                break cand;
            }
        };
        let display = if flags_str.is_empty() {
            format!("/{pattern}/")
        } else {
            format!("/{pattern}/{flags_str}")
        };
        let id = self.hir.terminals.alloc_with(|id| Terminal {
            id,
            name,
            display,
            kind: TerminalKind::Regex {
                pattern: expanded,
                flags,
            },
            priority: 100,
            channel: TokenChannel::Normal,
            anonymous: true,
            span,
        });
        self.inline_regexes.insert(key, id);
        id
    }

    fn lower_rule_body(
        &mut self,
        self_rule: RuleId,
        body: &AstRuleBody,
        env: &FxHashMap<String, CanonExpr>,
    ) -> RuleBody {
        match body {
            AstRuleBody::Arms(arms) => {
                if arms.is_empty() {
                    let empty = self.hir.exprs.alloc(Expr {
                        kind: ExprKind::Empty,
                        span: self.hir.rules[self_rule].span,
                    });
                    return RuleBody::Ebnf(empty);
                }
                if arms.len() == 1 && arms[0].variant.is_none() {
                    let expr = self.lower_surface_expr(&arms[0].expr, env);
                    let disambig = self.lower_arm_disambig(arms[0].disambig.as_ref());
                    self.hir.rules[self_rule].single_arm_disambig = disambig;
                    return RuleBody::Ebnf(expr);
                }
                let mut alt_arms = Vec::with_capacity(arms.len());
                let mut merged_span = Span::dummy();
                for arm in arms {
                    let expr = self.lower_surface_expr(&arm.expr, env);
                    let disambig = self.lower_arm_disambig(arm.disambig.as_ref());
                    merged_span = merged_span.merge(arm.span);
                    alt_arms.push(AltArm {
                        expr,
                        variant: arm.variant.as_ref().map(|v| v.name.clone()),
                        disambig,
                        span: arm.span,
                    });
                }
                let root = self.hir.exprs.alloc(Expr {
                    kind: ExprKind::Alt(alt_arms),
                    span: merged_span,
                });
                RuleBody::Ebnf(root)
            }
            AstRuleBody::Precedence { atoms, tiers } => {
                let op_rule_id = self.lower_precedence_body(self_rule, atoms, tiers, env);
                RuleBody::Operators(op_rule_id)
            }
        }
    }

    fn lower_surface_expr(
        &mut self,
        expr: &SurfaceExpr,
        env: &FxHashMap<String, CanonExpr>,
    ) -> ExprId {
        match expr {
            SurfaceExpr::Empty(span) => self.hir.exprs.alloc(Expr {
                kind: ExprKind::Empty,
                span: *span,
            }),
            SurfaceExpr::Literal {
                value,
                case_insensitive,
                span,
            } => {
                let tid = self.promote_literal(value, *case_insensitive, *span);
                self.hir.exprs.alloc(Expr {
                    kind: ExprKind::Term(tid),
                    span: *span,
                })
            }
            SurfaceExpr::Regex {
                pattern,
                flags,
                span,
            } => {
                let tid = self.promote_regex(pattern, flags, *span);
                self.hir.exprs.alloc(Expr {
                    kind: ExprKind::Term(tid),
                    span: *span,
                })
            }
            SurfaceExpr::Group { inner, .. } => self.lower_surface_expr(inner, env),
            SurfaceExpr::Seq { items, span } => {
                if items.is_empty() {
                    return self.hir.exprs.alloc(Expr {
                        kind: ExprKind::Empty,
                        span: *span,
                    });
                }
                if items.len() == 1 {
                    return self.lower_surface_expr(&items[0], env);
                }
                let lowered: Vec<ExprId> = items
                    .iter()
                    .map(|it| self.lower_surface_expr(it, env))
                    .collect();
                self.hir.exprs.alloc(Expr {
                    kind: ExprKind::Seq(lowered),
                    span: *span,
                })
            }
            SurfaceExpr::Alt { arms, span } => {
                if arms.is_empty() {
                    return self.hir.exprs.alloc(Expr {
                        kind: ExprKind::Empty,
                        span: *span,
                    });
                }
                if arms.len() == 1 {
                    return self.lower_surface_expr(&arms[0], env);
                }
                let lowered: Vec<AltArm> = arms
                    .iter()
                    .map(|arm| AltArm {
                        expr: self.lower_surface_expr(arm, env),
                        variant: None,
                        disambig: ArmDisambig::default(),
                        span: arm.span(),
                    })
                    .collect();
                self.hir.exprs.alloc(Expr {
                    kind: ExprKind::Alt(lowered),
                    span: *span,
                })
            }
            SurfaceExpr::Repeat { inner, kind, span } => {
                let body = self.lower_surface_expr(inner, env);
                let (min, max) = match kind {
                    RepeatKind::Optional => (0, Some(1)),
                    RepeatKind::ZeroOrMore => (0, None),
                    RepeatKind::OneOrMore => (1, None),
                };
                self.hir.exprs.alloc(Expr {
                    kind: ExprKind::Repeat { body, min, max },
                    span: *span,
                })
            }
            SurfaceExpr::Label { name, expr, span } => {
                let body = self.lower_surface_expr(expr, env);
                let field = self.hir.intern_field(&name.name);
                self.hir.exprs.alloc(Expr {
                    kind: ExprKind::Label { field, body },
                    span: *span,
                })
            }
            SurfaceExpr::And { inner, span } => {
                let body = self.lower_surface_expr(inner, env);
                self.hir.exprs.alloc(Expr {
                    kind: ExprKind::And(body),
                    span: *span,
                })
            }
            SurfaceExpr::Not { inner, span } => {
                let body = self.lower_surface_expr(inner, env);
                self.hir.exprs.alloc(Expr {
                    kind: ExprKind::Not(body),
                    span: *span,
                })
            }
            SurfaceExpr::Adjacent(span) => self.hir.exprs.alloc(Expr {
                kind: ExprKind::Adjacent,
                span: *span,
            }),
            SurfaceExpr::Ident { name, args, span } => {
                let canon = self.resolve_ident_to_canon(name, args, *span, env);
                self.materialize_canon_expr(&canon, *span)
            }
        }
    }

    fn resolve_ident_to_canon(
        &mut self,
        ident: &Ident,
        args: &[SurfaceExpr],
        call_span: Span,
        env: &FxHashMap<String, CanonExpr>,
    ) -> CanonExpr {
        if let Some(bound) = env.get(&ident.name).cloned() {
            if !args.is_empty() {
                self.diags.push(
                    Diagnostic::error(
                        "E2016",
                        format!(
                            "template parameter `{}` cannot take type arguments",
                            ident.name
                        ),
                    )
                    .with_label(call_span, "unexpected arguments"),
                );
            }
            return bound;
        }

        if let Some(&tid) = self.terminals_by_name.get(&ident.name) {
            if !args.is_empty() {
                self.diags.push(
                    Diagnostic::error(
                        "E2017",
                        format!("terminal `{}` does not accept arguments", ident.name),
                    )
                    .with_label(call_span, "unexpected arguments"),
                );
            }
            return CanonExpr::Term(tid);
        }

        if let Some(&rid) = self.rules_by_name.get(&ident.name) {
            if !args.is_empty() {
                self.diags.push(
                    Diagnostic::error(
                        "E2017",
                        format!("rule `{}` does not accept arguments", ident.name),
                    )
                    .with_label(call_span, "unexpected arguments"),
                );
            }
            return CanonExpr::Rule(rid);
        }

        if let Some(tpl) = self.templates_by_name.get(&ident.name).cloned() {
            if args.len() != tpl.param_names.len() {
                self.diags.push(
                    Diagnostic::error(
                        "E2018",
                        format!(
                            "parameterized rule `{}` expects {} argument(s), found {}",
                            ident.name,
                            tpl.param_names.len(),
                            args.len()
                        ),
                    )
                    .with_label(call_span, "wrong number of arguments")
                    .with_secondary(tpl.decl.name.span, "defined here"),
                );
                return CanonExpr::Empty;
            }

            let canon_args: Vec<CanonExpr> = args
                .iter()
                .map(|arg| self.surface_to_canon(arg, env))
                .collect();

            if let Some(spec_id) =
                self.instantiate_template(&ident.name, &tpl, canon_args, call_span)
            {
                return CanonExpr::Rule(spec_id);
            }

            return CanonExpr::Empty;
        }

        self.emit_undefined_ident(ident);
        CanonExpr::Empty
    }

    fn surface_to_canon(
        &mut self,
        expr: &SurfaceExpr,
        env: &FxHashMap<String, CanonExpr>,
    ) -> CanonExpr {
        match expr {
            SurfaceExpr::Empty(_) => CanonExpr::Empty,
            SurfaceExpr::Literal {
                value,
                case_insensitive,
                span,
            } => CanonExpr::Term(self.promote_literal(value, *case_insensitive, *span)),
            SurfaceExpr::Regex {
                pattern,
                flags,
                span,
            } => CanonExpr::Term(self.promote_regex(pattern, flags, *span)),
            SurfaceExpr::Group { inner, .. } => self.surface_to_canon(inner, env),
            SurfaceExpr::Seq { items, .. } => {
                if items.is_empty() {
                    CanonExpr::Empty
                } else if items.len() == 1 {
                    self.surface_to_canon(&items[0], env)
                } else {
                    CanonExpr::Seq(
                        items
                            .iter()
                            .map(|i| self.surface_to_canon(i, env))
                            .collect(),
                    )
                }
            }
            SurfaceExpr::Alt { arms, .. } => {
                if arms.is_empty() {
                    CanonExpr::Empty
                } else if arms.len() == 1 {
                    self.surface_to_canon(&arms[0], env)
                } else {
                    CanonExpr::Alt(arms.iter().map(|a| self.surface_to_canon(a, env)).collect())
                }
            }
            SurfaceExpr::Repeat { inner, kind, .. } => {
                let body = Box::new(self.surface_to_canon(inner, env));
                let (min, max) = match kind {
                    RepeatKind::Optional => (0, Some(1)),
                    RepeatKind::ZeroOrMore => (0, None),
                    RepeatKind::OneOrMore => (1, None),
                };
                CanonExpr::Repeat { body, min, max }
            }
            SurfaceExpr::Label { name, expr, .. } => CanonExpr::Label {
                field: name.name.clone(),
                body: Box::new(self.surface_to_canon(expr, env)),
            },
            SurfaceExpr::And { inner, .. } => {
                CanonExpr::And(Box::new(self.surface_to_canon(inner, env)))
            }
            SurfaceExpr::Not { inner, .. } => {
                CanonExpr::Not(Box::new(self.surface_to_canon(inner, env)))
            }
            SurfaceExpr::Adjacent(_) => CanonExpr::Adjacent,
            SurfaceExpr::Ident { name, args, span } => {
                self.resolve_ident_to_canon(name, args, *span, env)
            }
        }
    }

    fn materialize_canon_expr(&mut self, canon: &CanonExpr, span: Span) -> ExprId {
        match canon {
            CanonExpr::Empty => self.hir.exprs.alloc(Expr {
                kind: ExprKind::Empty,
                span,
            }),
            CanonExpr::Term(tid) => self.hir.exprs.alloc(Expr {
                kind: ExprKind::Term(*tid),
                span,
            }),
            CanonExpr::Rule(rid) => self.hir.exprs.alloc(Expr {
                kind: ExprKind::Rule(*rid),
                span,
            }),
            CanonExpr::Seq(items) => {
                let ids: Vec<ExprId> = items
                    .iter()
                    .map(|it| self.materialize_canon_expr(it, span))
                    .collect();
                self.hir.exprs.alloc(Expr {
                    kind: ExprKind::Seq(ids),
                    span,
                })
            }
            CanonExpr::Alt(arms) => {
                let alt_arms: Vec<AltArm> = arms
                    .iter()
                    .map(|a| AltArm {
                        expr: self.materialize_canon_expr(a, span),
                        variant: None,
                        disambig: ArmDisambig::default(),
                        span,
                    })
                    .collect();
                self.hir.exprs.alloc(Expr {
                    kind: ExprKind::Alt(alt_arms),
                    span,
                })
            }
            CanonExpr::Repeat { body, min, max } => {
                let body_id = self.materialize_canon_expr(body, span);
                self.hir.exprs.alloc(Expr {
                    kind: ExprKind::Repeat {
                        body: body_id,
                        min: *min,
                        max: *max,
                    },
                    span,
                })
            }
            CanonExpr::Label { field, body } => {
                let body_id = self.materialize_canon_expr(body, span);
                let field_id = self.hir.intern_field(field);
                self.hir.exprs.alloc(Expr {
                    kind: ExprKind::Label {
                        field: field_id,
                        body: body_id,
                    },
                    span,
                })
            }
            CanonExpr::And(body) => {
                let body_id = self.materialize_canon_expr(body, span);
                self.hir.exprs.alloc(Expr {
                    kind: ExprKind::And(body_id),
                    span,
                })
            }
            CanonExpr::Not(body) => {
                let body_id = self.materialize_canon_expr(body, span);
                self.hir.exprs.alloc(Expr {
                    kind: ExprKind::Not(body_id),
                    span,
                })
            }
            CanonExpr::Adjacent => self.hir.exprs.alloc(Expr {
                kind: ExprKind::Adjacent,
                span,
            }),
        }
    }

    fn instantiate_template(
        &mut self,
        template_name: &str,
        tpl: &TemplateDef,
        canon_args: Vec<CanonExpr>,
        call_span: Span,
    ) -> Option<RuleId> {
        let memo_key = (template_name.to_string(), canon_args.clone());
        if let Some(&existing) = self.specialization_memo.get(&memo_key) {
            return Some(existing);
        }

        if let Some((_, first_span)) = self
            .active_specializations
            .iter()
            .find(|(n, _)| n == template_name)
        {
            self.diags.push(
                Diagnostic::error(
                    "E2019",
                    format!(
                        "specialization cycle detected while instantiating `{template_name}` with diverging arguments"
                    ),
                )
                .with_label(call_span, "recursive instantiation changes arguments")
                .with_secondary(*first_span, "outer instantiation started here"),
            );
            return None;
        }

        let arg_labels: Vec<String> = canon_args
            .iter()
            .map(|a| self.format_canon_expr(a))
            .collect();
        let base_spec_name = format!("{}<{}>", template_name, arg_labels.join(", "));
        let spec_name = self.alloc_unique_rule_name(&base_spec_name);

        let placeholder_expr = self.hir.exprs.alloc(Expr {
            kind: ExprKind::Empty,
            span: call_span,
        });
        let visibility = if tpl.decl.is_inline {
            RuleVisibility::Inline
        } else {
            RuleVisibility::Normal
        };
        let spec_id = self.hir.rules.alloc_with(|id| Rule {
            id,
            name: spec_name,
            visibility,
            body: RuleBody::Ebnf(placeholder_expr),
            single_arm_disambig: ArmDisambig::default(),
            span: tpl.decl.span,
        });

        self.specialization_memo.insert(memo_key, spec_id);
        self.active_specializations
            .push((template_name.to_string(), call_span));

        let mut next_env: FxHashMap<String, CanonExpr> = FxHashMap::default();
        for (param, arg) in tpl.param_names.iter().zip(canon_args) {
            next_env.insert(param.clone(), arg);
        }

        let lowered_body = self.lower_rule_body(spec_id, &tpl.decl.body, &next_env);
        self.hir.rules[spec_id].body = lowered_body;

        self.active_specializations.pop();
        Some(spec_id)
    }

    fn alloc_unique_rule_name(&mut self, base: &str) -> String {
        if self.used_rule_names.insert(base.to_string()) {
            return base.to_string();
        }
        let mut idx = 2u32;
        loop {
            let cand = format!("{base}#{idx}");
            if self.used_rule_names.insert(cand.clone()) {
                return cand;
            }
            idx += 1;
        }
    }

    fn format_canon_expr(&self, expr: &CanonExpr) -> String {
        match expr {
            CanonExpr::Empty => "ε".to_string(),
            CanonExpr::Term(tid) => {
                let t = &self.hir.terminals[*tid];
                if t.anonymous {
                    t.display.clone()
                } else {
                    t.name.clone()
                }
            }
            CanonExpr::Rule(rid) => self.hir.rules[*rid].name.clone(),
            CanonExpr::Seq(items) => {
                let parts: Vec<String> = items.iter().map(|i| self.format_canon_expr(i)).collect();
                format!("({})", parts.join(" "))
            }
            CanonExpr::Alt(arms) => {
                let parts: Vec<String> = arms.iter().map(|a| self.format_canon_expr(a)).collect();
                format!("({})", parts.join(" | "))
            }
            CanonExpr::Repeat { body, min, max } => {
                let inner = self.format_canon_expr(body);
                match (min, max) {
                    (0, Some(1)) => format!("{inner}?"),
                    (0, None) => format!("{inner}*"),
                    (1, None) => format!("{inner}+"),
                    _ => inner,
                }
            }
            CanonExpr::Label { field, body } => {
                format!("{field}:{}", self.format_canon_expr(body))
            }
            CanonExpr::And(body) => format!("&{}", self.format_canon_expr(body)),
            CanonExpr::Not(body) => format!("!{}", self.format_canon_expr(body)),
            CanonExpr::Adjacent => "~".to_string(),
        }
    }

    fn emit_undefined_ident(&mut self, ident: &Ident) {
        let mut diag = Diagnostic::error(
            "E2011",
            format!("undefined terminal or rule `{}`", ident.name),
        )
        .with_label(ident.span, "not declared in grammar");

        if self.fragments_raw.contains_key(&ident.name) {
            diag = diag.with_note(format!(
                "`{}` is a `fragment` and can only be referenced inside regex patterns as `{{{}}}`",
                ident.name, ident.name
            ));
        } else if let Some(sug) = stdlib::suggest_std_import(&ident.name) {
            diag = diag.with_note(format!("help: import it with `use {sug}`"));
        }
        self.diags.push(diag);
    }

    fn lower_arm_disambig(&mut self, ast: Option<&ArmDisambigAst>) -> ArmDisambig {
        let Some(ast) = ast else {
            return ArmDisambig::default();
        };
        let rank = ast.rank.map_or(0, |(r, _)| r);
        let extent = ast.extent.as_ref().map(|(dir, field_ident, _)| {
            let d = match dir {
                AstExtentDir::Longest => ExtentDir::Longest,
                AstExtentDir::Shortest => ExtentDir::Shortest,
            };
            let fid = self.hir.intern_field(&field_ident.name);
            (d, fid)
        });
        ArmDisambig {
            rank,
            extent,
            span: ast.span,
        }
    }

    fn lower_precedence_body(
        &mut self,
        self_rule: RuleId,
        atoms: &[Arm],
        tiers: &[PrecTier],
        env: &FxHashMap<String, CanonExpr>,
    ) -> OpRuleIdCompat {
        let rule_span = self.hir.rules[self_rule].span;
        if atoms.is_empty() {
            self.diags.push(
                Diagnostic::error(
                    "E2020",
                    format!(
                        "precedence rule `{}` must declare at least one atom",
                        self.hir.rules[self_rule].name
                    ),
                )
                .with_label(rule_span, "missing base atoms"),
            );
        }

        let mut lowered_atoms = Vec::with_capacity(atoms.len());
        for arm in atoms {
            let expr_id = self.lower_surface_expr(&arm.expr, env);
            let mut visiting = FxHashSet::default();
            if let Some(bad_span) =
                check_atom_unguarded(&self.hir, expr_id, self_rule, &mut visiting)
            {
                self.diags.push(
                    Diagnostic::error(
                        "E2021",
                        format!(
                            "atom in precedence rule `{}` contains unguarded self-recursion",
                            self.hir.rules[self_rule].name
                        ),
                    )
                    .with_label(bad_span, "unguarded self-reference must be wrapped in delimiters or moved to a precedence tier"),
                );
            }
            let disambig = self.lower_arm_disambig(arm.disambig.as_ref());
            lowered_atoms.push(AltArm {
                expr: expr_id,
                variant: arm.variant.as_ref().map(|v| v.name.clone()),
                disambig,
                span: arm.span,
            });
        }

        let mut lowered_tiers = Vec::with_capacity(tiers.len());
        for tier in tiers {
            let kind = match tier.fixity {
                TierFixity::Prefix => TierKind::Prefix,
                TierFixity::Postfix => TierKind::Postfix,
                TierFixity::Left => TierKind::Infix(Associativity::Left),
                TierFixity::Right => TierKind::Infix(Associativity::Right),
                TierFixity::Nonassoc => TierKind::Infix(Associativity::Nonassoc),
            };

            let mut op_arms = Vec::with_capacity(tier.arms.len());
            for arm in &tier.arms {
                let raw_expr = self.lower_surface_expr(&arm.expr, env);
                if let Some(form) = self.recognize_op_form(self_rule, tier, arm, raw_expr) {
                    let disambig = self.lower_arm_disambig(arm.disambig.as_ref());
                    op_arms.push(OpArm {
                        variant: arm.variant.as_ref().map(|v| v.name.clone()),
                        form,
                        raw_expr,
                        disambig,
                        span: arm.span,
                    });
                }
            }

            lowered_tiers.push(OpTier {
                kind,
                arms: op_arms,
                span: tier.span,
            });
        }

        self.hir.op_rules.alloc(OpRule {
            rule: self_rule,
            atoms: lowered_atoms,
            tiers: lowered_tiers,
        })
    }

    fn recognize_op_form(
        &mut self,
        self_rule: RuleId,
        tier: &PrecTier,
        arm: &Arm,
        raw_expr: ExprId,
    ) -> Option<OpForm> {
        let items = seq_items(&self.hir, raw_expr);
        match tier.fixity {
            TierFixity::Prefix => self.recognize_prefix_form(self_rule, tier, arm, &items),
            TierFixity::Postfix => self.recognize_postfix_form(self_rule, tier, arm, &items),
            TierFixity::Left | TierFixity::Right | TierFixity::Nonassoc => {
                self.recognize_infix_form(self_rule, tier, arm, &items)
            }
        }
    }

    fn recognize_prefix_form(
        &mut self,
        self_rule: RuleId,
        tier: &PrecTier,
        arm: &Arm,
        items: &[ExprId],
    ) -> Option<OpForm> {
        let rule_name = self.hir.rules[self_rule].name.clone();
        if items.len() < 2 {
            self.diags.push(
                Diagnostic::error(
                    "E2022",
                    format!(
                        "arm in `prefix` tier of `{rule_name}` must have the form `<head> <{rule_name}>`"
                    ),
                )
                .with_label(arm.span, "expected prefix operator followed by self-reference")
                .with_secondary(tier.fixity_span, "declared in `prefix` tier here"),
            );
            return None;
        }
        let Some(operand_opt) = match_self_ref(&self.hir, items[items.len() - 1], self_rule) else {
            self.diags.push(
                Diagnostic::error(
                    "E2022",
                    format!("arm in `prefix` tier of `{rule_name}` must end with `<{rule_name}>`"),
                )
                .with_label(arm.span, format!("expected trailing `{rule_name}` operand"))
                .with_secondary(tier.fixity_span, "declared in `prefix` tier here"),
            );
            return None;
        };
        let head = self.slice_to_expr(&items[..items.len() - 1]);
        let mut visiting = FxHashSet::default();
        if is_expr_empty(&self.hir, head)
            || starts_with_self_ref(&self.hir, head, self_rule, &mut visiting).is_some()
        {
            self.diags.push(
                Diagnostic::error(
                    "E2022",
                    format!(
                        "prefix operator head in `{rule_name}` must be nonempty and cannot start with `{rule_name}`"
                    ),
                )
                .with_label(arm.span, "invalid prefix operator shape")
                .with_secondary(tier.fixity_span, "declared in `prefix` tier here"),
            );
            return None;
        }
        let operand_field = operand_opt.unwrap_or_else(|| self.hir.intern_field("operand"));
        Some(OpForm::Prefix {
            head,
            operand_field,
        })
    }

    fn recognize_postfix_form(
        &mut self,
        self_rule: RuleId,
        tier: &PrecTier,
        arm: &Arm,
        items: &[ExprId],
    ) -> Option<OpForm> {
        let rule_name = self.hir.rules[self_rule].name.clone();
        if items.len() < 2 {
            self.diags.push(
                Diagnostic::error(
                    "E2023",
                    format!(
                        "arm in `postfix` tier of `{rule_name}` must have the form `<{rule_name}> <suffix>`"
                    ),
                )
                .with_label(arm.span, "expected self-reference followed by postfix suffix")
                .with_secondary(tier.fixity_span, "declared in `postfix` tier here"),
            );
            return None;
        }
        let Some(operand_opt) = match_self_ref(&self.hir, items[0], self_rule) else {
            self.diags.push(
                Diagnostic::error(
                    "E2023",
                    format!(
                        "arm in `postfix` tier of `{rule_name}` must start with `<{rule_name}>`"
                    ),
                )
                .with_label(arm.span, format!("expected leading `{rule_name}` operand"))
                .with_secondary(tier.fixity_span, "declared in `postfix` tier here"),
            );
            return None;
        };
        let suffix = self.slice_to_expr(&items[1..]);
        let mut visiting = FxHashSet::default();
        if is_expr_empty(&self.hir, suffix)
            || ends_with_self_ref(&self.hir, suffix, self_rule, &mut visiting).is_some()
        {
            self.diags.push(
                Diagnostic::error(
                    "E2023",
                    format!(
                        "postfix operator suffix in `{rule_name}` must be nonempty and cannot end with `{rule_name}`"
                    ),
                )
                .with_label(arm.span, "invalid postfix operator shape")
                .with_secondary(tier.fixity_span, "declared in `postfix` tier here"),
            );
            return None;
        }
        let operand_field = operand_opt.unwrap_or_else(|| self.hir.intern_field("operand"));
        Some(OpForm::Postfix {
            operand_field,
            suffix,
        })
    }

    fn recognize_infix_form(
        &mut self,
        self_rule: RuleId,
        tier: &PrecTier,
        arm: &Arm,
        items: &[ExprId],
    ) -> Option<OpForm> {
        let rule_name = self.hir.rules[self_rule].name.clone();
        let fixity_name = match tier.fixity {
            TierFixity::Left => "left",
            TierFixity::Right => "right",
            TierFixity::Nonassoc => "nonassoc",
            _ => unreachable!(),
        };

        if items.len() < 3 {
            self.diags.push(
                Diagnostic::error(
                    "E2024",
                    format!(
                        "arm in `{fixity_name}` tier of `{rule_name}` must be binary (`<{rule_name}> <op> <{rule_name}>`) or ternary (`<{rule_name}> <first> <{rule_name}> <second> <{rule_name}>`)"
                    ),
                )
                .with_label(arm.span, "does not match infix tier fixity")
                .with_secondary(tier.fixity_span, format!("declared in `{fixity_name}` tier here")),
            );
            return None;
        }

        let (Some(lhs_opt), Some(rhs_opt)) = (
            match_self_ref(&self.hir, items[0], self_rule),
            match_self_ref(&self.hir, items[items.len() - 1], self_rule),
        ) else {
            self.diags.push(
                Diagnostic::error(
                    "E2024",
                    format!(
                        "arm in `{fixity_name}` tier of `{rule_name}` must start and end with `<{rule_name}>`"
                    ),
                )
                .with_label(arm.span, "does not match infix tier fixity")
                .with_secondary(tier.fixity_span, format!("declared in `{fixity_name}` tier here")),
            );
            return None;
        };

        let mut mid_indices = Vec::new();
        for (idx, &item) in items.iter().enumerate().take(items.len() - 1).skip(1) {
            if match_self_ref(&self.hir, item, self_rule).is_some() {
                mid_indices.push(idx);
            }
        }

        match mid_indices.as_slice() {
            [] => {
                let op = self.slice_to_expr(&items[1..items.len() - 1]);
                let mut visiting = FxHashSet::default();
                if is_expr_empty(&self.hir, op)
                    || starts_with_self_ref(&self.hir, op, self_rule, &mut visiting).is_some()
                    || ends_with_self_ref(&self.hir, op, self_rule, &mut visiting).is_some()
                {
                    self.diags.push(
                        Diagnostic::error(
                            "E2024",
                            format!(
                                "binary operator in `{fixity_name}` tier of `{rule_name}` has invalid separator"
                            ),
                        )
                        .with_label(arm.span, "invalid binary operator")
                        .with_secondary(
                            tier.fixity_span,
                            format!("declared in `{fixity_name}` tier here"),
                        ),
                    );
                    return None;
                }
                let lhs_field = lhs_opt.unwrap_or_else(|| self.hir.intern_field("lhs"));
                let rhs_field = rhs_opt.unwrap_or_else(|| self.hir.intern_field("rhs"));
                Some(OpForm::Binary {
                    lhs_field,
                    op,
                    rhs_field,
                })
            }
            &[mid_idx] => {
                let first_items = &items[1..mid_idx];
                let second_items = &items[mid_idx + 1..items.len() - 1];
                if first_items.is_empty() || second_items.is_empty() {
                    self.diags.push(
                        Diagnostic::error(
                            "E2024",
                            format!(
                                "ternary arm in `{fixity_name}` tier of `{rule_name}` must have nonempty operator tokens between operands"
                            ),
                        )
                        .with_label(arm.span, "missing operator between operands")
                        .with_secondary(
                            tier.fixity_span,
                            format!("declared in `{fixity_name}` tier here"),
                        ),
                    );
                    return None;
                }
                let first = self.slice_to_expr(first_items);
                let second = self.slice_to_expr(second_items);
                let mut v1 = FxHashSet::default();
                let mut v2 = FxHashSet::default();
                if is_expr_empty(&self.hir, first)
                    || is_expr_empty(&self.hir, second)
                    || starts_with_self_ref(&self.hir, first, self_rule, &mut v1).is_some()
                    || ends_with_self_ref(&self.hir, first, self_rule, &mut v1).is_some()
                    || starts_with_self_ref(&self.hir, second, self_rule, &mut v2).is_some()
                    || ends_with_self_ref(&self.hir, second, self_rule, &mut v2).is_some()
                {
                    self.diags.push(
                        Diagnostic::error(
                            "E2024",
                            format!(
                                "ternary operator in `{fixity_name}` tier of `{rule_name}` has invalid separator"
                            ),
                        )
                        .with_label(arm.span, "invalid ternary operator")
                        .with_secondary(
                            tier.fixity_span,
                            format!("declared in `{fixity_name}` tier here"),
                        ),
                    );
                    return None;
                }
                let mid_opt = match_self_ref(&self.hir, items[mid_idx], self_rule).flatten();
                let test_field = lhs_opt.unwrap_or_else(|| self.hir.intern_field("test"));
                let mid_field = mid_opt.unwrap_or_else(|| self.hir.intern_field("mid"));
                let rhs_field = rhs_opt.unwrap_or_else(|| self.hir.intern_field("rhs"));
                Some(OpForm::Ternary {
                    test_field,
                    first,
                    mid_field,
                    second,
                    rhs_field,
                })
            }
            _ => {
                self.diags.push(
                    Diagnostic::error(
                        "E2024",
                        format!(
                            "arm in `{fixity_name}` tier of `{rule_name}` has too many operands (expected binary or ternary)"
                        ),
                    )
                    .with_label(arm.span, "too many self-references in infix arm")
                    .with_secondary(
                        tier.fixity_span,
                        format!("declared in `{fixity_name}` tier here"),
                    ),
                );
                None
            }
        }
    }

    fn slice_to_expr(&mut self, items: &[ExprId]) -> ExprId {
        if items.len() == 1 {
            return items[0];
        }
        let merged = items
            .iter()
            .fold(Span::dummy(), |acc, &id| acc.merge(self.hir.exprs[id].span));
        self.hir.exprs.alloc(Expr {
            kind: ExprKind::Seq(items.to_vec()),
            span: merged,
        })
    }

    fn resolve_start_rule(&mut self, root_file_id: FileId) {
        if self.start_candidates.len() > 1 {
            let (first_id, first_span) = self.start_candidates[0];
            for &(dup_id, dup_span) in &self.start_candidates[1..] {
                self.diags.push(
                    Diagnostic::error(
                        "E2025",
                        format!(
                            "multiple `start` rules declared (`{}` and `{}`)",
                            self.hir.rules[first_id].name, self.hir.rules[dup_id].name
                        ),
                    )
                    .with_label(dup_span, "duplicate `start` rule")
                    .with_secondary(first_span, "first `start` rule declared here"),
                );
            }
            self.hir.start_rule = first_id;
            return;
        }

        if let Some(&(id, _)) = self.start_candidates.first() {
            self.hir.start_rule = id;
            return;
        }

        if let Some(id) = self.first_root_non_inline.or(self.first_any_non_inline) {
            self.hir.start_rule = id;
            return;
        }

        let fallback_span = Span::new(root_file_id, 0, 0);
        self.diags.push(
            Diagnostic::error(
                "E2026",
                "grammar must declare a `start` rule or at least one non-inline rule",
            )
            .with_label(fallback_span, "no entry rule found"),
        );
    }

    fn lower_lexer_modes(&mut self) {
        // 1. Build DEFAULT mode (ModeId(0)) rules from non-mode-only terminals + extra default rules.
        let mut default_rules: Vec<LexRule> = Vec::new();
        let term_ids: Vec<TermId> = self.hir.terminals.iter().map(|(id, _)| id).collect();
        for tid in term_ids {
            if self.mode_only_terms.contains(&tid) {
                continue;
            }
            let term = self.hir.terminals[tid].clone();
            let act_ast = self.default_term_actions.get(&tid).cloned();
            let (action, alias_term) = match act_ast {
                Some(ref a) => self.lower_lex_action(a),
                None => (LexAction::default(), None),
            };
            let emit_term = Some(alias_term.unwrap_or(tid));
            default_rules.push(LexRule {
                name: if term.anonymous {
                    None
                } else {
                    Some(term.name.clone())
                },
                display: term.display.clone(),
                kind: term.kind.clone(),
                priority: term.priority,
                channel: term.channel,
                emit_term,
                action,
                span: term.span,
            });
        }

        let extra_terms = std::mem::take(&mut self.default_extra_terminals);
        for decl in extra_terms {
            if let Some(rule) = self.lower_mode_terminal_rule(&decl) {
                default_rules.push(rule);
            }
        }

        let extra_channels = std::mem::take(&mut self.default_extra_channels);
        for decl in extra_channels {
            self.apply_mode_channel_decl(&decl, &mut default_rules);
        }

        // 2. Resolve declared modes in order, handling `: PARENT` inheritance with cycle detection.
        let mode_decls = std::mem::take(&mut self.mode_decls);
        let default_eof_ast = std::mem::take(&mut self.default_eof_action);
        let default_eof = self.lower_eof_action(&default_eof_ast);
        let mut decl_by_id: FxHashMap<ModeId, ModeDecl> = FxHashMap::default();
        let mut ordered_ids: Vec<(ModeId, String, ModeEofAction, Span)> = Vec::new();
        ordered_ids.push((
            ModeId::from_index(0),
            "DEFAULT".to_string(),
            default_eof,
            Span::dummy(),
        ));

        for m in mode_decls {
            if let Some(&mid) = self.modes_by_name.get(&m.name.name)
                && mid.index() != 0
                && !decl_by_id.contains_key(&mid)
            {
                let eof_act = self.lower_eof_action(&m.eof_action);
                ordered_ids.push((mid, m.name.name.clone(), eof_act, m.span));
                decl_by_id.insert(mid, m);
            }
        }

        let mut resolved_rules: FxHashMap<ModeId, Vec<LexRule>> = FxHashMap::default();
        resolved_rules.insert(ModeId::from_index(0), default_rules);

        let mut visiting: Vec<(ModeId, Span)> = Vec::new();
        for &(mid, _, _, _) in ordered_ids.iter().skip(1) {
            self.resolve_mode_rules(mid, &decl_by_id, &mut resolved_rules, &mut visiting);
        }

        for (mid, name, eof_action, span) in ordered_ids {
            let rules = resolved_rules.remove(&mid).unwrap_or_default();
            // Ensure `hir.trivia_terms` knows about any trivia terminals emitted in any mode.
            for r in &rules {
                if r.channel == TokenChannel::Trivia
                    && let Some(tid) = r.emit_term
                    && !self.hir.trivia_terms.contains(&tid)
                {
                    self.hir.trivia_terms.push(tid);
                }
            }
            let alloc_id = self.hir.modes.alloc_with(|id| LexMode {
                id,
                name,
                eof_action,
                rules,
                span,
            });
            debug_assert_eq!(alloc_id, mid);
        }
    }

    fn lower_eof_action(&mut self, ast: &EofActionAst) -> ModeEofAction {
        match ast {
            EofActionAst::None => ModeEofAction::None,
            EofActionAst::Error(_) => ModeEofAction::Error,
            EofActionAst::Dedent { term, .. } => {
                if let Some(&tid) = self.terminals_by_name.get(&term.name) {
                    ModeEofAction::Dedent(tid)
                } else {
                    self.diags.push(
                        Diagnostic::error(
                            "E2014",
                            format!("undefined terminal `{}` in `eof dedent(...)`", term.name),
                        )
                        .with_label(term.span, "undefined terminal"),
                    );
                    ModeEofAction::None
                }
            }
        }
    }

    fn resolve_mode_rules(
        &mut self,
        mid: ModeId,
        decl_by_id: &FxHashMap<ModeId, ModeDecl>,
        resolved: &mut FxHashMap<ModeId, Vec<LexRule>>,
        visiting: &mut Vec<(ModeId, Span)>,
    ) -> Vec<LexRule> {
        if let Some(existing) = resolved.get(&mid) {
            return existing.clone();
        }
        let Some(decl) = decl_by_id.get(&mid) else {
            return Vec::new();
        };

        if let Some(&(_, first_span)) = visiting.iter().find(|&&(id, _)| id == mid) {
            let mut diag = Diagnostic::error(
                "E2027",
                format!(
                    "cyclic lexer mode inheritance involving `{}`",
                    decl.name.name
                ),
            )
            .with_label(decl.name.span, "cycle detected here");
            if !first_span.is_dummy() && first_span != decl.name.span {
                diag = diag.with_secondary(first_span, "inheritance cycle starts here");
            }
            self.diags.push(diag);
            return Vec::new();
        }

        visiting.push((mid, decl.name.span));
        let mut rules = if let Some(ref parent) = decl.parent {
            if let Some(&pid) = self.modes_by_name.get(&parent.name) {
                self.resolve_mode_rules(pid, decl_by_id, resolved, visiting)
            } else {
                self.diags.push(
                    Diagnostic::error(
                        "E2028",
                        format!("undefined parent lexer mode `{}`", parent.name),
                    )
                    .with_label(parent.span, "undefined lexer mode"),
                );
                Vec::new()
            }
        } else {
            Vec::new()
        };
        visiting.pop();

        for item in &decl.items {
            match item {
                ModeItem::Channel(ch) => {
                    self.apply_mode_channel_decl(ch, &mut rules);
                }
                ModeItem::Terminal(t) => {
                    if let Some(new_rule) = self.lower_mode_terminal_rule(t) {
                        upsert_mode_rule(&mut rules, new_rule);
                    }
                }
            }
        }

        resolved.insert(mid, rules.clone());
        rules
    }

    fn lower_mode_terminal_rule(&mut self, decl: &TerminalDecl) -> Option<LexRule> {
        let (kind, display, priority) = match &decl.value {
            TerminalValue::Literal {
                value,
                case_insensitive,
                ..
            } => (
                if *case_insensitive {
                    TerminalKind::CiLiteral(value.clone())
                } else {
                    TerminalKind::Literal(value.clone())
                },
                format!("{value:?}"),
                200,
            ),
            TerminalValue::Regex {
                pattern,
                flags,
                span,
            } => {
                let parsed_flags = parse_regex_flags(flags, *span, &mut self.diags);
                let expanded = self.expand_pattern_fragments(pattern, parsed_flags, *span);
                (
                    TerminalKind::Regex {
                        pattern: expanded,
                        flags: parsed_flags,
                    },
                    decl.name.name.clone(),
                    100,
                )
            }
        };
        let (action, alias_term) = match &decl.action {
            Some(a) => self.lower_lex_action(a),
            None => (LexAction::default(), None),
        };
        let emit_term = if let Some(at) = alias_term {
            Some(at)
        } else {
            self.terminals_by_name.get(&decl.name.name).copied()
        };
        let channel = emit_term
            .map(|tid| self.hir.terminals[tid].channel)
            .unwrap_or(TokenChannel::Normal);
        Some(LexRule {
            name: Some(decl.name.name.clone()),
            display,
            kind,
            priority,
            channel,
            emit_term,
            action,
            span: decl.span,
        })
    }

    fn apply_mode_channel_decl(&mut self, decl: &ChannelDecl, rules: &mut Vec<LexRule>) {
        let target_channel = match decl.kind {
            ChannelKind::Skip => TokenChannel::Skip,
            ChannelKind::Trivia => TokenChannel::Trivia,
        };
        let (action, alias_term) = match &decl.action {
            Some(a) => self.lower_lex_action(a),
            None => (LexAction::default(), None),
        };

        for target in &decl.targets {
            match target {
                ChannelTarget::Ident(ident) => {
                    let Some(&tid) = self.terminals_by_name.get(&ident.name) else {
                        self.emit_undefined_channel_terminal(ident, target_channel);
                        continue;
                    };
                    let mut matched = false;
                    for r in rules.iter_mut() {
                        if r.emit_term == Some(tid)
                            || r.name.as_deref() == Some(ident.name.as_str())
                        {
                            r.channel = target_channel;
                            if decl.action.is_some() {
                                r.action = action;
                                if let Some(at) = alias_term {
                                    r.emit_term = Some(at);
                                }
                            }
                            matched = true;
                        }
                    }
                    if !matched {
                        let term = self.hir.terminals[tid].clone();
                        rules.push(LexRule {
                            name: Some(term.name),
                            display: term.display,
                            kind: term.kind,
                            priority: term.priority,
                            channel: target_channel,
                            emit_term: Some(alias_term.unwrap_or(tid)),
                            action,
                            span: ident.span,
                        });
                    }
                }
                ChannelTarget::Literal {
                    value,
                    case_insensitive,
                    span,
                } => {
                    let emit_term = if target_channel == TokenChannel::Skip && alias_term.is_none()
                    {
                        None
                    } else if let Some(at) = alias_term {
                        Some(at)
                    } else {
                        let tid = self.promote_literal(value, *case_insensitive, *span);
                        Some(tid)
                    };
                    let kind = if *case_insensitive {
                        TerminalKind::CiLiteral(value.clone())
                    } else {
                        TerminalKind::Literal(value.clone())
                    };
                    let new_rule = LexRule {
                        name: None,
                        display: format!("{value:?}"),
                        kind,
                        priority: 200,
                        channel: target_channel,
                        emit_term,
                        action,
                        span: *span,
                    };
                    upsert_mode_rule(rules, new_rule);
                }
                ChannelTarget::Regex {
                    pattern,
                    flags,
                    span,
                } => {
                    let parsed_flags = parse_regex_flags(flags, *span, &mut self.diags);
                    let expanded = self.expand_pattern_fragments(pattern, parsed_flags, *span);
                    let display = if flags.is_empty() {
                        format!("/{pattern}/")
                    } else {
                        format!("/{pattern}/{flags}")
                    };
                    let emit_term = if target_channel == TokenChannel::Skip && alias_term.is_none()
                    {
                        None
                    } else if let Some(at) = alias_term {
                        Some(at)
                    } else {
                        let tid = self.promote_regex(pattern, flags, *span);
                        Some(tid)
                    };
                    let new_rule = LexRule {
                        name: None,
                        display,
                        kind: TerminalKind::Regex {
                            pattern: expanded,
                            flags: parsed_flags,
                        },
                        priority: 100,
                        channel: target_channel,
                        emit_term,
                        action,
                        span: *span,
                    };
                    upsert_mode_rule(rules, new_rule);
                }
            }
        }
    }

    fn lower_lex_action(&mut self, ast: &LexActionAst) -> (LexAction, Option<TermId>) {
        let mut out = LexAction {
            bof_only: ast.bof_only,
            ..LexAction::default()
        };
        let alias_term = ast.alias.as_ref().and_then(|id| {
            if let Some(&tid) = self.terminals_by_name.get(&id.name) {
                Some(tid)
            } else {
                self.diags.push(
                    Diagnostic::error(
                        "E2014",
                        format!("undefined terminal `{}` in `as` lexer action", id.name),
                    )
                    .with_label(id.span, "undefined terminal"),
                );
                None
            }
        });

        if let Some(ref tr) = ast.transition {
            out.transition = match tr {
                ModeTransitionAst::Push {
                    mode,
                    count,
                    save_tag,
                    ..
                } => {
                    if let Some(&mid) = self.modes_by_name.get(&mode.name) {
                        ModeTransition::Push {
                            mode: mid,
                            count: lower_count_expr(count.as_ref()),
                            save_tag: *save_tag,
                        }
                    } else {
                        self.diags.push(
                            Diagnostic::error(
                                "E2028",
                                format!("undefined lexer mode `{}` in `push(...)`", mode.name),
                            )
                            .with_label(mode.span, "undefined lexer mode"),
                        );
                        ModeTransition::None
                    }
                }
                ModeTransitionAst::Goto {
                    mode,
                    count,
                    save_tag,
                    ..
                } => {
                    if let Some(&mid) = self.modes_by_name.get(&mode.name) {
                        ModeTransition::Goto {
                            mode: mid,
                            count: count.as_ref().map(|c| lower_count_expr(Some(c))),
                            save_tag: *save_tag,
                        }
                    } else {
                        self.diags.push(
                            Diagnostic::error(
                                "E2028",
                                format!("undefined lexer mode `{}` in `goto(...)`", mode.name),
                            )
                            .with_label(mode.span, "undefined lexer mode"),
                        );
                        ModeTransition::None
                    }
                }
                ModeTransitionAst::Pop(_) => ModeTransition::Pop,
            };
        }

        if let Some(ref trim) = ast.trim {
            out.trim = match trim {
                MatchTrimAst::Keep(n, _) => MatchTrim::Keep(*n),
                MatchTrimAst::KeepCount(_) => MatchTrim::KeepCount,
                MatchTrimAst::Drop(n, _) => MatchTrim::Drop(*n),
            };
        }

        if let Some(ref g) = ast.count_guard {
            let (fallback_term, fallback_channel) = match &g.fallback {
                FallbackTargetAst::Skip(_) => (None, TokenChannel::Skip),
                FallbackTargetAst::Term(id) => {
                    if let Some(&tid) = self.terminals_by_name.get(&id.name) {
                        (Some(tid), self.hir.terminals[tid].channel)
                    } else {
                        self.diags.push(
                            Diagnostic::error(
                                "E2014",
                                format!("undefined fallback terminal `{}` in count guard", id.name),
                            )
                            .with_label(id.span, "undefined terminal"),
                        );
                        (None, TokenChannel::Skip)
                    }
                }
            };
            out.count_guard = Some(CountGuard {
                byte: g.byte,
                split_excess: g.split_excess,
                fallback_term,
                fallback_channel,
            });
        }

        if let Some(ref tg) = ast.tag_guard {
            let (fallback_term, fallback_channel) = match &tg.fallback {
                FallbackTargetAst::Skip(_) => (None, TokenChannel::Skip),
                FallbackTargetAst::Term(id) => {
                    if let Some(&tid) = self.terminals_by_name.get(&id.name) {
                        (Some(tid), self.hir.terminals[tid].channel)
                    } else {
                        self.diags.push(
                            Diagnostic::error(
                                "E2014",
                                format!("undefined fallback terminal `{}` in `match_tag`", id.name),
                            )
                            .with_label(id.span, "undefined terminal"),
                        );
                        (None, TokenChannel::Skip)
                    }
                }
            };
            out.tag_guard = Some(crate::hir::TagGuard {
                fallback_term,
                fallback_channel,
            });
        }

        if let Some(ref ind) = ast.indent {
            let ind_tid = self.terminals_by_name.get(&ind.indent_term.name).copied();
            let ded_tid = self.terminals_by_name.get(&ind.dedent_term.name).copied();
            if let (Some(indent_term), Some(dedent_term)) = (ind_tid, ded_tid) {
                out.indent = Some(IndentAction {
                    indent_term,
                    dedent_term,
                    tab_width: ind.tab_width,
                });
            }
        }

        (out, alias_term)
    }
}

fn lower_count_expr(c: Option<&CountExprAst>) -> CountExpr {
    match c {
        None => CountExpr::Zero,
        Some(CountExprAst::Const(n)) => CountExpr::Const(*n),
        Some(CountExprAst::LeadingByte { byte, .. }) => CountExpr::LeadingByte {
            byte: *byte,
            min: 1,
        },
        Some(CountExprAst::LenSub { sub, .. }) => CountExpr::LenSub(*sub),
    }
}

fn upsert_mode_rule(rules: &mut Vec<LexRule>, new_rule: LexRule) {
    if let Some(pos) = rules.iter().position(|existing| {
        (new_rule.name.is_some() && existing.name == new_rule.name)
            || matches!(
                (&existing.kind, &new_rule.kind),
                (TerminalKind::Literal(a), TerminalKind::Literal(b)) if a == b
            )
            || matches!(
                (&existing.kind, &new_rule.kind),
                (TerminalKind::CiLiteral(a), TerminalKind::CiLiteral(b)) if a.eq_ignore_ascii_case(b)
            )
    }) {
        rules[pos] = new_rule;
    } else {
        rules.push(new_rule);
    }
}

type OpRuleIdCompat = crate::arena::OpRuleId;

fn parse_regex_flags(flags: &str, span: Span, diags: &mut Diagnostics) -> RegexFlags {
    let mut out = RegexFlags::default();
    let mut bad = BTreeSet::new();
    for ch in flags.chars() {
        match ch {
            'i' => out.case_insensitive = true,
            's' => out.dot_all = true,
            'm' => out.multi_line = true,
            'x' => out.ignore_whitespace = true,
            'u' => out.unicode = true,
            other => {
                bad.insert(other);
            }
        }
    }
    for ch in bad {
        diags.push(
            Diagnostic::error("E2010", format!("unsupported regex flag `{ch}`"))
                .with_label(span, "invalid regex flag"),
        );
    }
    out
}

fn is_fragment_ident(s: &str) -> bool {
    let mut chars = s.chars();
    let Some(first) = chars.next() else {
        return false;
    };
    if !(first.is_alphabetic() || first == '_') {
        return false;
    }
    chars.all(|c| c.is_alphanumeric() || c == '_')
}

fn push_grouped_fragment(
    out: &mut String,
    frag_pat: &str,
    frag_flags: RegexFlags,
    outer_flags: RegexFlags,
) {
    if frag_flags == outer_flags {
        out.push_str("(?:");
        out.push_str(frag_pat);
        out.push(')');
        return;
    }

    let mut enable = String::new();
    let mut disable = String::new();
    let pairs = [
        (
            'i',
            frag_flags.case_insensitive,
            outer_flags.case_insensitive,
        ),
        ('s', frag_flags.dot_all, outer_flags.dot_all),
        ('m', frag_flags.multi_line, outer_flags.multi_line),
        (
            'x',
            frag_flags.ignore_whitespace,
            outer_flags.ignore_whitespace,
        ),
        ('u', frag_flags.unicode, outer_flags.unicode),
    ];
    for (ch, f, o) in pairs {
        if f && !o {
            enable.push(ch);
        } else if !f && o {
            disable.push(ch);
        }
    }

    out.push_str("(?");
    out.push_str(&enable);
    if !disable.is_empty() {
        out.push('-');
        out.push_str(&disable);
    }
    out.push(':');
    out.push_str(frag_pat);
    if frag_flags.ignore_whitespace && !frag_pat.ends_with('\n') {
        out.push('\n');
    }
    out.push(')');
}

fn channel_name(channel: TokenChannel) -> &'static str {
    match channel {
        TokenChannel::Normal => "normal",
        TokenChannel::Skip => "skip",
        TokenChannel::Trivia => "trivia",
    }
}

fn seq_items(hir: &Hir, expr_id: ExprId) -> Vec<ExprId> {
    match &hir.exprs[expr_id].kind {
        ExprKind::Seq(items) => items.clone(),
        _ => vec![expr_id],
    }
}

fn match_self_ref(hir: &Hir, expr_id: ExprId, self_rule: RuleId) -> Option<Option<FieldId>> {
    match &hir.exprs[expr_id].kind {
        ExprKind::Rule(r) if *r == self_rule => Some(None),
        ExprKind::Label { field, body } => match &hir.exprs[*body].kind {
            ExprKind::Rule(r) if *r == self_rule => Some(Some(*field)),
            _ => None,
        },
        _ => None,
    }
}

fn is_expr_empty(hir: &Hir, expr_id: ExprId) -> bool {
    match &hir.exprs[expr_id].kind {
        ExprKind::Empty => true,
        ExprKind::Seq(items) => items.iter().all(|&it| is_expr_empty(hir, it)),
        ExprKind::Label { body, .. } => is_expr_empty(hir, *body),
        _ => false,
    }
}

fn is_nullable(hir: &Hir, expr_id: ExprId, visiting: &mut FxHashSet<RuleId>) -> bool {
    match &hir.exprs[expr_id].kind {
        ExprKind::Empty | ExprKind::And(_) | ExprKind::Not(_) | ExprKind::Adjacent => true,
        ExprKind::Term(_) => false,
        ExprKind::Rule(r) => {
            let rule = &hir.rules[*r];
            if rule.visibility != RuleVisibility::Inline || !visiting.insert(*r) {
                return false;
            }
            let nullable = match rule.body {
                RuleBody::Ebnf(body) => is_nullable(hir, body, visiting),
                RuleBody::Operators(_) => false,
            };
            visiting.remove(r);
            nullable
        }
        ExprKind::Label { body, .. } => is_nullable(hir, *body, visiting),
        ExprKind::Repeat { min, body, .. } => *min == 0 || is_nullable(hir, *body, visiting),
        ExprKind::Seq(items) => items.iter().all(|&it| is_nullable(hir, it, visiting)),
        ExprKind::Alt(arms) => arms.iter().any(|arm| is_nullable(hir, arm.expr, visiting)),
    }
}

fn starts_with_self_ref(
    hir: &Hir,
    expr_id: ExprId,
    self_rule: RuleId,
    visiting: &mut FxHashSet<RuleId>,
) -> Option<Span> {
    edge_self_ref(hir, expr_id, self_rule, false, visiting)
}

fn ends_with_self_ref(
    hir: &Hir,
    expr_id: ExprId,
    self_rule: RuleId,
    visiting: &mut FxHashSet<RuleId>,
) -> Option<Span> {
    edge_self_ref(hir, expr_id, self_rule, true, visiting)
}

fn edge_self_ref(
    hir: &Hir,
    expr_id: ExprId,
    self_rule: RuleId,
    from_end: bool,
    visiting: &mut FxHashSet<RuleId>,
) -> Option<Span> {
    let expr = &hir.exprs[expr_id];
    match &expr.kind {
        ExprKind::Empty | ExprKind::Term(_) | ExprKind::Adjacent => None,
        ExprKind::And(body) | ExprKind::Not(body) => {
            if from_end {
                None
            } else {
                edge_self_ref(hir, *body, self_rule, false, visiting)
            }
        }
        ExprKind::Rule(r) if *r == self_rule => Some(expr.span),
        ExprKind::Rule(r) => {
            let rule = &hir.rules[*r];
            if rule.visibility != RuleVisibility::Inline || !visiting.insert(*r) {
                return None;
            }
            let found = match rule.body {
                RuleBody::Ebnf(body) => edge_self_ref(hir, body, self_rule, from_end, visiting),
                RuleBody::Operators(_) => None,
            };
            visiting.remove(r);
            found
        }
        ExprKind::Label { body, .. } | ExprKind::Repeat { body, .. } => {
            edge_self_ref(hir, *body, self_rule, from_end, visiting)
        }
        ExprKind::Alt(arms) => arms
            .iter()
            .find_map(|arm| edge_self_ref(hir, arm.expr, self_rule, from_end, visiting)),
        ExprKind::Seq(items) => {
            let iter: Box<dyn Iterator<Item = &ExprId>> = if from_end {
                Box::new(items.iter().rev())
            } else {
                Box::new(items.iter())
            };
            for &it in iter {
                if let Some(sp) = edge_self_ref(hir, it, self_rule, from_end, visiting) {
                    return Some(sp);
                }
                if !is_nullable(hir, it, visiting) {
                    break;
                }
            }
            None
        }
    }
}

fn check_atom_unguarded(
    hir: &Hir,
    expr_id: ExprId,
    self_rule: RuleId,
    visiting: &mut FxHashSet<RuleId>,
) -> Option<Span> {
    starts_with_self_ref(hir, expr_id, self_rule, visiting)
        .or_else(|| ends_with_self_ref(hir, expr_id, self_rule, visiting))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::span::MemorySourceProvider;

    fn id(file: FileId, name: &str, start: u32) -> Ident {
        Ident {
            name: name.to_string(),
            span: Span::new(file, start, start + name.len() as u32),
        }
    }

    fn sp(file: FileId, start: u32, end: u32) -> Span {
        Span::new(file, start, end)
    }

    fn lit(file: FileId, s: &str, start: u32) -> SurfaceExpr {
        SurfaceExpr::Literal {
            value: s.to_string(),
            case_insensitive: false,
            span: sp(file, start, start + s.len() as u32 + 2),
        }
    }

    fn re(file: FileId, pat: &str, flags: &str, start: u32) -> SurfaceExpr {
        SurfaceExpr::Regex {
            pattern: pat.to_string(),
            flags: flags.to_string(),
            span: sp(file, start, start + pat.len() as u32 + 2),
        }
    }

    fn ident_expr(file: FileId, name: &str, start: u32) -> SurfaceExpr {
        SurfaceExpr::Ident {
            name: id(file, name, start),
            args: Vec::new(),
            span: sp(file, start, start + name.len() as u32),
        }
    }

    fn call_expr(file: FileId, name: &str, args: Vec<SurfaceExpr>, start: u32) -> SurfaceExpr {
        SurfaceExpr::Ident {
            name: id(file, name, start),
            args,
            span: sp(file, start, start + 10),
        }
    }

    fn seq(file: FileId, items: Vec<SurfaceExpr>, start: u32) -> SurfaceExpr {
        SurfaceExpr::Seq {
            items,
            span: sp(file, start, start + 10),
        }
    }

    fn lbl(file: FileId, name: &str, expr: SurfaceExpr, start: u32) -> SurfaceExpr {
        SurfaceExpr::Label {
            name: id(file, name, start),
            expr: Box::new(expr),
            span: sp(file, start, start + 10),
        }
    }

    fn use_mod(file: FileId, prefix: &[&str], names: &[&str], start: u32) -> Item {
        Item::Use(UseDecl {
            target: UseTarget::Module {
                prefix: prefix.iter().map(|p| id(file, p, start)).collect(),
                names: names.iter().map(|n| id(file, n, start)).collect(),
            },
            span: sp(file, start, start + 20),
        })
    }

    fn use_file(file: FileId, path: &str, start: u32) -> Item {
        Item::Use(UseDecl {
            target: UseTarget::File {
                path: path.to_string(),
                path_span: sp(file, start, start + path.len() as u32),
            },
            span: sp(file, start, start + path.len() as u32 + 6),
        })
    }

    #[test]
    fn lowers_std_imports_inline_dedup_channels_and_arms_unwrapping() {
        let mut files = SourceMap::new();
        let f0 = files.add_file("main.ehwaz", "// sample");
        let gf = GrammarFile {
            file: f0,
            comments: Vec::new(),
            items: vec![
                use_mod(f0, &["std", "ascii"], &["IDENT"], 0),
                use_mod(f0, &["std", "num"], &["UINT"], 20),
                use_mod(f0, &["std", "ws"], &["WHITESPACE"], 40),
                use_mod(f0, &["std", "comment"], &["C_BLOCK"], 60),
                Item::Channel(ChannelDecl {
                    kind: ChannelKind::Skip,
                    targets: vec![
                        ChannelTarget::Ident(id(f0, "WHITESPACE", 80)),
                        ChannelTarget::Regex {
                            pattern: r"#[^\r\n]*".to_string(),
                            flags: String::new(),
                            span: sp(f0, 95, 106),
                        },
                    ],
                    action: None,
                    span: sp(f0, 75, 106),
                }),
                Item::Channel(ChannelDecl {
                    kind: ChannelKind::Trivia,
                    targets: vec![ChannelTarget::Ident(id(f0, "C_BLOCK", 110))],
                    action: None,
                    span: sp(f0, 108, 120),
                }),
                // Struct-shaped rule: 1 unlabeled arm with Seq -> unwrapped to Seq directly
                Item::Rule(RuleDecl {
                    is_start: true,
                    is_inline: false,
                    name: id(f0, "assign", 130),
                    params: Vec::new(),
                    body: AstRuleBody::Arms(vec![Arm {
                        expr: seq(
                            f0,
                            vec![
                                lbl(f0, "target", ident_expr(f0, "IDENT", 140), 138),
                                lit(f0, "=", 146),
                                lbl(f0, "val", ident_expr(f0, "value", 150), 148),
                                lit(f0, "=", 156), // repeated literal should deduplicate
                                re(f0, "[a-z]+", "i", 160),
                                re(f0, "[a-z]+", "i", 170), // repeated regex should deduplicate
                            ],
                            138,
                        ),
                        variant: None,
                        disambig: None,
                        span: sp(f0, 138, 180),
                    }]),
                    span: sp(f0, 130, 180),
                }),
                // Enum-shaped rule with 1 named variant -> MUST NOT unwrap AltArm!
                Item::Rule(RuleDecl {
                    is_start: false,
                    is_inline: false,
                    name: id(f0, "value", 190),
                    params: Vec::new(),
                    body: AstRuleBody::Arms(vec![Arm {
                        expr: SurfaceExpr::Seq {
                            items: vec![ident_expr(f0, "UINT", 200)], // 1-item Seq unwraps
                            span: sp(f0, 200, 204),
                        },
                        variant: Some(id(f0, "Num", 206)),
                        disambig: None,
                        span: sp(f0, 200, 210),
                    }]),
                    span: sp(f0, 190, 210),
                }),
            ],
        };

        let hir = lower_parsed("sample", files, vec![gf], &MemorySourceProvider::new())
            .expect("lowering succeeds");

        // 4 std terminals + 1 skip regex + 1 deduped "=" + 1 deduped /[a-z]+/i = 7 terminals
        assert_eq!(hir.terminals.len(), 7);
        assert_eq!(hir.skip_terms.len(), 2);
        assert_eq!(hir.trivia_terms.len(), 1);

        let eq_terms: Vec<_> = hir
            .terminals
            .values()
            .iter()
            .filter(|t| t.kind == TerminalKind::Literal("=".to_string()))
            .collect();
        assert_eq!(eq_terms.len(), 1);
        assert_eq!(eq_terms[0].priority, 200);
        assert!(eq_terms[0].anonymous);

        let re_terms: Vec<_> = hir
            .terminals
            .values()
            .iter()
            .filter(|t| {
                matches!(
                    &t.kind,
                    TerminalKind::Regex { pattern, flags }
                    if pattern == "[a-z]+" && flags.case_insensitive
                )
            })
            .collect();
        assert_eq!(re_terms.len(), 1);
        assert_eq!(re_terms[0].priority, 100);
        assert!(re_terms[0].anonymous);

        assert_eq!(hir.rules[hir.start_rule].name, "assign");
        assert!(matches!(
            hir.rules[hir.start_rule].body,
            RuleBody::Ebnf(eid) if matches!(hir.exprs[eid].kind, ExprKind::Seq(_))
        ));

        let val_rule = hir
            .rules
            .values()
            .iter()
            .find(|r| r.name == "value")
            .expect("value rule");
        match val_rule.body {
            RuleBody::Ebnf(eid) => match &hir.exprs[eid].kind {
                ExprKind::Alt(arms) => {
                    assert_eq!(arms.len(), 1);
                    assert_eq!(arms[0].variant.as_deref(), Some("Num"));
                    assert!(matches!(hir.exprs[arms[0].expr].kind, ExprKind::Term(_)));
                }
                other => panic!("expected Alt keeping variant, got {other:?}"),
            },
            _ => panic!("expected Ebnf"),
        }
    }

    #[test]
    fn expands_fragments_respecting_escapes_char_classes_and_cycles() {
        let mut files = SourceMap::new();
        let f0 = files.add_file("frag.ehwaz", "");
        let gf = GrammarFile {
            file: f0,
            comments: Vec::new(),
            items: vec![
                // Forward reference: HEX_BYTE uses HEX_DIGIT declared later
                Item::Terminal(TerminalDecl {
                    is_fragment: true,
                    name: id(f0, "HEX_BYTE", 0),
                    value: TerminalValue::Regex {
                        pattern: "{HEX_DIGIT}{HEX_DIGIT}".to_string(),
                        flags: String::new(),
                        span: sp(f0, 10, 30),
                    },
                    action: None,
                    span: sp(f0, 0, 30),
                }),
                Item::Terminal(TerminalDecl {
                    is_fragment: true,
                    name: id(f0, "HEX_DIGIT", 35),
                    value: TerminalValue::Regex {
                        pattern: "[0-9a-fA-F]".to_string(),
                        flags: String::new(),
                        span: sp(f0, 45, 58),
                    },
                    action: None,
                    span: sp(f0, 35, 58),
                }),
                Item::Terminal(TerminalDecl {
                    is_fragment: false,
                    name: id(f0, "ESCAPE_TEST", 60),
                    value: TerminalValue::Regex {
                        pattern: r"0x{HEX_BYTE}|\{HEX_DIGIT\}|[{HEX_DIGIT}]|\p{XID_Start}|\\{HEX_DIGIT}|[0-9]{2,4}".to_string(),
                        flags: String::new(),
                        span: sp(f0, 72, 140),
                    },
                    action: None,
                    span: sp(f0, 60, 140),
                }),
                Item::Rule(RuleDecl {
                    is_start: true,
                    is_inline: false,
                    name: id(f0, "main", 150),
                    params: Vec::new(),
                    body: AstRuleBody::Arms(vec![Arm {
                        expr: ident_expr(f0, "ESCAPE_TEST", 160),
                        variant: None,
                        disambig: None,
                        span: sp(f0, 160, 171),
                    }]),
                    span: sp(f0, 150, 171),
                }),
            ],
        };

        let hir = lower_parsed("frag", files, vec![gf], &MemorySourceProvider::new())
            .expect("fragment expansion succeeds");

        let esc = hir
            .terminals
            .values()
            .iter()
            .find(|t| t.name == "ESCAPE_TEST")
            .unwrap();
        let TerminalKind::Regex { pattern, .. } = &esc.kind else {
            panic!("expected regex");
        };
        assert_eq!(
            pattern,
            r"0x(?:(?:[0-9a-fA-F])(?:[0-9a-fA-F]))|\{HEX_DIGIT\}|[{HEX_DIGIT}]|\p{XID_Start}|\\(?:[0-9a-fA-F])|[0-9]{2,4}"
        );

        // Now test undefined fragment and cyclic fragment
        let mut files_err = SourceMap::new();
        let fe = files_err.add_file("bad_frag.ehwaz", "");
        let gf_err = GrammarFile {
            file: fe,
            comments: Vec::new(),
            items: vec![
                Item::Terminal(TerminalDecl {
                    is_fragment: true,
                    name: id(fe, "A", 0),
                    value: TerminalValue::Regex {
                        pattern: "{B}".to_string(),
                        flags: String::new(),
                        span: sp(fe, 5, 8),
                    },
                    action: None,
                    span: sp(fe, 0, 8),
                }),
                Item::Terminal(TerminalDecl {
                    is_fragment: true,
                    name: id(fe, "B", 10),
                    value: TerminalValue::Regex {
                        pattern: "{A}".to_string(),
                        flags: String::new(),
                        span: sp(fe, 15, 18),
                    },
                    action: None,
                    span: sp(fe, 10, 18),
                }),
                Item::Terminal(TerminalDecl {
                    is_fragment: false,
                    name: id(fe, "TOK", 20),
                    value: TerminalValue::Regex {
                        pattern: "{MISSING}".to_string(),
                        flags: String::new(),
                        span: sp(fe, 25, 34),
                    },
                    action: None,
                    span: sp(fe, 20, 34),
                }),
                Item::Rule(RuleDecl {
                    is_start: true,
                    is_inline: false,
                    name: id(fe, "r", 40),
                    params: Vec::new(),
                    body: AstRuleBody::Arms(vec![Arm {
                        expr: ident_expr(fe, "TOK", 45),
                        variant: None,
                        disambig: None,
                        span: sp(fe, 45, 48),
                    }]),
                    span: sp(fe, 40, 48),
                }),
            ],
        };
        let (_, diags) = lower_parsed("bad", files_err, vec![gf_err], &MemorySourceProvider::new())
            .expect_err("should catch cycle and missing fragment");
        let codes: Vec<_> = diags.errors().map(|d| d.code).collect();
        assert!(
            codes.contains(&"E2012"),
            "expected fragment cycle E2012: {codes:?}"
        );
        assert!(
            codes.contains(&"E2013"),
            "expected undefined fragment E2013: {codes:?}"
        );
    }

    #[test]
    fn monomorphizes_std_and_user_templates_with_memoization_and_cycle_detection() {
        let mut files = SourceMap::new();
        let f0 = files.add_file("poly.ehwaz", "");
        let gf = GrammarFile {
            file: f0,
            comments: Vec::new(),
            items: vec![
                use_mod(f0, &["std"], &["sep_by", "sep_by_trailing", "delim"], 0),
                use_mod(f0, &["std", "num"], &["UINT"], 30),
                use_mod(f0, &["std", "ascii"], &["IDENT"], 50),
                // User recursive template: parens<T> = T | "(" parens<T> ")"
                Item::Rule(RuleDecl {
                    is_start: false,
                    is_inline: false,
                    name: id(f0, "parens", 70),
                    params: vec![id(f0, "T", 77)],
                    body: AstRuleBody::Arms(vec![
                        Arm {
                            expr: ident_expr(f0, "T", 80),
                            variant: Some(id(f0, "Base", 82)),
                            disambig: None,
                            span: sp(f0, 80, 86),
                        },
                        Arm {
                            expr: seq(
                                f0,
                                vec![
                                    lit(f0, "(", 90),
                                    call_expr(f0, "parens", vec![ident_expr(f0, "T", 95)], 94),
                                    lit(f0, ")", 98),
                                ],
                                90,
                            ),
                            variant: Some(id(f0, "Wrap", 102)),
                            disambig: None,
                            span: sp(f0, 90, 106),
                        },
                    ]),
                    span: sp(f0, 70, 106),
                }),
                Item::Rule(RuleDecl {
                    is_start: true,
                    is_inline: false,
                    name: id(f0, "prog", 110),
                    params: Vec::new(),
                    body: AstRuleBody::Arms(vec![Arm {
                        expr: seq(
                            f0,
                            vec![
                                call_expr(
                                    f0,
                                    "delim",
                                    vec![
                                        lit(f0, "[", 120),
                                        call_expr(
                                            f0,
                                            "sep_by",
                                            vec![ident_expr(f0, "UINT", 125), lit(f0, ",", 130)],
                                            122,
                                        ),
                                        lit(f0, "]", 135),
                                    ],
                                    118,
                                ),
                                // Second identical call to sep_by<UINT, ","> should memoize!
                                call_expr(
                                    f0,
                                    "sep_by",
                                    vec![ident_expr(f0, "UINT", 145), lit(f0, ",", 150)],
                                    140,
                                ),
                                call_expr(
                                    f0,
                                    "sep_by_trailing",
                                    vec![ident_expr(f0, "IDENT", 160), lit(f0, ";", 166)],
                                    155,
                                ),
                                call_expr(f0, "parens", vec![ident_expr(f0, "UINT", 175)], 170),
                            ],
                            115,
                        ),
                        variant: None,
                        disambig: None,
                        span: sp(f0, 115, 180),
                    }]),
                    span: sp(f0, 110, 180),
                }),
            ],
        };

        let hir = lower_parsed("poly", files, vec![gf], &MemorySourceProvider::new())
            .expect("monomorphization succeeds");

        // 1 concrete rule (`prog`) + 4 unique specializations (`sep_by<UINT, ",">`, `delim`, `sep_by_trailing`, `parens<UINT>`)
        assert_eq!(hir.rules.len(), 5);
        let sep_specs: Vec<_> = hir
            .rules
            .values()
            .iter()
            .filter(|r| r.name.starts_with("sep_by<"))
            .collect();
        assert_eq!(sep_specs.len(), 1);
        assert_eq!(sep_specs[0].visibility, RuleVisibility::Inline);

        let parens_spec = hir
            .rules
            .values()
            .iter()
            .find(|r| r.name.starts_with("parens<"))
            .unwrap();
        assert_eq!(parens_spec.visibility, RuleVisibility::Normal);

        // Test diverging specialization cycle: inf<T> = inf<(T T)>
        let mut files_cyc = SourceMap::new();
        let fc = files_cyc.add_file("cyc.ehwaz", "");
        let gf_cyc = GrammarFile {
            file: fc,
            comments: Vec::new(),
            items: vec![
                use_mod(fc, &["std", "num"], &["UINT"], 0),
                Item::Rule(RuleDecl {
                    is_start: false,
                    is_inline: false,
                    name: id(fc, "inf", 10),
                    params: vec![id(fc, "T", 14)],
                    body: AstRuleBody::Arms(vec![Arm {
                        expr: call_expr(
                            fc,
                            "inf",
                            vec![seq(
                                fc,
                                vec![ident_expr(fc, "T", 22), ident_expr(fc, "T", 24)],
                                20,
                            )],
                            18,
                        ),
                        variant: None,
                        disambig: None,
                        span: sp(fc, 18, 28),
                    }]),
                    span: sp(fc, 10, 28),
                }),
                Item::Rule(RuleDecl {
                    is_start: true,
                    is_inline: false,
                    name: id(fc, "entry", 30),
                    params: Vec::new(),
                    body: AstRuleBody::Arms(vec![Arm {
                        expr: call_expr(fc, "inf", vec![ident_expr(fc, "UINT", 40)], 36),
                        variant: None,
                        disambig: None,
                        span: sp(fc, 36, 46),
                    }]),
                    span: sp(fc, 30, 46),
                }),
            ],
        };
        let (_, diags) = lower_parsed("cyc", files_cyc, vec![gf_cyc], &MemorySourceProvider::new())
            .expect_err("should catch specialization cycle");
        assert!(diags.errors().any(|d| d.code == "E2019"));
    }

    #[test]
    fn lowers_precedence_rules_and_rejects_unguarded_atoms_and_bad_tier_arms() {
        let mut files = SourceMap::new();
        let f0 = files.add_file("expr.ehwaz", "");
        let gf = GrammarFile {
            file: f0,
            comments: Vec::new(),
            items: vec![
                use_mod(f0, &["std", "num"], &["UINT"], 0),
                use_mod(f0, &["std", "ascii"], &["IDENT"], 20),
                Item::Rule(RuleDecl {
                    is_start: true,
                    is_inline: false,
                    name: id(f0, "expr", 40),
                    params: Vec::new(),
                    body: AstRuleBody::Precedence {
                        atoms: vec![
                            Arm {
                                expr: ident_expr(f0, "UINT", 50),
                                variant: Some(id(f0, "Lit", 55)),
                                disambig: None,
                                span: sp(f0, 50, 58),
                            },
                            Arm {
                                expr: seq(
                                    f0,
                                    vec![
                                        lit(f0, "(", 60),
                                        ident_expr(f0, "expr", 63),
                                        lit(f0, ")", 68),
                                    ],
                                    60,
                                ),
                                variant: Some(id(f0, "Group", 70)),
                                disambig: None,
                                span: sp(f0, 60, 75),
                            },
                        ],
                        tiers: vec![
                            PrecTier {
                                fixity: TierFixity::Postfix,
                                fixity_span: sp(f0, 80, 87),
                                arms: vec![Arm {
                                    expr: seq(
                                        f0,
                                        vec![ident_expr(f0, "expr", 90), lit(f0, "!", 95)],
                                        90,
                                    ),
                                    variant: Some(id(f0, "Fact", 98)),
                                    disambig: None,
                                    span: sp(f0, 90, 102),
                                }],
                                span: sp(f0, 80, 105),
                            },
                            PrecTier {
                                fixity: TierFixity::Prefix,
                                fixity_span: sp(f0, 110, 116),
                                arms: vec![Arm {
                                    expr: seq(
                                        f0,
                                        vec![
                                            lit(f0, "-", 120),
                                            lbl(f0, "val", ident_expr(f0, "expr", 125), 122),
                                        ],
                                        120,
                                    ),
                                    variant: Some(id(f0, "Neg", 130)),
                                    disambig: None,
                                    span: sp(f0, 120, 134),
                                }],
                                span: sp(f0, 110, 136),
                            },
                            PrecTier {
                                fixity: TierFixity::Left,
                                fixity_span: sp(f0, 140, 144),
                                arms: vec![Arm {
                                    expr: seq(
                                        f0,
                                        vec![
                                            ident_expr(f0, "expr", 146),
                                            lit(f0, "+", 151),
                                            ident_expr(f0, "expr", 155),
                                        ],
                                        146,
                                    ),
                                    variant: Some(id(f0, "Add", 160)),
                                    disambig: None,
                                    span: sp(f0, 146, 164),
                                }],
                                span: sp(f0, 140, 166),
                            },
                            PrecTier {
                                fixity: TierFixity::Right,
                                fixity_span: sp(f0, 170, 175),
                                arms: vec![Arm {
                                    expr: seq(
                                        f0,
                                        vec![
                                            lbl(f0, "cond", ident_expr(f0, "expr", 180), 178),
                                            lit(f0, "?", 185),
                                            ident_expr(f0, "expr", 189),
                                            lit(f0, ":", 194),
                                            lbl(f0, "alt", ident_expr(f0, "expr", 200), 197),
                                        ],
                                        178,
                                    ),
                                    variant: Some(id(f0, "Cond", 206)),
                                    disambig: None,
                                    span: sp(f0, 178, 210),
                                }],
                                span: sp(f0, 170, 212),
                            },
                        ],
                    },
                    span: sp(f0, 40, 215),
                }),
            ],
        };

        let hir = lower_parsed("expr", files, vec![gf], &MemorySourceProvider::new())
            .expect("precedence lowers cleanly");
        let RuleBody::Operators(op_id) = hir.rules[hir.start_rule].body else {
            panic!("expected OpRule");
        };
        let op_rule = &hir.op_rules[op_id];
        assert_eq!(op_rule.atoms.len(), 2);
        assert_eq!(op_rule.tiers.len(), 4);

        // Postfix: default field "operand"
        match &op_rule.tiers[0].arms[0].form {
            OpForm::Postfix { operand_field, .. } => {
                assert_eq!(hir.fields[*operand_field], "operand");
            }
            other => panic!("expected Postfix, got {other:?}"),
        }
        // Prefix: labeled field "val"
        match &op_rule.tiers[1].arms[0].form {
            OpForm::Prefix { operand_field, .. } => {
                assert_eq!(hir.fields[*operand_field], "val");
            }
            other => panic!("expected Prefix, got {other:?}"),
        }
        // Binary: default fields "lhs", "rhs"
        match &op_rule.tiers[2].arms[0].form {
            OpForm::Binary {
                lhs_field,
                rhs_field,
                ..
            } => {
                assert_eq!(hir.fields[*lhs_field], "lhs");
                assert_eq!(hir.fields[*rhs_field], "rhs");
            }
            other => panic!("expected Binary, got {other:?}"),
        }
        // Ternary: labeled "cond", default "mid", labeled "alt"
        match &op_rule.tiers[3].arms[0].form {
            OpForm::Ternary {
                test_field,
                mid_field,
                rhs_field,
                ..
            } => {
                assert_eq!(hir.fields[*test_field], "cond");
                assert_eq!(hir.fields[*mid_field], "mid");
                assert_eq!(hir.fields[*rhs_field], "alt");
            }
            other => panic!("expected Ternary, got {other:?}"),
        }

        // Now verify rejection of unguarded atoms and mismatched tier arms
        let mut files_bad = SourceMap::new();
        let fb = files_bad.add_file("bad_prec.ehwaz", "");
        let gf_bad = GrammarFile {
            file: fb,
            comments: Vec::new(),
            items: vec![
                use_mod(fb, &["std", "num"], &["UINT"], 0),
                Item::Rule(RuleDecl {
                    is_start: true,
                    is_inline: false,
                    name: id(fb, "expr", 10),
                    params: Vec::new(),
                    body: AstRuleBody::Precedence {
                        atoms: vec![
                            Arm {
                                expr: ident_expr(fb, "expr", 20), // bare self-ref alone!
                                variant: None,
                                disambig: None,
                                span: sp(fb, 20, 24),
                            },
                            Arm {
                                expr: seq(
                                    fb,
                                    vec![lit(fb, "-", 30), ident_expr(fb, "expr", 34)],
                                    30,
                                ), // bare self-ref at end!
                                variant: None,
                                disambig: None,
                                span: sp(fb, 30, 38),
                            },
                        ],
                        tiers: vec![
                            PrecTier {
                                fixity: TierFixity::Prefix,
                                fixity_span: sp(fb, 40, 46),
                                arms: vec![Arm {
                                    // Binary inside Prefix tier -> reject!
                                    expr: seq(
                                        fb,
                                        vec![
                                            ident_expr(fb, "expr", 50),
                                            lit(fb, "+", 55),
                                            ident_expr(fb, "expr", 59),
                                        ],
                                        50,
                                    ),
                                    variant: None,
                                    disambig: None,
                                    span: sp(fb, 50, 64),
                                }],
                                span: sp(fb, 40, 65),
                            },
                            PrecTier {
                                fixity: TierFixity::Left,
                                fixity_span: sp(fb, 70, 74),
                                arms: vec![Arm {
                                    // Prefix inside Left tier -> reject!
                                    expr: seq(
                                        fb,
                                        vec![lit(fb, "-", 78), ident_expr(fb, "expr", 82)],
                                        78,
                                    ),
                                    variant: None,
                                    disambig: None,
                                    span: sp(fb, 78, 86),
                                }],
                                span: sp(fb, 70, 88),
                            },
                        ],
                    },
                    span: sp(fb, 10, 90),
                }),
            ],
        };

        let (_, diags) = lower_parsed(
            "bad_prec",
            files_bad,
            vec![gf_bad],
            &MemorySourceProvider::new(),
        )
        .expect_err("bad precedence atoms and tiers must fail");
        let codes: Vec<_> = diags.errors().map(|d| d.code).collect();
        assert_eq!(codes.iter().filter(|&&c| c == "E2021").count(), 2);
        assert!(codes.contains(&"E2022"));
        assert!(codes.contains(&"E2024"));
    }

    #[test]
    fn handles_file_imports_cycles_duplicates_and_start_rule_errors() {
        // 1. Valid multi-file + diamond import
        let mut files = SourceMap::new();
        let f_main = files.add_file("main.ehwaz", "");
        let f_a = files.add_file("a.ehwaz", "");
        let f_b = files.add_file("b.ehwaz", "");
        let f_common = files.add_file("common.ehwaz", "");

        let gf_main = GrammarFile {
            file: f_main,
            comments: Vec::new(),
            items: vec![
                use_file(f_main, "a.ehwaz", 0),
                use_file(f_main, "b.ehwaz", 20),
                Item::Rule(RuleDecl {
                    is_start: false,
                    is_inline: false,
                    name: id(f_main, "root_rule", 40),
                    params: Vec::new(),
                    body: AstRuleBody::Arms(vec![Arm {
                        expr: seq(
                            f_main,
                            vec![ident_expr(f_main, "ra", 50), ident_expr(f_main, "rb", 55)],
                            50,
                        ),
                        variant: None,
                        disambig: None,
                        span: sp(f_main, 50, 58),
                    }]),
                    span: sp(f_main, 40, 58),
                }),
            ],
        };
        let gf_a = GrammarFile {
            file: f_a,
            comments: Vec::new(),
            items: vec![
                use_file(f_a, "common.ehwaz", 0),
                Item::Rule(RuleDecl {
                    is_start: false,
                    is_inline: false,
                    name: id(f_a, "ra", 20),
                    params: Vec::new(),
                    body: AstRuleBody::Arms(vec![Arm {
                        expr: ident_expr(f_a, "UINT", 25),
                        variant: None,
                        disambig: None,
                        span: sp(f_a, 25, 29),
                    }]),
                    span: sp(f_a, 20, 29),
                }),
            ],
        };
        let gf_b = GrammarFile {
            file: f_b,
            comments: Vec::new(),
            items: vec![
                use_file(f_b, "common.ehwaz", 0),
                Item::Rule(RuleDecl {
                    is_start: false,
                    is_inline: false,
                    name: id(f_b, "rb", 20),
                    params: Vec::new(),
                    body: AstRuleBody::Arms(vec![Arm {
                        expr: ident_expr(f_b, "UINT", 25),
                        variant: None,
                        disambig: None,
                        span: sp(f_b, 25, 29),
                    }]),
                    span: sp(f_b, 20, 29),
                }),
            ],
        };
        let gf_common = GrammarFile {
            file: f_common,
            comments: Vec::new(),
            items: vec![use_mod(f_common, &["std", "num"], &["UINT"], 0)],
        };

        let hir = lower_parsed(
            "diamond",
            files,
            vec![gf_main, gf_a, gf_b, gf_common],
            &MemorySourceProvider::new(),
        )
        .expect("diamond import should deduplicate cleanly");
        assert_eq!(hir.rules[hir.start_rule].name, "root_rule");

        // 2. Import cycle: a -> b -> a
        let mut cyc_files = SourceMap::new();
        let fc_a = cyc_files.add_file("a.ehwaz", "");
        let fc_b = cyc_files.add_file("b.ehwaz", "");
        let cyc_a = GrammarFile {
            file: fc_a,
            comments: Vec::new(),
            items: vec![use_file(fc_a, "b.ehwaz", 0)],
        };
        let cyc_b = GrammarFile {
            file: fc_b,
            comments: Vec::new(),
            items: vec![use_file(fc_b, "a.ehwaz", 0)],
        };
        let (_, diags) = lower_parsed(
            "cyc",
            cyc_files,
            vec![cyc_a, cyc_b],
            &MemorySourceProvider::new(),
        )
        .expect_err("import cycle must fail");
        assert!(diags.errors().any(|d| d.code == "E2003"));

        // 3. Duplicate file import in same file & conflicting skip/trivia & multiple start rules
        let mut dup_files = SourceMap::new();
        let fd_main = dup_files.add_file("main.ehwaz", "");
        let fd_sub = dup_files.add_file("sub.ehwaz", "");
        let dup_main = GrammarFile {
            file: fd_main,
            comments: Vec::new(),
            items: vec![
                use_file(fd_main, "sub.ehwaz", 0),
                use_file(fd_main, "./sub.ehwaz", 20),
            ],
        };
        let dup_sub = GrammarFile {
            file: fd_sub,
            comments: Vec::new(),
            items: Vec::new(),
        };
        let (_, diags) = lower_parsed(
            "dup",
            dup_files,
            vec![dup_main, dup_sub],
            &MemorySourceProvider::new(),
        )
        .expect_err("duplicate import must fail");
        assert!(diags.errors().any(|d| d.code == "E2002"));

        // 4. Multiple start rules & skip+trivia conflict
        let mut bad_files = SourceMap::new();
        let fb = bad_files.add_file("bad.ehwaz", "");
        let bad_gf = GrammarFile {
            file: fb,
            comments: Vec::new(),
            items: vec![
                use_mod(fb, &["std", "ws"], &["WHITESPACE"], 0),
                Item::Channel(ChannelDecl {
                    kind: ChannelKind::Skip,
                    targets: vec![ChannelTarget::Ident(id(fb, "WHITESPACE", 20))],
                    action: None,
                    span: sp(fb, 15, 32),
                }),
                Item::Channel(ChannelDecl {
                    kind: ChannelKind::Trivia,
                    targets: vec![ChannelTarget::Ident(id(fb, "WHITESPACE", 40))],
                    action: None,
                    span: sp(fb, 35, 52),
                }),
                Item::Rule(RuleDecl {
                    is_start: true,
                    is_inline: false,
                    name: id(fb, "r1", 60),
                    params: Vec::new(),
                    body: AstRuleBody::Arms(vec![Arm {
                        expr: lit(fb, "a", 65),
                        variant: None,
                        disambig: None,
                        span: sp(fb, 65, 68),
                    }]),
                    span: sp(fb, 60, 68),
                }),
                Item::Rule(RuleDecl {
                    is_start: true,
                    is_inline: false,
                    name: id(fb, "r2", 70),
                    params: Vec::new(),
                    body: AstRuleBody::Arms(vec![Arm {
                        expr: lit(fb, "b", 75),
                        variant: None,
                        disambig: None,
                        span: sp(fb, 75, 78),
                    }]),
                    span: sp(fb, 70, 78),
                }),
            ],
        };
        let (_, diags) = lower_parsed("bad", bad_files, vec![bad_gf], &MemorySourceProvider::new())
            .expect_err("multiple start + channel conflict must fail");
        let codes: Vec<_> = diags.errors().map(|d| d.code).collect();
        assert!(codes.contains(&"E2015"));
        assert!(codes.contains(&"E2025"));
    }

    #[test]
    fn rejects_grammar_with_only_inline_rules_and_no_start_rule() {
        let mut files = SourceMap::new();
        let f0 = files.add_file("inline_only.ehwaz", "");
        let gf = GrammarFile {
            file: f0,
            comments: Vec::new(),
            items: vec![Item::Rule(RuleDecl {
                is_start: false,
                is_inline: true,
                name: id(f0, "helper", 0),
                params: Vec::new(),
                body: AstRuleBody::Arms(vec![Arm {
                    expr: lit(f0, "ok", 10),
                    variant: None,
                    disambig: None,
                    span: sp(f0, 10, 14),
                }]),
                span: sp(f0, 0, 14),
            })],
        };
        let (_, diags) = lower_parsed("inline_only", files, vec![gf], &MemorySourceProvider::new())
            .expect_err("no non-inline start rule must fail");
        assert!(diags.errors().any(|d| d.code == "E2026"));
    }

    #[test]
    fn validates_precedence_complex_forms_nonassoc_and_inline_atom_guards() {
        let mut files = SourceMap::new();
        let f0 = files.add_file("complex_prec.ehwaz", "");
        let gf = GrammarFile {
            file: f0,
            comments: Vec::new(),
            items: vec![
                use_mod(f0, &["std"], &["delim", "sep_by"], 0),
                use_mod(f0, &["std", "num"], &["UINT"], 20),
                Item::Rule(RuleDecl {
                    is_start: true,
                    is_inline: false,
                    name: id(f0, "expr", 40),
                    params: Vec::new(),
                    body: AstRuleBody::Precedence {
                        atoms: vec![
                            Arm {
                                expr: ident_expr(f0, "UINT", 50),
                                variant: None,
                                disambig: None,
                                span: sp(f0, 50, 54),
                            },
                            // Guarded via std.delim<"(", expr, ")">
                            Arm {
                                expr: call_expr(
                                    f0,
                                    "delim",
                                    vec![
                                        lit(f0, "(", 60),
                                        ident_expr(f0, "expr", 63),
                                        lit(f0, ")", 68),
                                    ],
                                    58,
                                ),
                                variant: None,
                                disambig: None,
                                span: sp(f0, 58, 72),
                            },
                        ],
                        tiers: vec![
                            PrecTier {
                                fixity: TierFixity::Postfix,
                                fixity_span: sp(f0, 80, 87),
                                arms: vec![Arm {
                                    // expr "[" idx:expr "]"
                                    expr: seq(
                                        f0,
                                        vec![
                                            ident_expr(f0, "expr", 90),
                                            lit(f0, "[", 95),
                                            lbl(f0, "idx", ident_expr(f0, "expr", 102), 98),
                                            lit(f0, "]", 108),
                                        ],
                                        90,
                                    ),
                                    variant: Some(id(f0, "Index", 112)),
                                    disambig: None,
                                    span: sp(f0, 90, 117),
                                }],
                                span: sp(f0, 80, 118),
                            },
                            PrecTier {
                                fixity: TierFixity::Nonassoc,
                                fixity_span: sp(f0, 120, 128),
                                arms: vec![
                                    Arm {
                                        expr: seq(
                                            f0,
                                            vec![
                                                ident_expr(f0, "expr", 130),
                                                lit(f0, "==", 135),
                                                ident_expr(f0, "expr", 140),
                                            ],
                                            130,
                                        ),
                                        variant: Some(id(f0, "Eq", 146)),
                                        disambig: None,
                                        span: sp(f0, 130, 148),
                                    },
                                    Arm {
                                        // Default ternary field names: test, mid, rhs
                                        expr: seq(
                                            f0,
                                            vec![
                                                ident_expr(f0, "expr", 150),
                                                lit(f0, "?", 155),
                                                ident_expr(f0, "expr", 159),
                                                lit(f0, ":", 164),
                                                ident_expr(f0, "expr", 168),
                                            ],
                                            150,
                                        ),
                                        variant: None,
                                        disambig: None,
                                        span: sp(f0, 150, 173),
                                    },
                                ],
                                span: sp(f0, 120, 175),
                            },
                        ],
                    },
                    span: sp(f0, 40, 176),
                }),
            ],
        };

        let hir = lower_parsed(
            "complex_prec",
            files,
            vec![gf],
            &MemorySourceProvider::new(),
        )
        .expect("complex guarded atom + postfix index + nonassoc + default ternary succeeds");
        let RuleBody::Operators(op_id) = hir.rules[hir.start_rule].body else {
            panic!("expected OpRule");
        };
        let op = &hir.op_rules[op_id];
        assert_eq!(op.tiers[1].kind, TierKind::Infix(Associativity::Nonassoc));
        match &op.tiers[1].arms[1].form {
            OpForm::Ternary {
                test_field,
                mid_field,
                rhs_field,
                ..
            } => {
                assert_eq!(hir.fields[*test_field], "test");
                assert_eq!(hir.fields[*mid_field], "mid");
                assert_eq!(hir.fields[*rhs_field], "rhs");
            }
            other => panic!("expected Ternary, got {other:?}"),
        }

        // Now verify `sep_by<expr, ",">` in atoms IS rejected as unguarded self-recursion,
        // and `("(" expr ")"?)` is also rejected.
        let mut bad_files = SourceMap::new();
        let fb = bad_files.add_file("unguarded_inline.ehwaz", "");
        let bad_gf = GrammarFile {
            file: fb,
            comments: Vec::new(),
            items: vec![
                use_mod(fb, &["std"], &["sep_by"], 0),
                Item::Rule(RuleDecl {
                    is_start: true,
                    is_inline: false,
                    name: id(fb, "expr", 20),
                    params: Vec::new(),
                    body: AstRuleBody::Precedence {
                        atoms: vec![
                            Arm {
                                expr: call_expr(
                                    fb,
                                    "sep_by",
                                    vec![ident_expr(fb, "expr", 35), lit(fb, ",", 40)],
                                    25,
                                ),
                                variant: None,
                                disambig: None,
                                span: sp(fb, 25, 44),
                            },
                            Arm {
                                expr: seq(
                                    fb,
                                    vec![
                                        lit(fb, "(", 50),
                                        ident_expr(fb, "expr", 53),
                                        SurfaceExpr::Repeat {
                                            inner: Box::new(lit(fb, ")", 58)),
                                            kind: RepeatKind::Optional,
                                            span: sp(fb, 58, 62),
                                        },
                                    ],
                                    50,
                                ),
                                variant: None,
                                disambig: None,
                                span: sp(fb, 50, 62),
                            },
                        ],
                        tiers: Vec::new(),
                    },
                    span: sp(fb, 20, 65),
                }),
            ],
        };
        let (_, diags) = lower_parsed(
            "unguarded_inline",
            bad_files,
            vec![bad_gf],
            &MemorySourceProvider::new(),
        )
        .expect_err("unguarded inline template and optional closer must fail");
        assert_eq!(diags.errors().filter(|d| d.code == "E2021").count(), 2);
    }

    #[test]
    fn checks_std_import_conflicts_arity_and_parameter_hygiene() {
        // Parameter hygiene: caller defines rule `T = "t"` and calls `wrap<T>` where `wrap<T> = "(" T ")"`.
        let mut files = SourceMap::new();
        let f0 = files.add_file("hygiene.ehwaz", "");
        let gf = GrammarFile {
            file: f0,
            comments: Vec::new(),
            items: vec![
                use_mod(f0, &["std"], &["sep_by"], 0),
                use_mod(f0, &["std", "num"], &["UINT"], 15),
                Item::Terminal(TerminalDecl {
                    is_fragment: true,
                    name: id(f0, "STAR", 30),
                    value: TerminalValue::Literal {
                        value: "*".to_string(),
                        case_insensitive: false,
                        span: sp(f0, 38, 41),
                    },
                    action: None,
                    span: sp(f0, 30, 41),
                }),
                Item::Terminal(TerminalDecl {
                    is_fragment: false,
                    name: id(f0, "STARS", 45),
                    value: TerminalValue::Regex {
                        pattern: "{STAR}+".to_string(),
                        flags: String::new(),
                        span: sp(f0, 52, 59),
                    },
                    action: None,
                    span: sp(f0, 45, 59),
                }),
                Item::Rule(RuleDecl {
                    is_start: false,
                    is_inline: false,
                    name: id(f0, "wrap", 65),
                    params: vec![id(f0, "T", 70)],
                    body: AstRuleBody::Arms(vec![Arm {
                        expr: seq(
                            f0,
                            vec![lit(f0, "(", 75), ident_expr(f0, "T", 78), lit(f0, ")", 80)],
                            75,
                        ),
                        variant: None,
                        disambig: None,
                        span: sp(f0, 75, 82),
                    }]),
                    span: sp(f0, 65, 82),
                }),
                Item::Rule(RuleDecl {
                    is_start: false,
                    is_inline: false,
                    name: id(f0, "T", 85),
                    params: Vec::new(),
                    body: AstRuleBody::Arms(vec![Arm {
                        expr: ident_expr(f0, "STARS", 90),
                        variant: None,
                        disambig: None,
                        span: sp(f0, 90, 95),
                    }]),
                    span: sp(f0, 85, 95),
                }),
                Item::Rule(RuleDecl {
                    is_start: true,
                    is_inline: false,
                    name: id(f0, "entry", 100),
                    params: Vec::new(),
                    body: AstRuleBody::Arms(vec![Arm {
                        expr: seq(
                            f0,
                            vec![
                                call_expr(f0, "wrap", vec![ident_expr(f0, "T", 112)], 107),
                                call_expr(
                                    f0,
                                    "sep_by",
                                    vec![
                                        call_expr(
                                            f0,
                                            "sep_by",
                                            vec![ident_expr(f0, "UINT", 130), lit(f0, ",", 135)],
                                            122,
                                        ),
                                        lit(f0, ";", 140),
                                    ],
                                    115,
                                ),
                            ],
                            107,
                        ),
                        variant: None,
                        disambig: None,
                        span: sp(f0, 107, 145),
                    }]),
                    span: sp(f0, 100, 145),
                }),
            ],
        };
        let hir = lower_parsed("hygiene", files, vec![gf], &MemorySourceProvider::new())
            .expect("hygiene and nested sep_by succeed");
        let stars = hir
            .terminals
            .values()
            .iter()
            .find(|t| t.name == "STARS")
            .unwrap();
        assert!(matches!(
            &stars.kind,
            TerminalKind::Regex { pattern, .. } if pattern == r"(?:\*)+"
        ));

        // Conflicting std imports: std.ws.WHITESPACE vs std.json.WHITESPACE + bad arity
        let mut bad_files = SourceMap::new();
        let fb = bad_files.add_file("conflicts.ehwaz", "");
        let bad_gf = GrammarFile {
            file: fb,
            comments: Vec::new(),
            items: vec![
                use_mod(fb, &["std", "ws"], &["WHITESPACE"], 0),
                use_mod(fb, &["std", "json"], &["WHITESPACE"], 20),
                use_mod(fb, &["std"], &["sep_by"], 40),
                Item::Rule(RuleDecl {
                    is_start: true,
                    is_inline: false,
                    name: id(fb, "entry", 60),
                    params: Vec::new(),
                    body: AstRuleBody::Arms(vec![Arm {
                        expr: call_expr(fb, "sep_by", vec![ident_expr(fb, "WHITESPACE", 75)], 68),
                        variant: None,
                        disambig: None,
                        span: sp(fb, 68, 86),
                    }]),
                    span: sp(fb, 60, 86),
                }),
            ],
        };
        let (_, diags) = lower_parsed(
            "conflicts",
            bad_files,
            vec![bad_gf],
            &MemorySourceProvider::new(),
        )
        .expect_err("conflicting std import + bad template arity must fail");
        let codes: Vec<_> = diags.errors().map(|d| d.code).collect();
        assert!(codes.contains(&"E2007"));
        assert!(codes.contains(&"E2018"));
    }
}
