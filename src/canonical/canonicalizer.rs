use super::finalize::finalize;
use super::ir::{
    AstField, AstList, AstNode, Expr, Import, ImportProvider, IrDocument, OpGroup as IrOpGroup,
    OpMapping as IrOpMapping, RuleDef, SourceInfo, Span, Symbol, SymbolOrigin, TerminalDef,
};
use super::passes::run_to_fixpoint;
use super::stdlib::find_std_terminal;
use crate::dfa_compiler::compiler::{DfaCompileError, compile_combined_dfa, compile_dfa};
use crate::dfa_compiler::dense::{extract_combined_dfa, extract_dfa};
use crate::parser::surface::{
    Annotation, AnnotationArg, Directive, DirectiveValue, Expr as SurfaceExpr,
    ExprKind as SurfaceExprKind, GrammarFile, OpGroup as SurfaceOpGroup, Rule as SurfaceRule,
    Terminal as SurfaceTerminal,
};
use crate::util::fingerprint::fingerprint_str;
use crate::util::id::{expr_id, rule_id, terminal_id};
use crate::util::uid::{self, generate_uid};
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::path::{Path, PathBuf};
use thiserror::Error;

/// Errors that can occur during canonicalization.
#[derive(Debug, Error)]
pub enum CanonicalizeError {
    #[error("duplicate {kind} definition: '{name}'")]
    DuplicateDefinition { kind: String, name: String },
    #[error("undefined symbol referenced: '{name}'")]
    UndefinedSymbol { name: String },
    #[error("unknown directive '%{0}'")]
    UnknownDirective(String),
    #[error("invalid value for directive '%{name}': {message}")]
    InvalidDirectiveValue { name: String, message: String },
    #[error("start rule '{0}' is not defined")]
    UndefinedStartRule(String),
    #[error("imported symbol '{0}' not found in std")]
    UnknownStdImport(String),
    #[error("failed to read included file '{path}': {source}")]
    IncludeFileError {
        path: PathBuf,
        #[source]
        source: std::io::Error,
    },
    #[error("parse error in included file '{path}': {source}")]
    IncludeParseError {
        path: PathBuf,
        #[source]
        source: crate::parser::parser::ParseError,
    },
    #[error("annotation '@{0}' is not supported in the MVP")]
    UnsupportedAnnotation(String),
    #[error("failed to compile regex terminal '{name}': {source}")]
    RegexCompileError {
        name: String,
        #[source]
        source: Box<DfaCompileError>,
    },
}

/// Canonicalizer: transforms Surface IR into Canonical Grammar IR.
pub struct Canonicalizer {
    root_file: PathBuf,
    source_text: String,
}

impl Canonicalizer {
    pub fn new(root_file: impl Into<PathBuf>, source_text: impl Into<String>) -> Self {
        Self {
            root_file: root_file.into(),
            source_text: source_text.into(),
        }
    }

    pub fn canonicalize(&self, surface: GrammarFile) -> Result<IrDocument, CanonicalizeError> {
        self.canonicalize_internal(surface, true)
    }

    /// Canonicalize without running optimization passes (C1..C4).
    pub fn canonicalize_without_passes(
        &self,
        surface: GrammarFile,
    ) -> Result<IrDocument, CanonicalizeError> {
        self.canonicalize_internal(surface, false)
    }

    fn canonicalize_internal(
        &self,
        surface: GrammarFile,
        run_passes: bool,
    ) -> Result<IrDocument, CanonicalizeError> {
        let grammar_name = self.resolve_grammar_name(&surface);
        let mut doc = IrDocument::new(&grammar_name);

        doc.grammar.source = SourceInfo {
            root_file: self.root_file.to_string_lossy().to_string(),
            source_hash: fingerprint_str(&self.source_text),
        };

        // Assign persistent UID to the grammar.
        doc.grammar.uid = Some(generate_uid(
            uid::UID_PREFIX_GRAMMAR,
            &format!(
                "v{}:{}",
                doc.versions.grammar_version, doc.grammar.source.root_file
            ),
        ));

        let mut ctx = Context::new(&mut doc, &self.root_file);

        // Process directives first so that %skip and %start are known.
        ctx.process_directives(&surface.directives)?;

        // Process imports (std and file includes).
        ctx.process_annotations(&surface.annotations)?;

        // Process local terminal definitions.
        ctx.process_terminals(&surface.terminals)?;

        // Promote inline regex skips to anonymous terminals.
        ctx.promote_inline_skips()?;

        // Collect string literals and promote them to anonymous terminals.
        ctx.collect_anonymous_literals(&surface.rules)?;

        // Mark @trivia terminals.
        ctx.apply_trivia_annotations();

        // Build combined DFA for all regex terminals.
        ctx.build_combined_dfa()?;

        // Process local rule definitions.
        ctx.process_rules(&surface.rules)?;

        // Collect labels from rule expressions and populate AstField entries.
        ctx.collect_labels()?;

        // Apply @field annotations (overrides/adds fields declared via @field).
        ctx.apply_field_annotations()?;

        // Apply @list annotations.
        ctx.apply_list_annotations();

        // Run canonicalizer optimization passes (C1, C3, C2) to fixpoint.
        if run_passes {
            ctx.run_optimization_passes();
        }

        // Resolve %start if present.
        ctx.resolve_start_rule()?;

        // `ctx` borrows `doc` mutably; drop it before the shared finalize step.
        drop(ctx);

        // Recompute dependency graph and fingerprints after all canonicalization.
        finalize(&mut doc);

        Ok(doc)
    }

    fn resolve_grammar_name(&self, surface: &GrammarFile) -> String {
        for directive in &surface.directives {
            if directive.name == "grammar"
                && let DirectiveValue::Ident(name) = &directive.value
            {
                return name.clone();
            }
        }

        // Derive from filename stem.
        self.root_file
            .file_stem()
            .map(|s| s.to_string_lossy().to_string())
            .map(|stem| to_pascal_case(&stem))
            .unwrap_or_else(|| "Grammar".to_string())
    }
}

struct Context<'a> {
    doc: &'a mut IrDocument,
    root_file: &'a Path,
    // Map from symbol name (e.g., "NUMBER") to entity ID and kind.
    symbol_ids: HashMap<String, (String, String)>,
    // Inline skip directives collected from %skip /.../.
    inline_skips: Vec<String>,
    // Anonymous literal terminals: value -> terminal ID.
    anonymous_literals: BTreeMap<String, String>,
    // Local rule names for duplicate detection.
    local_rules: BTreeSet<String>,
    // Local terminal names.
    local_terminals: BTreeSet<String>,
    // Imported terminal names.
    imported_terminals: BTreeSet<String>,
    // Expression counter for generating unique expression IDs.
    expr_counter: HashMap<String, usize>,
    // Pending @since/@deprecated annotations to apply to the next rule/terminal.
    pending_annotations: Vec<String>,
    // @inline targets collected before rules are registered.
    pending_inlines: BTreeSet<String>,
    // @expect target -> message, collected before rules registered.
    pending_expects: BTreeMap<String, String>,
    // @node rule -> PascalName
    pending_nodes: BTreeMap<String, String>,
    // @field rule -> list of field-specs (each is vec of (key,value) from one @field block)
    pending_fields: BTreeMap<String, Vec<Vec<(String, String)>>>,
    // terminals marked @trivia
    pending_trivia: BTreeSet<String>,
    // @list rule -> (separator, allow_trailing)
    pending_lists: BTreeMap<String, (String, bool)>,
    // @pratt targets collected before rules are registered.
    pending_pratt: BTreeSet<String>,
}

impl<'a> Context<'a> {
    fn new(doc: &'a mut IrDocument, root_file: &'a Path) -> Self {
        Self {
            doc,
            root_file,
            symbol_ids: HashMap::new(),
            inline_skips: Vec::new(),
            anonymous_literals: BTreeMap::new(),
            local_rules: BTreeSet::new(),
            local_terminals: BTreeSet::new(),
            imported_terminals: BTreeSet::new(),
            expr_counter: HashMap::new(),
            pending_annotations: Vec::new(),
            pending_inlines: BTreeSet::new(),
            pending_expects: BTreeMap::new(),
            pending_nodes: BTreeMap::new(),
            pending_fields: BTreeMap::new(),
            pending_trivia: BTreeSet::new(),
            pending_lists: BTreeMap::new(),
            pending_pratt: BTreeSet::new(),
        }
    }

    fn process_directives(&mut self, directives: &[Directive]) -> Result<(), CanonicalizeError> {
        for directive in directives {
            match directive.name.as_str() {
                "grammar" => {
                    // Already handled.
                }
                "start" => {
                    if let DirectiveValue::Ident(rule_name) = &directive.value {
                        self.doc.grammar.start_rule =
                            Some(rule_id(&self.doc.grammar.name, rule_name));
                    }
                }
                "skip" => match &directive.value {
                    DirectiveValue::Ident(name) => {
                        self.doc
                            .lexicon
                            .skip
                            .push(terminal_id(&self.doc.grammar.name, name));
                    }
                    DirectiveValue::Regex(pattern) => {
                        self.inline_skips.push(pattern.clone());
                    }
                    _ => {}
                },
                "type" => {
                    if let DirectiveValue::TypeSpec { family, k } = &directive.value {
                        // Accept `LL` (LL(k)) and `LALR` (LALR(1)). Any other
                        // family is rejected; see plan 10 for the LALR
                        // backend, plan 09 for LL/Pratt.
                        let parsed = match family.as_str() {
                            "LL" => crate::canonical::ir::ParserFamily::Ll,
                            "LALR" => crate::canonical::ir::ParserFamily::Lalr,
                            other => {
                                return Err(CanonicalizeError::InvalidDirectiveValue {
                                    name: "type".to_string(),
                                    message: format!(
                                        "unsupported parser family '{other}'; expected 'LL' or 'LALR'"
                                    ),
                                });
                            }
                        };
                        // LALR is inherently 1-token lookahead; reject
                        // explicit `k > 1` requests. `k` omitted or `k == 1`
                        // is accepted.
                        if matches!(parsed, crate::canonical::ir::ParserFamily::Lalr)
                            && let Some(requested_k) = k
                            && *requested_k != 1
                        {
                            return Err(CanonicalizeError::InvalidDirectiveValue {
                                name: "type".to_string(),
                                message: format!(
                                    "LALR is 1-token lookahead; got LALR({requested_k}); use '%type LALR' or '%type LALR(1)'"
                                ),
                            });
                        }
                        self.doc.grammar.parser_type.family = parsed;
                        if let Some(requested_k) = k {
                            self.doc.grammar.parser_type.requested_k = Some(*requested_k);
                            self.doc.grammar.parser_type.auto_k = false;
                        }
                    }
                }
                "op" => {
                    if let DirectiveValue::OpBlock(groups) = &directive.value {
                        self.process_op_directive(groups)?;
                    }
                }
                "version" => {
                    if let DirectiveValue::Integer(version) = directive.value {
                        if version == 0 {
                            return Err(CanonicalizeError::InvalidDirectiveValue {
                                name: "version".to_string(),
                                message: "version must be a positive integer".to_string(),
                            });
                        }
                        self.doc.grammar.version = version;
                        self.doc.versions.grammar_version = version;
                    }
                }
                "package" => {
                    if let DirectiveValue::Ident(package) = &directive.value {
                        self.doc.grammar.package_name = Some(package.clone());
                    }
                }
                _ => return Err(CanonicalizeError::UnknownDirective(directive.name.clone())),
            }
        }
        Ok(())
    }

    /// Validate and store operator groups from `%op { ... }`.
    fn process_op_directive(&mut self, groups: &[SurfaceOpGroup]) -> Result<(), CanonicalizeError> {
        let mut ir_groups = Vec::new();

        for group in groups {
            // Validate associativity.
            let assoc = group.associativity.as_str();
            if assoc != "left" && assoc != "right" && assoc != "none" {
                return Err(CanonicalizeError::InvalidDirectiveValue {
                    name: "op".to_string(),
                    message: format!(
                        "invalid associativity '{}' for operator group '{}'; expected 'left', 'right', or 'none'",
                        assoc, group.name
                    ),
                });
            }

            // Token spellings must be unique within a group.
            let mut seen_spellings = BTreeSet::new();
            let mut mappings = BTreeMap::new();
            for mapping in &group.mappings {
                if !seen_spellings.insert(&mapping.spelling) {
                    return Err(CanonicalizeError::InvalidDirectiveValue {
                        name: "op".to_string(),
                        message: format!(
                            "duplicate token spelling '{}' in operator group '{}'",
                            mapping.spelling, group.name
                        ),
                    });
                }
                // Validate per-operator associativity override if present.
                if let Some(op_assoc) = &mapping.associativity {
                    let a = op_assoc.as_str();
                    if a != "left" && a != "right" && a != "none" {
                        return Err(CanonicalizeError::InvalidDirectiveValue {
                            name: "op".to_string(),
                            message: format!(
                                "invalid associativity '{}' for operator '{}' in group '{}'; expected 'left', 'right', or 'none'",
                                a, mapping.spelling, group.name
                            ),
                        });
                    }
                }
                mappings.insert(
                    mapping.spelling.clone(),
                    IrOpMapping {
                        op_name: mapping.op_name.clone(),
                        binding_power: mapping.binding_power,
                        associativity: mapping.associativity.clone(),
                    },
                );
            }

            let ordinal = ir_groups
                .iter()
                .filter(|existing: &&IrOpGroup| existing.name == group.name)
                .count()
                + 1;
            ir_groups.push(IrOpGroup {
                id: format!(
                    "op-group:{}.{}.{}",
                    self.doc.grammar.name, group.name, ordinal
                ),
                name: group.name.clone(),
                mappings,
                binding_power: group.binding_power,
                associativity: group.associativity.clone(),
                fixity: group.fixity.clone(),
            });
        }

        self.doc.ast.op_groups = ir_groups;
        Ok(())
    }

    fn process_annotations(&mut self, annotations: &[Annotation]) -> Result<(), CanonicalizeError> {
        for annotation in annotations {
            match annotation.name.as_str() {
                "import" => match &annotation.arg {
                    AnnotationArg::Symbol(parts) => {
                        self.process_std_import(parts)?;
                    }
                    AnnotationArg::File(path) => {
                        self.process_file_include(path)?;
                    }
                    _ => {
                        return Err(CanonicalizeError::UnsupportedAnnotation(
                            annotation.name.clone(),
                        ));
                    }
                },
                "since" | "deprecated" => {
                    if let AnnotationArg::Integer(version) = annotation.arg {
                        // Validate: version should not exceed grammar version.
                        // Grammar version may not be set yet if %version appears after
                        // annotations, so we defer the check to process_rules().
                        let tag = format!("{}:{}", annotation.name, version);
                        self.pending_annotations.push(tag);
                    } else {
                        return Err(CanonicalizeError::UnsupportedAnnotation(
                            annotation.name.clone(),
                        ));
                    }
                }
                "inline" => {
                    if let AnnotationArg::Inline(target) = &annotation.arg {
                        self.pending_inlines.insert(target.clone());
                    } else {
                        return Err(CanonicalizeError::UnsupportedAnnotation(
                            annotation.name.clone(),
                        ));
                    }
                }
                "expect" => {
                    if let AnnotationArg::Expect { target, message } = &annotation.arg {
                        self.pending_expects.insert(target.clone(), message.clone());
                    } else {
                        return Err(CanonicalizeError::UnsupportedAnnotation(
                            annotation.name.clone(),
                        ));
                    }
                }
                "node" => {
                    if let AnnotationArg::Node { target, name } = &annotation.arg {
                        self.pending_nodes.insert(target.clone(), name.clone());
                    } else {
                        return Err(CanonicalizeError::UnsupportedAnnotation(
                            annotation.name.clone(),
                        ));
                    }
                }
                "field" => {
                    if let AnnotationArg::Field { target, spec } = &annotation.arg {
                        self.pending_fields
                            .entry(target.clone())
                            .or_default()
                            .push(spec.clone());
                    } else {
                        return Err(CanonicalizeError::UnsupportedAnnotation(
                            annotation.name.clone(),
                        ));
                    }
                }
                "trivia" => {
                    if let AnnotationArg::Trivia(target) = &annotation.arg {
                        self.pending_trivia.insert(target.clone());
                    } else {
                        return Err(CanonicalizeError::UnsupportedAnnotation(
                            annotation.name.clone(),
                        ));
                    }
                }
                "list" => {
                    if let AnnotationArg::List { target, spec } = &annotation.arg {
                        let mut separator = String::new();
                        let mut allow_trailing = false;
                        for (k, v) in spec {
                            match k.as_str() {
                                "separator" => separator = v.clone(),
                                "allowTrailing" => allow_trailing = v == "true",
                                _ => {}
                            }
                        }
                        if !separator.is_empty() {
                            self.pending_lists
                                .insert(target.clone(), (separator, allow_trailing));
                        }
                    } else {
                        return Err(CanonicalizeError::UnsupportedAnnotation(
                            annotation.name.clone(),
                        ));
                    }
                }
                "pratt" => {
                    if let AnnotationArg::Pratt(target) = &annotation.arg {
                        self.pending_pratt.insert(target.clone());
                    } else {
                        return Err(CanonicalizeError::UnsupportedAnnotation(
                            annotation.name.clone(),
                        ));
                    }
                }
                _ => {
                    return Err(CanonicalizeError::UnsupportedAnnotation(
                        annotation.name.clone(),
                    ));
                }
            }
        }
        Ok(())
    }

    fn process_std_import(&mut self, parts: &[String]) -> Result<(), CanonicalizeError> {
        if parts.len() != 2 || parts[0] != "std" {
            return Err(CanonicalizeError::UnknownStdImport(parts.join(".")));
        }

        let symbol_name = &parts[1];
        let std_term = find_std_terminal(symbol_name)
            .ok_or_else(|| CanonicalizeError::UnknownStdImport(symbol_name.clone()))?;

        let grammar_name = self.doc.grammar.name.clone();
        let entity_id = terminal_id(&grammar_name, symbol_name);

        if self.symbol_ids.contains_key(symbol_name) {
            return Err(CanonicalizeError::DuplicateDefinition {
                kind: "terminal".to_string(),
                name: symbol_name.clone(),
            });
        }

        self.symbol_ids.insert(
            symbol_name.clone(),
            (entity_id.clone(), "terminal".to_string()),
        );
        self.imported_terminals.insert(symbol_name.clone());

        self.doc.symbols.insert(
            entity_id.clone(),
            Symbol {
                kind: "terminal".to_string(),
                name: symbol_name.clone(),
                origin: SymbolOrigin {
                    kind: "import".to_string(),
                    file: None,
                    span: None,
                    from: Some(format!("std.{symbol_name}")),
                },
            },
        );

        let dfa = compile_terminal_dfa(symbol_name, std_term.pattern, &[])?;

        let terminal_uid = terminal_uid_seed("regex", None, Some(std_term.pattern), &[]);

        self.doc.lexicon.terminals.push(TerminalDef {
            id: entity_id.clone(),
            uid: Some(generate_uid(uid::UID_PREFIX_TERM, &terminal_uid)),
            name: Some(symbol_name.clone()),
            kind: "regex".to_string(),
            value: None,
            pattern: Some(std_term.pattern.to_string()),
            regex_dialect: Some("rust-regex-1".to_string()),
            flags: Vec::new(),
            priority: self.doc.lexicon.match_policy.regex_default_priority,
            skip: false,
            anonymous: false,
            trivia: false,
            dfa: Some(dfa),
            fingerprint: String::new(),
        });

        self.doc.imports.push(Import {
            source: format!("std.{symbol_name}"),
            resolved_as: Some(entity_id),
            kind: "symbol".to_string(),
            provider: Some(ImportProvider {
                package: "std".to_string(),
                version: "0.1".to_string(),
                symbol: symbol_name.clone(),
                fingerprint: String::new(),
            }),
            resolved_file: None,
            fingerprint: None,
        });

        Ok(())
    }

    fn process_file_include(&mut self, path: &str) -> Result<(), CanonicalizeError> {
        let include_path = self.root_file.parent().unwrap_or(Path::new("")).join(path);
        let source = std::fs::read_to_string(&include_path).map_err(|e| {
            CanonicalizeError::IncludeFileError {
                path: include_path.clone(),
                source: e,
            }
        })?;

        let mut parser = crate::parser::parser::Parser::new();
        let surface = parser
            .parse(&source)
            .map_err(|e| CanonicalizeError::IncludeParseError {
                path: include_path.clone(),
                source: e,
            })?;

        // Inline terminals and rules from the included file.
        // For MVP, directives and annotations from included files are ignored.
        self.process_terminals(&surface.terminals)?;
        self.collect_anonymous_literals(&surface.rules)?;
        self.process_rules(&surface.rules)?;

        self.doc.imports.push(Import {
            source: path.to_string(),
            resolved_as: None,
            kind: "file".to_string(),
            provider: None,
            resolved_file: Some(include_path.to_string_lossy().to_string()),
            fingerprint: Some(fingerprint_str(&source)),
        });

        Ok(())
    }

    fn process_terminals(
        &mut self,
        terminals: &[SurfaceTerminal],
    ) -> Result<(), CanonicalizeError> {
        let grammar_name = self.doc.grammar.name.clone();

        for terminal in terminals {
            let name = &terminal.name;
            if self.symbol_ids.contains_key(name) {
                return Err(CanonicalizeError::DuplicateDefinition {
                    kind: "terminal".to_string(),
                    name: name.clone(),
                });
            }
            if self.local_rules.contains(name) {
                return Err(CanonicalizeError::DuplicateDefinition {
                    kind: "symbol".to_string(),
                    name: name.clone(),
                });
            }

            let entity_id = terminal_id(&grammar_name, name);
            self.symbol_ids
                .insert(name.clone(), (entity_id.clone(), "terminal".to_string()));
            self.local_terminals.insert(name.clone());

            let (kind, pattern, value, flags, dfa) = match &terminal.expr.kind {
                SurfaceExprKind::RegexLiteral(text) => {
                    let (pattern, flags) = split_regex_literal(text);
                    let dfa = compile_terminal_dfa(name, &pattern, &flags)?;
                    (
                        "regex".to_string(),
                        Some(pattern.clone()),
                        None,
                        flags,
                        Some(dfa),
                    )
                }
                SurfaceExprKind::StringLiteral(text) => (
                    "literal".to_string(),
                    None,
                    Some(text.clone()),
                    Vec::new(),
                    None,
                ),
                _ => {
                    return Err(CanonicalizeError::InvalidDirectiveValue {
                        name: name.clone(),
                        message: "terminal definition must be a regex or string literal"
                            .to_string(),
                    });
                }
            };

            let priority = if kind == "literal" {
                self.doc.lexicon.match_policy.literal_default_priority
            } else {
                self.doc.lexicon.match_policy.regex_default_priority
            };

            self.doc.symbols.insert(
                entity_id.clone(),
                Symbol {
                    kind: "terminal".to_string(),
                    name: name.clone(),
                    origin: SymbolOrigin {
                        kind: "local".to_string(),
                        file: Some(self.root_file.to_string_lossy().to_string()),
                        span: Some(Span {
                            start_byte: terminal.span.start,
                            end_byte: terminal.span.end,
                        }),
                        from: None,
                    },
                },
            );

            self.doc.lexicon.terminals.push(TerminalDef {
                id: entity_id,
                uid: Some(generate_uid(
                    uid::UID_PREFIX_TERM,
                    &terminal_uid_seed(&kind, value.as_deref(), pattern.as_deref(), &flags),
                )),
                name: Some(name.clone()),
                kind,
                value,
                pattern,
                regex_dialect: Some("rust-regex-1".to_string()),
                flags,
                priority,
                skip: false,
                anonymous: false,
                trivia: false,
                dfa,
                fingerprint: String::new(),
            });
        }

        Ok(())
    }

    fn promote_inline_skips(&mut self) -> Result<(), CanonicalizeError> {
        let grammar_name = self.doc.grammar.name.clone();

        for (idx, pattern) in self.inline_skips.iter().cloned().enumerate() {
            let name = format!("_skip_{idx}");
            let entity_id = terminal_id(&grammar_name, &name);
            let dfa = compile_terminal_dfa(&name, &pattern, &[])?;

            self.doc.lexicon.terminals.push(TerminalDef {
                id: entity_id.clone(),
                uid: Some(generate_uid(
                    uid::UID_PREFIX_TERM,
                    &terminal_uid_seed("regex", None, Some(&pattern), &[]),
                )),
                name: Some(name.clone()),
                kind: "regex".to_string(),
                value: None,
                pattern: Some(pattern),
                regex_dialect: Some("rust-regex-1".to_string()),
                flags: Vec::new(),
                priority: self.doc.lexicon.match_policy.regex_default_priority,
                skip: true,
                anonymous: true,
                trivia: false,
                dfa: Some(dfa),
                fingerprint: String::new(),
            });

            self.doc.lexicon.skip.push(entity_id.clone());

            self.doc.symbols.insert(
                entity_id.clone(),
                Symbol {
                    kind: "terminal".to_string(),
                    name,
                    origin: SymbolOrigin {
                        kind: "generated".to_string(),
                        file: Some(self.root_file.to_string_lossy().to_string()),
                        span: None,
                        from: None,
                    },
                },
            );
        }

        Ok(())
    }

    fn collect_anonymous_literals(
        &mut self,
        rules: &[SurfaceRule],
    ) -> Result<(), CanonicalizeError> {
        let grammar_name = self.doc.grammar.name.clone();
        let mut literals = BTreeSet::new();

        for rule in rules {
            collect_literals(&rule.expr, &mut literals);
        }

        for value in literals {
            let suffix = literal_id_suffix(&value);
            let name = format!("_lit_{suffix}");
            let entity_id = terminal_id(&grammar_name, &name);

            self.anonymous_literals
                .insert(value.clone(), entity_id.clone());

            self.doc.lexicon.terminals.push(TerminalDef {
                id: entity_id.clone(),
                uid: Some(generate_uid(
                    uid::UID_PREFIX_TERM,
                    &terminal_uid_seed("literal", Some(&value), None, &[]),
                )),
                name: None,
                kind: "literal".to_string(),
                value: Some(value.clone()),
                pattern: None,
                regex_dialect: None,
                flags: Vec::new(),
                priority: self.doc.lexicon.match_policy.literal_default_priority,
                skip: false,
                anonymous: true,
                trivia: false,
                dfa: None,
                fingerprint: String::new(),
            });

            self.doc.symbols.insert(
                entity_id.clone(),
                Symbol {
                    kind: "terminal".to_string(),
                    name: format!("_lit_{suffix}"),
                    origin: SymbolOrigin {
                        kind: "generated".to_string(),
                        file: Some(self.root_file.to_string_lossy().to_string()),
                        span: None,
                        from: None,
                    },
                },
            );
        }

        Ok(())
    }

    fn process_rules(&mut self, rules: &[SurfaceRule]) -> Result<(), CanonicalizeError> {
        let grammar_name = self.doc.grammar.name.clone();

        // First pass: register rule names.
        for rule in rules {
            let name = &rule.name;
            if self.symbol_ids.contains_key(name) {
                return Err(CanonicalizeError::DuplicateDefinition {
                    kind: "rule".to_string(),
                    name: name.clone(),
                });
            }
            let entity_id = rule_id(&grammar_name, name);
            self.symbol_ids
                .insert(name.clone(), (entity_id, "rule".to_string()));
            self.local_rules.insert(name.clone());
        }

        // Validate @inline and @expect targets now that we know the local rules.
        for target in &self.pending_inlines {
            if !self.local_rules.contains(target) {
                return Err(CanonicalizeError::UndefinedSymbol {
                    name: target.clone(),
                });
            }
        }
        for target in self.pending_expects.keys() {
            if !self.local_rules.contains(target) {
                return Err(CanonicalizeError::UndefinedSymbol {
                    name: target.clone(),
                });
            }
        }
        self.doc.ast.inlined_rules = std::mem::take(&mut self.pending_inlines);

        // Validate @pratt targets now that we know the local rules.
        for target in &self.pending_pratt {
            if !self.local_rules.contains(target) {
                return Err(CanonicalizeError::UndefinedSymbol {
                    name: target.clone(),
                });
            }
        }
        self.doc.ast.pratt_rules = std::mem::take(&mut self.pending_pratt);

        // Validate @node and @field targets.
        for target in self.pending_nodes.keys() {
            if !self.local_rules.contains(target) {
                return Err(CanonicalizeError::UndefinedSymbol {
                    name: target.clone(),
                });
            }
        }
        for target in self.pending_fields.keys() {
            if !self.local_rules.contains(target) {
                return Err(CanonicalizeError::UndefinedSymbol {
                    name: target.clone(),
                });
            }
        }

        // Validate @trivia (terminals) and @list (rules)
        for target in &self.pending_trivia {
            if !self.local_terminals.contains(target) && !self.imported_terminals.contains(target) {
                return Err(CanonicalizeError::UndefinedSymbol {
                    name: target.clone(),
                });
            }
        }
        for target in self.pending_lists.keys() {
            if !self.local_rules.contains(target) {
                return Err(CanonicalizeError::UndefinedSymbol {
                    name: target.clone(),
                });
            }
        }

        // Second pass: normalize expressions.
        for rule in rules {
            let name = &rule.name;
            let entity_id = rule_id(&grammar_name, name);
            let expr = self.normalize_expr(&rule.expr, name, "root")?;

            self.doc.symbols.insert(
                entity_id.clone(),
                Symbol {
                    kind: "rule".to_string(),
                    name: name.clone(),
                    origin: SymbolOrigin {
                        kind: "local".to_string(),
                        file: Some(self.root_file.to_string_lossy().to_string()),
                        span: Some(Span {
                            start_byte: rule.span.start,
                            end_byte: rule.span.end,
                        }),
                        from: None,
                    },
                },
            );

            self.doc.syntax.rules.push(RuleDef {
                id: entity_id.clone(),
                uid: Some(generate_uid(
                    uid::UID_PREFIX_RULE,
                    &format!(
                        "rule:{}:pos{}",
                        self.doc.grammar.name,
                        self.doc.syntax.rules.len()
                    ),
                )),
                name: name.clone(),
                expr,
                annotations: std::mem::take(&mut self.pending_annotations),
                fingerprint: String::new(),
                expect_message: self.pending_expects.remove(name),
            });
        }

        // Pre-populate AST nodes from @node annotations (before labels collect; labels will merge).
        for (rule_name, node_name) in std::mem::take(&mut self.pending_nodes) {
            let rule_id = rule_id(&grammar_name, &rule_name);
            let ast_node_id = format!("ast:{}:{}", grammar_name, node_name);
            if !self.doc.ast.nodes.iter().any(|n| n.source_rule == rule_id) {
                self.doc.ast.nodes.push(AstNode {
                    id: ast_node_id,
                    name: node_name,
                    source_rule: rule_id,
                    fields: vec![],
                });
            }
            self.doc.ast.annotations_enabled = true;
        }

        Ok(())
    }

    fn normalize_expr(
        &mut self,
        expr: &SurfaceExpr,
        rule_name: &str,
        suffix: &str,
    ) -> Result<Expr, CanonicalizeError> {
        let id = self.next_expr_id(rule_name, suffix);

        let mut result = match &expr.kind {
            SurfaceExprKind::Empty => Ok(Expr::empty(id)),
            SurfaceExprKind::Terminal(text) => {
                if self.local_terminals.contains(text) || self.imported_terminals.contains(text) {
                    let entity_id = terminal_id(&self.doc.grammar.name, text);
                    Ok(Expr::terminal(id, entity_id))
                } else {
                    Err(CanonicalizeError::UndefinedSymbol { name: text.clone() })
                }
            }
            SurfaceExprKind::StringLiteral(text) => {
                if let Some(terminal_id) = self.anonymous_literals.get(text) {
                    Ok(Expr::terminal(id, terminal_id.clone()))
                } else {
                    Err(CanonicalizeError::UndefinedSymbol { name: text.clone() })
                }
            }
            SurfaceExprKind::RegexLiteral(text) => Err(CanonicalizeError::InvalidDirectiveValue {
                name: text.clone(),
                message: "regex literals are not allowed in rule bodies".to_string(),
            }),
            SurfaceExprKind::Rule(name) => {
                if !self.local_rules.contains(name) {
                    return Err(CanonicalizeError::UndefinedSymbol { name: name.clone() });
                }
                let entity_id = rule_id(&self.doc.grammar.name, name);
                Ok(Expr::rule(id, entity_id))
            }
            SurfaceExprKind::Sequence(items) => {
                let mut normalized = Vec::new();
                for (idx, item) in items.iter().enumerate() {
                    normalized.push(self.normalize_expr(
                        item,
                        rule_name,
                        &format!("{suffix}.seq{idx}"),
                    )?);
                }
                Ok(Expr::sequence(id, normalized))
            }
            SurfaceExprKind::Alternative(arms) => {
                let mut normalized = Vec::new();
                for (idx, arm) in arms.iter().enumerate() {
                    normalized.push(self.normalize_expr(
                        arm,
                        rule_name,
                        &format!("{suffix}.alt{idx}"),
                    )?);
                }
                Ok(Expr::alternative(id, normalized))
            }
            SurfaceExprKind::Repeat(body, min, max) => {
                let normalized_body =
                    self.normalize_expr(body, rule_name, &format!("{suffix}.body"))?;
                Ok(Expr::repeat(id, *min, *max, normalized_body))
            }
            SurfaceExprKind::Annotation(name, args, body) => {
                let normalized_body =
                    self.normalize_expr(body, rule_name, &format!("{suffix}.ann_body"))?;
                Ok(Expr::annotation(
                    id,
                    name.clone(),
                    args.clone(),
                    normalized_body,
                ))
            }
            SurfaceExprKind::Label(name, body) => {
                let normalized_body =
                    self.normalize_expr(body, rule_name, &format!("{suffix}.label_body"))?;
                Ok(Expr::annotation(
                    id,
                    "label",
                    vec![name.clone()],
                    normalized_body,
                ))
            }
            SurfaceExprKind::OpAnnotation(group, body) => {
                let normalized_body =
                    self.normalize_expr(body, rule_name, &format!("{suffix}.op_body"))?;
                // Resolve a display name to one stable group identity. Repeated
                // fixity names are legal, but cannot be referenced ambiguously.
                let args = if let Some(group_name) = group {
                    let matching: Vec<_> = self
                        .doc
                        .ast
                        .op_groups
                        .iter()
                        .filter(|candidate| candidate.name == *group_name)
                        .collect();
                    match matching.as_slice() {
                        [] => {
                            return Err(CanonicalizeError::InvalidDirectiveValue {
                                name: "op".to_string(),
                                message: format!(
                                    "operator group '{}' referenced by @op({}) is not declared in %op",
                                    group_name, group_name
                                ),
                            });
                        }
                        [resolved] => vec![resolved.id.clone()],
                        _ => {
                            return Err(CanonicalizeError::InvalidDirectiveValue {
                                name: "op".to_string(),
                                message: format!(
                                    "operator group name '{}' is ambiguous across {} declarations; use bare @op so token spelling selects the group",
                                    group_name,
                                    matching.len()
                                ),
                            });
                        }
                    }
                } else {
                    vec![]
                };
                Ok(Expr::annotation(id, "op", args, normalized_body))
            }
        }?;

        result.span = Some(Span {
            start_byte: expr.span.start,
            end_byte: expr.span.end,
        });
        // Assign a persistent UID derived from the structural expression ID.
        result.uid = Some(generate_uid(uid::UID_PREFIX_EXPR, &result.id));
        Ok(result)
    }

    fn next_expr_id(&mut self, rule_name: &str, suffix: &str) -> String {
        let key = format!("{rule_name}.{suffix}");
        let counter = self.expr_counter.entry(key.clone()).or_insert(0);
        *counter += 1;
        if *counter == 1 {
            expr_id(&self.doc.grammar.name, rule_name, suffix)
        } else {
            expr_id(
                &self.doc.grammar.name,
                rule_name,
                &format!("{suffix}_{counter}"),
            )
        }
    }

    fn resolve_start_rule(&mut self) -> Result<(), CanonicalizeError> {
        if let Some(start_id) = &self.doc.grammar.start_rule
            && !self
                .local_rules
                .contains(start_id.split('.').next_back().unwrap_or(start_id))
        {
            return Err(CanonicalizeError::UndefinedStartRule(start_id.clone()));
        }
        Ok(())
    }

    /// Walk each rule's normalized expression tree, find `annotation` nodes with
    /// `name: "label"`, and populate `AstField` entries in `doc.ast`.
    ///
    /// Cardinality is inferred from the labeled expression's shape:
    /// - `repeat` with `min == 0, max == None` → `many`
    /// - `repeat` with `min == 1, max == None` → `many`
    /// - `repeat` with `min == 0, max == Some(1)` → `optional`
    /// - otherwise → `one`
    ///
    /// If the same label name appears multiple times in a rule, the occurrences
    /// are merged into a single `many` field (option (a) semantics).
    fn collect_labels(&mut self) -> Result<(), CanonicalizeError> {
        let grammar_name = self.doc.grammar.name.clone();

        for rule in &self.doc.syntax.rules {
            let rule_id = rule.id.clone();
            let rule_name = rule.name.clone();

            // Collect all labels from this rule's expression tree.
            let mut labels: Vec<(String, String, LabelCardinality, String, Option<Span>)> =
                Vec::new();
            collect_labels_from_expr(&rule.expr, &mut labels, LabelCardinality::One);

            if labels.is_empty() {
                continue;
            }

            self.doc.ast.annotations_enabled = true;

            // Group labels by name.
            let mut by_name: BTreeMap<
                String,
                Vec<(String, LabelCardinality, String, Option<Span>)>,
            > = BTreeMap::new();
            for (name, expr_id, cardinality, element, span) in labels {
                by_name
                    .entry(name)
                    .or_default()
                    .push((expr_id, cardinality, element, span));
            }

            // Build AstNode and AstField entries.
            let ast_node_id = format!("ast:{}:{rule_name}Node", grammar_name);
            let mut fields = Vec::new();

            for (name, occurrences) in &by_name {
                let cardinality = if occurrences.len() > 1 {
                    LabelCardinality::Many
                } else {
                    occurrences[0].1
                };
                let element = occurrences[0].2.clone();
                let from: Vec<String> =
                    occurrences.iter().map(|(id, _, _, _)| id.clone()).collect();

                fields.push(AstField {
                    name: name.clone(),
                    kind: format_label_cardinality(cardinality),
                    element,
                    resolved_type: None,
                    span: occurrences[0].3.clone(),
                    from,
                });
            }

            // Check if an AstNode already exists for this rule (from @node).
            if let Some(existing) = self
                .doc
                .ast
                .nodes
                .iter_mut()
                .find(|n| n.source_rule == rule_id)
            {
                // Merge: @field wins for same-named fields, labels add new ones.
                let existing_names: BTreeSet<String> =
                    existing.fields.iter().map(|f| f.name.clone()).collect();
                for field in fields {
                    if !existing_names.contains(&field.name) {
                        existing.fields.push(field);
                    }
                }
            } else {
                self.doc.ast.nodes.push(AstNode {
                    id: ast_node_id,
                    name: format!("{rule_name}Node"),
                    source_rule: rule_id,
                    fields,
                });
            }
        }

        Ok(())
    }

    fn apply_field_annotations(&mut self) -> Result<(), CanonicalizeError> {
        let grammar_name = self.doc.grammar.name.clone();

        for (rule_name, field_decls) in std::mem::take(&mut self.pending_fields) {
            let rule_id = rule_id(&grammar_name, &rule_name);

            let node_idx = match self
                .doc
                .ast
                .nodes
                .iter()
                .position(|n| n.source_rule == rule_id)
            {
                Some(i) => i,
                None => {
                    // create default if @field declares fields without prior @node/labels
                    let node_name = format!("{}Node", rule_name);
                    let id = format!("ast:{}:{}", grammar_name, node_name);
                    self.doc.ast.nodes.push(AstNode {
                        id,
                        name: node_name,
                        source_rule: rule_id.clone(),
                        fields: vec![],
                    });
                    self.doc.ast.nodes.len() - 1
                }
            };

            let node = &mut self.doc.ast.nodes[node_idx];
            self.doc.ast.annotations_enabled = true;

            for decl in field_decls {
                let mut fname = String::new();
                let mut ffrom: Vec<String> = vec![];
                let mut fkind = None;
                let mut fcard = None;
                for (k, v) in decl {
                    match k.as_str() {
                        "name" => fname = v,
                        "from" => ffrom = vec![v],
                        "kind" => fkind = Some(v),
                        "cardinality" => fcard = Some(v),
                        "flatten" => { /* not yet in AstField; ignored for now */ }
                        _ => {}
                    }
                }
                if fname.is_empty() {
                    continue;
                }
                let kind = fcard.unwrap_or_else(|| "one".to_string());
                let element = fkind.unwrap_or_else(|| "node".to_string());
                let new_field = AstField {
                    name: fname.clone(),
                    kind,
                    element,
                    resolved_type: None,
                    span: None,
                    from: ffrom,
                };
                // @field wins over labels for same name
                node.fields.retain(|f| f.name != fname);
                node.fields.push(new_field);
            }
        }
        Ok(())
    }

    fn apply_trivia_annotations(&mut self) {
        for term in &mut self.doc.lexicon.terminals {
            if self
                .pending_trivia
                .contains(&term.name.clone().unwrap_or_default())
                || self
                    .pending_trivia
                    .contains(&term.id.split('.').last().unwrap_or("").to_string())
            {
                term.trivia = true;
            }
        }
        // also check by id suffix
        let trivia_ids: BTreeSet<_> = self.pending_trivia.iter().cloned().collect();
        for term in &mut self.doc.lexicon.terminals {
            if trivia_ids.contains(&term.id)
                || trivia_ids.contains(term.name.as_deref().unwrap_or(""))
            {
                term.trivia = true;
            }
        }
    }

    /// Build a combined DFA from all regex terminals.
    ///
    /// When there are two or more regex terminals, they are compiled into a
    /// single multi-pattern DFA. The combined DFA is stored in
    /// `doc.lexicon.combined_dfa` with a terminal index map so the lexer can
    /// resolve pattern indices back to terminal definitions.
    fn build_combined_dfa(&mut self) -> Result<(), CanonicalizeError> {
        let regex_terminals: Vec<(usize, &TerminalDef)> = self
            .doc
            .lexicon
            .terminals
            .iter()
            .enumerate()
            .filter(|(_, t)| t.kind == "regex" && t.pattern.is_some())
            .collect();

        if regex_terminals.len() < 2 {
            return Ok(());
        }

        let patterns: Vec<(String, Vec<String>)> = regex_terminals
            .iter()
            .map(|(_, t)| (t.pattern.clone().unwrap_or_default(), t.flags.clone()))
            .collect();

        let raw = compile_combined_dfa(&patterns).map_err(|source| {
            CanonicalizeError::RegexCompileError {
                name: "<combined>".to_string(),
                source: Box::new(source),
            }
        })?;

        let pattern_count = patterns.len() as u32;
        let combined = extract_combined_dfa(&raw, pattern_count);

        let terminal_map: Vec<u32> = regex_terminals.iter().map(|(idx, _)| *idx as u32).collect();

        self.doc.lexicon.combined_dfa = Some(combined);
        self.doc.lexicon.combined_dfa_terminal_map = terminal_map;

        Ok(())
    }

    fn apply_list_annotations(&mut self) {
        for (target, (sep, allow)) in std::mem::take(&mut self.pending_lists) {
            let rule_id = rule_id(&self.doc.grammar.name, &target);
            self.doc.ast.lists.push(AstList {
                target_rule: rule_id,
                separator: sep,
                allow_trailing: allow,
            });
            self.doc.ast.annotations_enabled = true;
        }
    }

    fn run_optimization_passes(&mut self) {
        run_to_fixpoint(&mut self.doc.syntax.rules, &self.doc.grammar.name);
    }
}

/// Valid single-letter regex flags supported by Ehwaz terminal regexes.
const VALID_REGEX_FLAGS: &[char] = &['i', 's', 'm', 'x', 'u'];

/// Split a regex literal token of the form `pattern` or `pattern/flags` into
/// its pattern and flag components.
///
/// The lexer stores the regex body followed by an optional `/flags` suffix.
/// Because the body itself may contain `/` characters (e.g. `//.*`), we use a
/// heuristic: the text is only split at the last `/` when the suffix consists
/// entirely of valid regex flags. Otherwise the whole text is treated as the
/// pattern.
fn split_regex_literal(text: &str) -> (String, Vec<String>) {
    if let Some(idx) = text.rfind('/') {
        let (pattern, flags_part) = text.split_at(idx);
        let flags_part = &flags_part[1..]; // skip the '/'
        if flags_part.is_empty() {
            // A trailing `/` with no flags is treated as part of the pattern.
            return (text.to_string(), Vec::new());
        }
        if flags_part.chars().all(|c| VALID_REGEX_FLAGS.contains(&c)) {
            let flag_chars: Vec<String> = flags_part.chars().map(|c| c.to_string()).collect();
            return (pattern.to_string(), flag_chars);
        }
    }
    (text.to_string(), Vec::new())
}

/// Build a stable seed string for terminal UID generation.
///
/// The seed is based on the terminal's semantic identity (kind, value, pattern, flags)
/// rather than its name, so UIDs survive renames.
fn terminal_uid_seed(
    kind: &str,
    value: Option<&str>,
    pattern: Option<&str>,
    flags: &[String],
) -> String {
    let flags_str = flags.join(",");
    format!(
        "{}:{}:{}:{}",
        kind,
        value.unwrap_or(""),
        pattern.unwrap_or(""),
        flags_str,
    )
}

/// Compile a regex terminal pattern and flags into a portable dense DFA.
fn compile_terminal_dfa(
    name: &str,
    pattern: &str,
    flags: &[String],
) -> Result<crate::canonical::ir::Dfa, CanonicalizeError> {
    let raw =
        compile_dfa(pattern, flags).map_err(|source| CanonicalizeError::RegexCompileError {
            name: name.to_string(),
            source: Box::new(source),
        })?;
    Ok(extract_dfa(&raw, pattern, flags))
}

fn collect_literals(expr: &SurfaceExpr, literals: &mut BTreeSet<String>) {
    match &expr.kind {
        SurfaceExprKind::StringLiteral(text) => {
            literals.insert(text.clone());
        }
        SurfaceExprKind::Sequence(items) | SurfaceExprKind::Alternative(items) => {
            for item in items {
                collect_literals(item, literals);
            }
        }
        SurfaceExprKind::Repeat(body, _, _) => {
            collect_literals(body, literals);
        }
        SurfaceExprKind::Annotation(_, _, body) => {
            collect_literals(body, literals);
        }
        SurfaceExprKind::Label(_, body) => {
            collect_literals(body, literals);
        }
        SurfaceExprKind::OpAnnotation(_, body) => {
            collect_literals(body, literals);
        }
        _ => {}
    }
}

fn to_pascal_case(s: &str) -> String {
    if s.is_empty() {
        return String::new();
    }

    // Split on underscores.
    let segments: Vec<&str> = s.split('_').collect();
    let mut result = String::new();

    for segment in segments {
        if segment.is_empty() {
            continue;
        }

        // Split segment on camelCase boundaries (uppercase letters).
        let mut words: Vec<String> = Vec::new();
        let mut current = String::new();

        for (idx, ch) in segment.char_indices() {
            if ch.is_ascii_uppercase() && idx > 0 {
                words.push(current);
                current = String::new();
            }
            current.push(ch);
        }
        if !current.is_empty() {
            words.push(current);
        }

        for word in words {
            let mut chars = word.chars();
            if let Some(first) = chars.next() {
                result.push(first.to_ascii_uppercase());
                for c in chars {
                    result.push(c.to_ascii_lowercase());
                }
            }
        }
    }

    result
}

fn literal_id_suffix(value: &str) -> String {
    // Map common punctuation to readable names.
    match value {
        "+" => "plus".to_string(),
        "-" => "minus".to_string(),
        "*" => "star".to_string(),
        "/" => "slash".to_string(),
        "%" => "percent".to_string(),
        "(" => "lparen".to_string(),
        ")" => "rparen".to_string(),
        "{" => "lbrace".to_string(),
        "}" => "rbrace".to_string(),
        "[" => "lbracket".to_string(),
        "]" => "rbracket".to_string(),
        "," => "comma".to_string(),
        "." => "dot".to_string(),
        ":" => "colon".to_string(),
        ";" => "semi".to_string(),
        "=" => "equals".to_string(),
        "|" => "pipe".to_string(),
        "true" => "true".to_string(),
        "false" => "false".to_string(),
        "null" => "null".to_string(),
        _ if value.chars().all(|c| c.is_ascii_alphanumeric() || c == '_') => value.to_string(),
        _ => {
            // Use a short hex hash for arbitrary strings.
            let hash = fingerprint_str(value);
            let short_hash = hash.strip_prefix("sha256:").unwrap_or(&hash);
            format!("x{}", &short_hash[..8])
        }
    }
}

/// Cardinality inferred from a labeled expression's shape.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum LabelCardinality {
    One,
    Optional,
    Many,
}

fn format_label_cardinality(c: LabelCardinality) -> String {
    match c {
        LabelCardinality::One => "one".to_string(),
        LabelCardinality::Optional => "optional".to_string(),
        LabelCardinality::Many => "many".to_string(),
    }
}

/// Walk a normalized expression tree and collect all `annotation` nodes with
/// `name: "label"`. For each label, record (label_name, expr_id, cardinality, element_type).
///
/// `context` tracks the cardinality imposed by ancestor `repeat` nodes.
fn collect_labels_from_expr(
    expr: &Expr,
    out: &mut Vec<(String, String, LabelCardinality, String, Option<Span>)>,
    context: LabelCardinality,
) {
    // Determine this node's contribution to cardinality from its own shape.
    let own_cardinality = if expr.kind == "repeat" {
        match (expr.min, expr.max) {
            (0, None) | (1, None) => LabelCardinality::Many,
            (0, Some(1)) => LabelCardinality::Optional,
            _ => LabelCardinality::One,
        }
    } else {
        LabelCardinality::One
    };

    // The effective cardinality is the max of the context and this node's own.
    let effective = max_label_cardinality(context, own_cardinality);

    if let Some(ann) = &expr.annotation
        && ann.name == "label"
    {
        if let Some(label_name) = ann.args.first() {
            let body = expr.body.as_deref();
            let element = infer_label_element(body);
            out.push((
                label_name.clone(),
                expr.id.clone(),
                effective,
                element,
                expr.span.clone(),
            ));
        }
    }

    // Recurse into children. For `repeat` bodies, the node's own cardinality
    // becomes the new context floor (combined with the existing context).
    let child_context = if expr.kind == "repeat" {
        effective
    } else {
        context
    };

    for item in &expr.items {
        collect_labels_from_expr(item, out, context);
    }
    for arm in &expr.arms {
        collect_labels_from_expr(arm, out, context);
    }
    if let Some(body) = &expr.body {
        collect_labels_from_expr(body, out, child_context);
    }
}

/// Combine two cardinalities, taking the broader one.
/// Many > Optional > One.
fn max_label_cardinality(a: LabelCardinality, b: LabelCardinality) -> LabelCardinality {
    match (a, b) {
        (LabelCardinality::Many, _) | (_, LabelCardinality::Many) => LabelCardinality::Many,
        (LabelCardinality::Optional, _) | (_, LabelCardinality::Optional) => {
            LabelCardinality::Optional
        }
        _ => LabelCardinality::One,
    }
}

/// Infer the element type from the labeled expression's body.
/// Returns the symbol name for rule/terminal refs, or the expression kind.
fn infer_label_element(body: Option<&Expr>) -> String {
    let Some(body) = body else {
        return "unknown".to_string();
    };

    // Unwrap annotation wrapper to get to the actual expression.
    let inner = if body.kind == "annotation" {
        body.body.as_deref().unwrap_or(body)
    } else {
        body
    };

    // Unwrap repeat to get the repeated element.
    let inner = if inner.kind == "repeat" {
        inner.body.as_deref().unwrap_or(inner)
    } else {
        inner
    };

    match inner.kind.as_str() {
        "rule" => inner
            .ref_id
            .clone()
            .unwrap_or_else(|| "unknown".to_string()),
        "terminal" => inner
            .ref_id
            .clone()
            .unwrap_or_else(|| "unknown".to_string()),
        "sequence" => "sequence".to_string(),
        "alternative" => "alternative".to_string(),
        _ => inner.kind.clone(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lexer::token::Span;
    use crate::parser::parser::Parser;
    use crate::parser::surface::{Expr as SurfaceExpr, ExprKind, GrammarFile, Rule};

    fn canonicalize(source: &str) -> Result<IrDocument, CanonicalizeError> {
        let surface = Parser::new().parse(source).unwrap();
        Canonicalizer::new("test.ehwaz", source).canonicalize(surface)
    }

    fn canonicalize_with_filename(
        filename: &str,
        source: &str,
    ) -> Result<IrDocument, CanonicalizeError> {
        let surface = Parser::new().parse(source).unwrap();
        Canonicalizer::new(filename, source).canonicalize(surface)
    }

    #[test]
    fn canonicalize_arith() {
        let source = r#"
%grammar Arith
%start expr
%skip WHITESPACE

@import std.NUMBER
@import std.WHITESPACE

expr   = term (("+" | "-") term)*
term   = factor (("*" | "/") factor)*
factor = NUMBER | "(" expr ")"
"#;
        let doc = canonicalize(source).unwrap();
        assert_eq!(doc.grammar.name, "Arith");
        assert_eq!(doc.syntax.rules.len(), 3);
        assert!(
            doc.lexicon
                .terminals
                .iter()
                .any(|t| t.name == Some("NUMBER".to_string()))
        );
        assert!(
            doc.lexicon
                .terminals
                .iter()
                .any(|t| t.anonymous && t.value == Some("+".to_string()))
        );
    }

    #[test]
    fn identical_literal_deduplicated_across_rules() {
        let source = r#"
            %grammar Dup
            %start a

            a = "x" b
            b = "x" c
            c = "x"
        "#;

        let doc = canonicalize(source).unwrap();

        // Exactly one anonymous terminal should be generated for "x".
        let x_terminals: Vec<_> = doc
            .lexicon
            .terminals
            .iter()
            .filter(|t| t.anonymous && t.value == Some("x".to_string()))
            .collect();
        assert_eq!(x_terminals.len(), 1);

        // Every reference to "x" in every rule body must share that terminal ID.
        let x_id = &x_terminals[0].id;
        for rule in &doc.syntax.rules {
            assert_all_terminal_refs_eq(&rule.expr, x_id);
        }
    }

    fn assert_all_terminal_refs_eq(expr: &Expr, expected: &str) {
        if expr.kind == "terminal" {
            assert_eq!(expr.ref_id.as_deref(), Some(expected));
        }
        for item in &expr.items {
            assert_all_terminal_refs_eq(item, expected);
        }
        for arm in &expr.arms {
            assert_all_terminal_refs_eq(arm, expected);
        }
        if let Some(body) = &expr.body {
            assert_all_terminal_refs_eq(body, expected);
        }
    }

    #[test]
    fn pass_c3_flattens_nested_sequences_in_rule_root() {
        let source = r#"
%grammar Flatten
%start expr

expr = (("a" "b") "c")
"#;
        let doc = canonicalize(source).unwrap();
        let expr_rule = doc
            .syntax
            .rules
            .iter()
            .find(|rule| rule.name == "expr")
            .expect("expr rule missing");

        assert_eq!(expr_rule.expr.kind, "sequence");
        assert_eq!(expr_rule.expr.items.len(), 3);
        assert!(
            expr_rule
                .expr
                .items
                .iter()
                .all(|item| item.kind != "sequence"),
            "C3 should flatten nested sequences at rule root"
        );
    }

    #[test]
    fn pass_c3_flattens_nested_sequences_in_descendants() {
        let source = r#"
%grammar FlattenNested
%start expr

expr = (("a" "b") "c") | "d"
"#;
        let doc = canonicalize(source).unwrap();
        let expr_rule = doc
            .syntax
            .rules
            .iter()
            .find(|rule| rule.name == "expr")
            .expect("expr rule missing");

        assert_eq!(expr_rule.expr.kind, "alternative");
        let first_arm = expr_rule
            .expr
            .arms
            .first()
            .expect("alternative should have first arm");

        assert_eq!(first_arm.kind, "sequence");
        assert_eq!(first_arm.items.len(), 3);
        assert!(
            first_arm.items.iter().all(|item| item.kind != "sequence"),
            "C3 should flatten nested sequences under alternatives"
        );
    }

    #[test]
    fn pass_c2_unwraps_singleton_alternative_at_rule_root() {
        let mut surface = GrammarFile::default();
        surface.rules.push(Rule {
            name: "entry".to_string(),
            expr: SurfaceExpr::alternative(
                vec![SurfaceExpr::rule("item", Span::new(0, 4))],
                Span::new(0, 4),
            ),
            span: Span::new(0, 4),
        });
        surface.rules.push(Rule {
            name: "item".to_string(),
            expr: SurfaceExpr::empty(Span::new(5, 5)),
            span: Span::new(5, 5),
        });

        let doc = Canonicalizer::new("test.ehwaz", "")
            .canonicalize(surface)
            .unwrap();
        let entry = doc
            .syntax
            .rules
            .iter()
            .find(|r| r.name == "entry")
            .expect("entry rule missing");

        assert_eq!(entry.expr.kind, "rule");
        assert_eq!(entry.expr.ref_id.as_deref(), Some("rule:Test.item"));
    }

    #[test]
    fn pass_c2_unwraps_singleton_alternative_in_descendants() {
        let mut surface = GrammarFile::default();
        surface.rules.push(Rule {
            name: "entry".to_string(),
            expr: SurfaceExpr::sequence(
                vec![
                    SurfaceExpr::string_literal("a", Span::new(0, 1)),
                    SurfaceExpr::alternative(
                        vec![SurfaceExpr::string_literal("b", Span::new(2, 3))],
                        Span::new(2, 3),
                    ),
                ],
                Span::new(0, 3),
            ),
            span: Span::new(0, 3),
        });

        let doc = Canonicalizer::new("test.ehwaz", "")
            .canonicalize(surface)
            .unwrap();
        let entry = doc
            .syntax
            .rules
            .iter()
            .find(|r| r.name == "entry")
            .expect("entry rule missing");

        assert_eq!(entry.expr.kind, "sequence");
        assert_eq!(entry.expr.items.len(), 2);
        assert!(
            entry
                .expr
                .items
                .iter()
                .all(|item| item.kind != "alternative"),
            "C2 should unwrap singleton alternatives nested under other nodes"
        );
    }

    #[test]
    fn grammar_name_from_filename() {
        let source = "expr = NUMBER; NUMBER = /[0-9]+/;";
        let surface = Parser::new().parse(source).unwrap();
        let doc = Canonicalizer::new("my_grammar.ehwaz", source)
            .canonicalize(surface)
            .unwrap();
        assert_eq!(doc.grammar.name, "MyGrammar");
    }

    #[test]
    fn library_grammar_has_no_start_rule() {
        let source = "%grammar Std; NUMBER = /[0-9]+/;";
        let doc = canonicalize(source).unwrap();
        assert!(doc.grammar.start_rule.is_none());
    }

    #[test]
    fn duplicate_definition_is_error() {
        let source = "expr = term; expr = factor;";
        let err = canonicalize(source).unwrap_err();
        assert!(matches!(err, CanonicalizeError::DuplicateDefinition { .. }));
    }

    #[test]
    fn regex_terminal_preserves_flags_and_compiles_dfa() {
        let source = "%grammar Flags; %start expr; expr = SELECT; SELECT = /select/i;";
        let doc = canonicalize(source).unwrap();

        let select = doc
            .lexicon
            .terminals
            .iter()
            .find(|t| t.name == Some("SELECT".to_string()))
            .expect("SELECT terminal missing");

        assert_eq!(select.kind, "regex");
        assert_eq!(select.pattern.as_deref(), Some("select"));
        assert_eq!(select.flags, vec!["i"]);
        assert!(
            select.dfa.is_some(),
            "regex terminal must have a compiled DFA"
        );
    }

    #[test]
    fn regex_with_unsupported_word_boundary_is_rejected() {
        let source = "%grammar Bad; %start expr; expr = WORD; WORD = /\\bword\\b/;";
        let err = canonicalize(source).unwrap_err();
        assert!(
            format!("{err}").contains("word boundaries"),
            "expected word boundary error, got: {err}"
        );
    }

    #[test]
    fn annotation_expression_is_preserved_as_no_op_node() {
        let mut surface = GrammarFile::default();
        let body = SurfaceExpr::rule("item", Span::new(0, 4));
        surface.rules.push(Rule {
            name: "entry".to_string(),
            expr: SurfaceExpr::new(
                ExprKind::Annotation("node".to_string(), vec!["A".to_string()], Box::new(body)),
                Span::new(0, 4),
            ),
            span: Span::new(0, 4),
        });
        surface.rules.push(Rule {
            name: "item".to_string(),
            expr: SurfaceExpr::empty(Span::new(5, 5)),
            span: Span::new(5, 5),
        });

        let doc = Canonicalizer::new("test.ehwaz", "")
            .canonicalize(surface)
            .unwrap();
        let entry = doc
            .syntax
            .rules
            .iter()
            .find(|r| r.name == "entry")
            .expect("entry rule missing");

        assert_eq!(entry.expr.kind, "annotation");
        assert_eq!(
            entry
                .expr
                .annotation
                .as_ref()
                .expect("annotation payload missing")
                .name,
            "node"
        );
        assert_eq!(
            entry
                .expr
                .body
                .as_ref()
                .expect("annotation body missing")
                .kind,
            "rule"
        );
    }

    #[test]
    fn label_produces_ast_field_with_one_cardinality() {
        let source = r#"
%grammar Label
%start expr

@import std.NUMBER
@import std.WHITESPACE

expr = left:term (op:("+" | "-") right:term)*
term = NUMBER
"#;
        let doc = canonicalize(source).unwrap();

        // Labels should enable AST annotations.
        assert!(doc.ast.annotations_enabled);

        // Should have one AstNode for expr.
        assert_eq!(doc.ast.nodes.len(), 1);
        let expr_node = &doc.ast.nodes[0];
        assert_eq!(expr_node.name, "exprNode");

        // Should have fields: left (one), op (many), right (many).
        let fields: BTreeMap<&str, &AstField> = expr_node
            .fields
            .iter()
            .map(|f| (f.name.as_str(), f))
            .collect();

        let left = fields.get("left").expect("left field missing");
        assert_eq!(left.kind, "one");
        assert!(!left.from.is_empty(), "left should have from expr IDs");

        let op = fields.get("op").expect("op field missing");
        assert_eq!(op.kind, "many");
        assert!(!op.from.is_empty(), "op should have from expr IDs");

        let right = fields.get("right").expect("right field missing");
        assert_eq!(right.kind, "many");
        assert!(!right.from.is_empty(), "right should have from expr IDs");
    }

    #[test]
    fn label_optional_cardinality_from_question_mark() {
        let source = r#"
%grammar Opt
%start stmt

@import std.IDENT
@import std.WHITESPACE

stmt = "if" cond:expr ("else" else_branch:stmt)?
expr = IDENT
"#;
        let doc = canonicalize(source).unwrap();

        assert!(doc.ast.annotations_enabled);
        let stmt_node = doc
            .ast
            .nodes
            .iter()
            .find(|n| n.source_rule.contains("stmt"))
            .expect("stmt node missing");

        let fields: BTreeMap<&str, &AstField> = stmt_node
            .fields
            .iter()
            .map(|f| (f.name.as_str(), f))
            .collect();

        let cond = fields.get("cond").expect("cond field missing");
        assert_eq!(cond.kind, "one");

        let else_branch = fields
            .get("else_branch")
            .expect("else_branch field missing");
        assert_eq!(else_branch.kind, "optional");
    }

    #[test]
    fn label_repeated_name_merges_into_many() {
        let source = r#"
%grammar ManyLabels
%start params

@import std.IDENT
@import std.WHITESPACE

params = item:param ("," item:param)*
param = IDENT
"#;
        let doc = canonicalize(source).unwrap();

        assert!(doc.ast.annotations_enabled);
        let params_node = doc
            .ast
            .nodes
            .iter()
            .find(|n| n.source_rule.contains("params"))
            .expect("params node missing");

        let item = params_node
            .fields
            .iter()
            .find(|f| f.name == "item")
            .expect("item field missing");
        assert_eq!(item.kind, "many");
        // Two occurrences should produce two from IDs.
        assert_eq!(item.from.len(), 2);
    }
    #[test]
    fn op_directive_stores_groups_in_ast() {
        let source = r#"
%grammar Ops
%start expr
%skip WHITESPACE

@import std.NUMBER
@import std.WHITESPACE

%op {
  infix {
    "+": Add,
    "-": Sub,
  }
  prefix {
    "!": Not,
  }
}
expr = term (("+" | "-") term)*
term = NUMBER
"#;
        let doc = canonicalize(source).unwrap();
        assert_eq!(doc.ast.op_groups.len(), 2);

        let infix = &doc.ast.op_groups[0];
        assert_eq!(infix.name, "infix");
        assert_eq!(infix.mappings.len(), 2);
        assert_eq!(
            infix.mappings.get("+").map(|m| m.op_name.as_str()),
            Some("Add")
        );
        assert_eq!(
            infix.mappings.get("-").map(|m| m.op_name.as_str()),
            Some("Sub")
        );

        let prefix = &doc.ast.op_groups[1];
        assert_eq!(prefix.name, "prefix");
        assert_eq!(prefix.mappings.len(), 1);
        assert_eq!(
            prefix.mappings.get("!").map(|m| m.op_name.as_str()),
            Some("Not")
        );
    }

    #[test]
    fn op_directive_allows_duplicate_group_name() {
        // Multiple groups with the same name (e.g. multiple "infix" groups at
        // different precedence levels) are valid for Pratt parsing.
        let source = r#"
%grammar Ops
%start expr
%skip WHITESPACE

@import std.NUMBER
@import std.WHITESPACE

%op {
  infix(1) { "+": Add }
  infix(2) { "-": Sub }
}
expr = term (("+" | "-") term)*
term = NUMBER
"#;
        let doc = canonicalize(source).unwrap();
        assert_eq!(doc.ast.op_groups.len(), 2);
        assert_eq!(doc.ast.op_groups[0].binding_power, 1);
        assert_eq!(doc.ast.op_groups[1].binding_power, 2);
        assert_eq!(doc.ast.op_groups[0].id, "op-group:Ops.infix.1");
        assert_eq!(doc.ast.op_groups[1].id, "op-group:Ops.infix.2");
    }

    #[test]
    fn op_directive_duplicate_spelling_in_group_is_error() {
        let source = r#"
%grammar Ops
%start expr
%op {
  infix {
    "+": Add,
    "+": Plus,
  }
}
expr = term (("+" | "-") term)*
term = NUMBER
"#;
        let err = canonicalize(source).unwrap_err();
        let msg = format!("{err}");
        assert!(msg.contains("duplicate token spelling"));
        assert!(msg.contains("+"));
    }

    #[test]
    fn op_annotation_with_unknown_group_is_error() {
        let source = r#"
%grammar Ops
%start expr
%skip WHITESPACE

@import std.NUMBER
@import std.WHITESPACE

%op { infix { "+": Add } }
expr = term ("+"@op(nonexistent) term)*
term = NUMBER
"#;
        let err = canonicalize(source).unwrap_err();
        let msg = format!("{err}");
        assert!(msg.contains("operator group"));
        assert!(msg.contains("nonexistent"));
    }

    #[test]
    fn op_annotation_bare_encodes_as_annotation_expr() {
        let source = r#"
%grammar Ops
%start expr
%skip WHITESPACE

@import std.NUMBER
@import std.WHITESPACE

%op { infix { "+": Add } }
expr = term ("+"@op term)*
term = NUMBER
"#;
        let doc = canonicalize(source).unwrap();
        // The @op annotation should be preserved as an annotation expr node.
        let expr_rule = doc
            .syntax
            .rules
            .iter()
            .find(|r| r.name == "expr")
            .expect("expr rule missing");

        // Walk the expression tree to find the annotation node.
        fn find_op_annotation(expr: &Expr) -> bool {
            if let Some(ann) = &expr.annotation {
                if ann.name == "op" {
                    return true;
                }
            }
            for item in &expr.items {
                if find_op_annotation(item) {
                    return true;
                }
            }
            for arm in &expr.arms {
                if find_op_annotation(arm) {
                    return true;
                }
            }
            if let Some(body) = &expr.body {
                if find_op_annotation(body) {
                    return true;
                }
            }
            false
        }
        assert!(find_op_annotation(&expr_rule.expr));
    }

    #[test]
    fn op_annotation_with_group_encodes_stable_group_id_in_args() {
        let source = r#"
%grammar Ops
%start expr
%skip WHITESPACE

@import std.NUMBER
@import std.WHITESPACE

%op { infix { "+": Add } }
expr = term ("+"@op(infix) term)*
term = NUMBER
"#;
        let doc = canonicalize(source).unwrap();
        let expr_rule = doc
            .syntax
            .rules
            .iter()
            .find(|r| r.name == "expr")
            .expect("expr rule missing");

        // Find the annotation node and check its args.
        fn find_op_args(expr: &Expr) -> Option<Vec<String>> {
            if let Some(ann) = &expr.annotation {
                if ann.name == "op" {
                    return Some(ann.args.clone());
                }
            }
            for item in &expr.items {
                if let Some(args) = find_op_args(item) {
                    return Some(args);
                }
            }
            for arm in &expr.arms {
                if let Some(args) = find_op_args(arm) {
                    return Some(args);
                }
            }
            if let Some(body) = &expr.body {
                if let Some(args) = find_op_args(body) {
                    return Some(args);
                }
            }
            None
        }
        let args = find_op_args(&expr_rule.expr).expect("op annotation not found");
        assert_eq!(args, vec!["op-group:Ops.infix.1"]);
    }

    #[test]
    fn type_directive_with_k_sets_requested_k_and_disables_auto_k() {
        let source = r#"
%grammar Test
%type LL(3)
%start expr
expr = NUMBER
NUMBER = /[0-9]+/
"#;
        let doc = canonicalize(source).unwrap();
        let pt = &doc.grammar.parser_type;
        assert_eq!(pt.family, crate::canonical::ir::ParserFamily::Ll);
        assert_eq!(pt.requested_k, Some(3));
        assert!(!pt.auto_k);
    }

    #[test]
    fn type_directive_without_k_keeps_auto_k() {
        let source = r#"
%grammar Test
%type LL
%start expr
expr = NUMBER
NUMBER = /[0-9]+/
"#;
        let doc = canonicalize(source).unwrap();
        let pt = &doc.grammar.parser_type;
        assert_eq!(pt.family, crate::canonical::ir::ParserFamily::Ll);
        assert_eq!(pt.requested_k, None);
        assert!(pt.auto_k);
    }

    #[test]
    fn version_directive_sets_grammar_and_versions() {
        let source = r#"
%grammar Test
%version 5
%start expr
expr = NUMBER
NUMBER = /[0-9]+/
"#;
        let doc = canonicalize(source).unwrap();
        assert_eq!(doc.grammar.version, 5);
        assert_eq!(doc.versions.grammar_version, 5);
    }

    #[test]
    fn version_directive_defaults_to_1_when_omitted() {
        let source = r#"
%grammar Test
%start expr
expr = NUMBER
NUMBER = /[0-9]+/
"#;
        let doc = canonicalize(source).unwrap();
        assert_eq!(doc.grammar.version, 1);
        assert_eq!(doc.versions.grammar_version, 1);
    }

    #[test]
    fn version_directive_zero_is_error() {
        let source = r#"
%grammar Test
%version 0
%start expr
expr = NUMBER
NUMBER = /[0-9]+/
"#;
        let err = canonicalize(source).unwrap_err();
        let msg = format!("{err}");
        assert!(msg.contains("version must be a positive integer"));
    }

    #[test]
    fn since_annotation_stored_on_rule() {
        let source = r#"
%grammar Test
%start expr

@since(2)
expr = NUMBER

NUMBER = /[0-9]+/
"#;
        let doc = canonicalize(source).unwrap();
        let expr_rule = doc
            .syntax
            .rules
            .iter()
            .find(|r| r.name == "expr")
            .expect("expr rule missing");
        assert_eq!(expr_rule.annotations, vec!["since:2"]);
    }

    #[test]
    fn deprecated_annotation_stored_on_rule() {
        let source = r#"
%grammar Test
%start expr

@deprecated(3)
old_rule = NUMBER

expr = old_rule
NUMBER = /[0-9]+/
"#;
        let doc = canonicalize(source).unwrap();
        let old_rule = doc
            .syntax
            .rules
            .iter()
            .find(|r| r.name == "old_rule")
            .expect("old_rule missing");
        assert_eq!(old_rule.annotations, vec!["deprecated:3"]);
    }

    #[test]
    fn since_and_deprecated_on_same_rule() {
        let source = r#"
%grammar Test
%start expr

@since(1)
@deprecated(5)
expr = NUMBER

NUMBER = /[0-9]+/
"#;
        let doc = canonicalize(source).unwrap();
        let expr_rule = doc
            .syntax
            .rules
            .iter()
            .find(|r| r.name == "expr")
            .expect("expr rule missing");
        assert_eq!(expr_rule.annotations, vec!["since:1", "deprecated:5"]);
    }

    #[test]
    fn annotations_do_not_leak_to_next_rule() {
        let source = r#"
%grammar Test
%start a

@since(2)
a = "x"
b = "y"
"#;
        let doc = canonicalize(source).unwrap();
        let a_rule = doc
            .syntax
            .rules
            .iter()
            .find(|r| r.name == "a")
            .expect("a rule missing");
        let b_rule = doc
            .syntax
            .rules
            .iter()
            .find(|r| r.name == "b")
            .expect("b rule missing");
        assert_eq!(a_rule.annotations, vec!["since:2"]);
        assert!(b_rule.annotations.is_empty());
    }

    #[test]
    fn inline_annotation_stored_in_ast() {
        let source = r#"
%grammar Test
%start expr

@inline helper
expr = helper "+" NUMBER
helper = NUMBER

NUMBER = /[0-9]+/
"#;
        let doc = canonicalize(source).unwrap();
        assert!(doc.ast.inlined_rules.contains("helper"));
        assert!(!doc.ast.inlined_rules.contains("expr"));

        let helper_rule = doc
            .syntax
            .rules
            .iter()
            .find(|r| r.name == "helper")
            .expect("helper rule missing");
        // @inline does not go into rule annotations vec (it's structural)
        assert!(helper_rule.annotations.is_empty());
    }

    #[test]
    fn expect_annotation_stored_on_rule() {
        let source = r#"
%grammar Test
%start stmt

@expect stmt "a statement was expected here"
stmt = expr

expr = NUMBER

NUMBER = /[0-9]+/
"#;
        let doc = canonicalize(source).unwrap();
        let stmt_rule = doc
            .syntax
            .rules
            .iter()
            .find(|r| r.name == "stmt")
            .expect("stmt rule missing");
        assert_eq!(
            stmt_rule.expect_message.as_deref(),
            Some("a statement was expected here")
        );

        let expr_rule = doc
            .syntax
            .rules
            .iter()
            .find(|r| r.name == "expr")
            .expect("expr rule missing");
        assert!(expr_rule.expect_message.is_none());
    }

    #[test]
    fn expect_on_undefined_rule_is_error() {
        let source = r#"
%grammar Test
%start expr

@expect missing "foo"
expr = NUMBER

NUMBER = /[0-9]+/
"#;
        let err = canonicalize(source).unwrap_err();
        match err {
            CanonicalizeError::UndefinedSymbol { name } => assert_eq!(name, "missing"),
            _ => panic!("expected UndefinedSymbol, got {err:?}"),
        }
    }

    #[test]
    fn node_annotation_sets_ast_node_name() {
        let source = r#"
%grammar Test
%start expr

@node expr MyExpr
expr = NUMBER

NUMBER = /[0-9]+/
"#;
        let doc = canonicalize(source).unwrap();
        assert!(doc.ast.annotations_enabled);
        assert_eq!(doc.ast.nodes.len(), 1);
        let n = &doc.ast.nodes[0];
        assert_eq!(n.name, "MyExpr");
        assert_eq!(n.source_rule, "rule:Test.expr");
    }

    #[test]
    fn field_annotation_populates_and_overrides_fields() {
        let source = r#"
    %grammar Test
    %start s

    s = x y
    x = NUMBER
    y = NUMBER

    @field s { name: first, from: x[0] }
    @field s { name: second, from: y[0], cardinality: one }

    NUMBER = /[0-9]+/
    "#;
        let doc = canonicalize(source).unwrap();
        assert!(doc.ast.annotations_enabled);
        let node = doc
            .ast
            .nodes
            .iter()
            .find(|n| n.source_rule == "rule:Test.s")
            .expect("s node");
        assert_eq!(node.fields.len(), 2);
        let first = node.fields.iter().find(|f| f.name == "first").unwrap();
        assert_eq!(first.from, vec!["x[0]".to_string()]);
        let second = node.fields.iter().find(|f| f.name == "second").unwrap();
        assert_eq!(second.kind, "one");
    }

    #[test]
    fn package_directive_sets_package_name() {
        let source = r#"
    %grammar Test
    %package com.example.test
    %start expr
    expr = NUMBER
    NUMBER = /[0-9]+/
    "#;
        let doc = canonicalize(source).unwrap();
        assert_eq!(
            doc.grammar.package_name.as_deref(),
            Some("com.example.test")
        );
    }

    #[test]
    fn trivia_annotation_marks_terminal_as_trivia() {
        let source = r#"
    %grammar Test
    %start expr

    @trivia COMMENT
    COMMENT = /\/\/.*/
    expr = NUMBER
    NUMBER = /[0-9]+/
    "#;
        let doc = canonicalize(source).unwrap();
        let comment = doc
            .lexicon
            .terminals
            .iter()
            .find(|t| t.name == Some("COMMENT".to_string()))
            .expect("COMMENT terminal");
        assert!(comment.trivia);
    }

    #[test]
    fn list_annotation_stored_in_ast() {
        let source = r#"
    %grammar Test
    %start items

    @list items { separator: ",", allowTrailing: true }
    items = item ("," item)*
    item = NUMBER
    NUMBER = /[0-9]+/
    "#;
        let doc = canonicalize(source).unwrap();
        assert!(doc.ast.annotations_enabled);
        assert_eq!(doc.ast.lists.len(), 1);
        let list = &doc.ast.lists[0];
        assert_eq!(list.target_rule, "rule:Test.items");
        assert_eq!(list.separator, ",");
        assert!(list.allow_trailing);
    }

    #[test]
    fn field_annotation_creates_node_when_none_exists() {
        let source = r#"
    %grammar Test
    %start s

    s = NUMBER

    @field s { name: value, from: NUMBER }

    NUMBER = /[0-9]+/
    "#;
        let doc = canonicalize(source).unwrap();
        let node = doc
            .ast
            .nodes
            .iter()
            .find(|n| n.source_rule == "rule:Test.s")
            .expect("s node");
        assert_eq!(node.fields.len(), 1);
        assert_eq!(node.fields[0].name, "value");
    }

    #[test]
    fn label_with_inconsistent_element_types_is_deferred_to_analysis() {
        let source = r#"
        %grammar Test
        %start expr

        @import std.IDENT
        @import std.NUMBER
        @import std.WHITESPACE

        expr = x:NUMBER x:IDENT
        "#;
        let doc = canonicalize(source).unwrap();
        let analyzed = crate::analyze::analyzer::Analyzer::new().analyze(doc);
        assert!(analyzed.analysis.diagnostics.iter().any(|diagnostic| {
            diagnostic.kind == "unsupported_ast_shape"
                && diagnostic.message.contains("inconsistent element types")
                && diagnostic.span.is_some()
        }));
    }

    #[test]
    fn inline_on_undefined_rule_is_error() {
        let source = r#"
    %grammar Test
    %start expr

    @inline missing
    expr = NUMBER
    NUMBER = /[0-9]+/
    "#;
        let err = canonicalize(source).unwrap_err();
        match err {
            CanonicalizeError::UndefinedSymbol { name } => assert_eq!(name, "missing"),
            _ => panic!("expected UndefinedSymbol, got {err:?}"),
        }
    }

    #[test]
    fn node_on_undefined_rule_is_error() {
        let source = r#"
    %grammar Test
    %start expr

    @node missing MyNode
    expr = NUMBER
    NUMBER = /[0-9]+/
    "#;
        let err = canonicalize(source).unwrap_err();
        match err {
            CanonicalizeError::UndefinedSymbol { name } => assert_eq!(name, "missing"),
            _ => panic!("expected UndefinedSymbol, got {err:?}"),
        }
    }

    #[test]
    fn field_on_undefined_rule_is_error() {
        let source = r#"
    %grammar Test
    %start expr

    @field missing { name: foo }
    expr = NUMBER
    NUMBER = /[0-9]+/
    "#;
        let err = canonicalize(source).unwrap_err();
        match err {
            CanonicalizeError::UndefinedSymbol { name } => assert_eq!(name, "missing"),
            _ => panic!("expected UndefinedSymbol, got {err:?}"),
        }
    }

    #[test]
    fn list_on_undefined_rule_is_error() {
        let source = r#"
    %grammar Test
    %start expr

    @list missing { separator: "," }
    expr = NUMBER
    NUMBER = /[0-9]+/
    "#;
        let err = canonicalize(source).unwrap_err();
        match err {
            CanonicalizeError::UndefinedSymbol { name } => assert_eq!(name, "missing"),
            _ => panic!("expected UndefinedSymbol, got {err:?}"),
        }
    }

    #[test]
    fn trivia_on_undefined_terminal_is_error() {
        let source = r#"
    %grammar Test
    %start expr

    @trivia MISSING
    expr = NUMBER
    NUMBER = /[0-9]+/
    "#;
        let err = canonicalize(source).unwrap_err();
        match err {
            CanonicalizeError::UndefinedSymbol { name } => assert_eq!(name, "MISSING"),
            _ => panic!("expected UndefinedSymbol, got {err:?}"),
        }
    }

    #[test]
    fn undefined_start_rule_is_error() {
        let source = r#"
    %grammar Test
    %start nonexistent
    expr = NUMBER
    NUMBER = /[0-9]+/
    "#;
        let err = canonicalize(source).unwrap_err();
        match err {
            CanonicalizeError::UndefinedStartRule(name) => {
                assert!(name.contains("nonexistent"));
            }
            _ => panic!("expected UndefinedStartRule, got {err:?}"),
        }
    }

    #[test]
    fn undefined_terminal_in_rule_body_is_error() {
        let source = r#"
    %grammar Test
    %start expr
    expr = UNDEFINED
    "#;
        let err = canonicalize(source).unwrap_err();
        match err {
            CanonicalizeError::UndefinedSymbol { name } => assert_eq!(name, "UNDEFINED"),
            _ => panic!("expected UndefinedSymbol, got {err:?}"),
        }
    }

    #[test]
    fn undefined_rule_in_rule_body_is_error() {
        let source = r#"
    %grammar Test
    %start expr
    expr = missing
    "#;
        let err = canonicalize(source).unwrap_err();
        match err {
            CanonicalizeError::UndefinedSymbol { name } => assert_eq!(name, "missing"),
            _ => panic!("expected UndefinedSymbol, got {err:?}"),
        }
    }

    #[test]
    fn regex_literal_in_rule_body_is_error() {
        let source = r#"
    %grammar Test
    %start expr
    expr = /[0-9]+/
    "#;
        let err = canonicalize(source).unwrap_err();
        let msg = format!("{err}");
        assert!(msg.contains("regex literals are not allowed in rule bodies"));
    }

    #[test]
    fn duplicate_terminal_definition_is_error() {
        let source = r#"
    %grammar Test
    %start expr
    NUMBER = /[0-9]+/
    NUMBER = /[a-z]+/
    expr = NUMBER
    "#;
        let err = canonicalize(source).unwrap_err();
        match err {
            CanonicalizeError::DuplicateDefinition { kind, name } => {
                assert_eq!(kind, "terminal");
                assert_eq!(name, "NUMBER");
            }
            _ => panic!("expected DuplicateDefinition, got {err:?}"),
        }
    }

    #[test]
    fn terminal_with_rule_body_is_error() {
        let source = r#"
    %grammar Test
    %start expr
    NUMBER = expr
    expr = NUMBER
    "#;
        let err = canonicalize(source).unwrap_err();
        let msg = format!("{err}");
        assert!(msg.contains("terminal definition must be a regex or string literal"));
    }

    #[test]
    fn unknown_std_import_is_error() {
        let source = r#"
    %grammar Test
    %start expr
    @import std.UNKNOWN
    expr = NUMBER
    "#;
        let err = canonicalize(source).unwrap_err();
        match err {
            CanonicalizeError::UnknownStdImport(name) => assert_eq!(name, "UNKNOWN"),
            _ => panic!("expected UnknownStdImport, got {err:?}"),
        }
    }

    #[test]
    fn std_import_with_wrong_parts_is_error() {
        let source = r#"
    %grammar Test
    %start expr
    @import foo.bar.baz
    expr = NUMBER
    "#;
        let err = canonicalize(source).unwrap_err();
        let msg = format!("{err}");
        assert!(msg.contains("imported symbol"));
    }

    #[test]
    fn duplicate_std_import_is_error() {
        let source = r#"
    %grammar Test
    %start expr
    @import std.NUMBER
    @import std.NUMBER
    expr = NUMBER
    "#;
        let err = canonicalize(source).unwrap_err();
        match err {
            CanonicalizeError::DuplicateDefinition { kind, name } => {
                assert_eq!(kind, "terminal");
                assert_eq!(name, "NUMBER");
            }
            _ => panic!("expected DuplicateDefinition, got {err:?}"),
        }
    }

    #[test]
    fn unsupported_type_family_is_error() {
        let source = r#"
    %grammar Test
    %type LR
    %start expr
    expr = NUMBER
    NUMBER = /[0-9]+/
    "#;
        let err = canonicalize(source).unwrap_err();
        let msg = format!("{err}");
        assert!(msg.contains("unsupported parser family 'LR'"));
        assert!(msg.contains("expected 'LL' or 'LALR'"));
    }

    #[test]
    fn lalr_type_directive_is_accepted() {
        let source = r#"
    %grammar Test
    %type LALR
    %start expr
    expr = NUMBER
    NUMBER = /[0-9]+/
    "#;
        let doc = canonicalize(source).unwrap();
        assert_eq!(
            doc.grammar.parser_type.family,
            crate::canonical::ir::ParserFamily::Lalr
        );
        // `k` omitted => auto_k stays true, requested_k stays None.
        assert!(doc.grammar.parser_type.auto_k);
        assert!(doc.grammar.parser_type.requested_k.is_none());
    }

    #[test]
    fn lalr_type_directive_with_explicit_k1_is_accepted() {
        let source = r#"
    %grammar Test
    %type LALR(1)
    %start expr
    expr = NUMBER
    NUMBER = /[0-9]+/
    "#;
        let doc = canonicalize(source).unwrap();
        assert_eq!(
            doc.grammar.parser_type.family,
            crate::canonical::ir::ParserFamily::Lalr
        );
        assert_eq!(doc.grammar.parser_type.requested_k, Some(1));
        assert!(!doc.grammar.parser_type.auto_k);
    }

    #[test]
    fn lalr_type_directive_with_k_gt_1_is_rejected() {
        let source = r#"
    %grammar Test
    %type LALR(2)
    %start expr
    expr = NUMBER
    NUMBER = /[0-9]+/
    "#;
        let err = canonicalize(source).unwrap_err();
        let msg = format!("{err}");
        assert!(msg.contains("LALR is 1-token lookahead"));
        assert!(msg.contains("LALR(2)"));
    }

    #[test]
    fn unknown_directive_is_error() {
        // The parser rejects unknown directives at parse time, so we need to
        // construct a surface AST directly to test the canonicalizer's handling.
        let mut surface = GrammarFile::default();
        surface.directives.push(crate::parser::surface::Directive {
            name: "unknown_directive".to_string(),
            value: crate::parser::surface::DirectiveValue::Ident("value".to_string()),
            span: Span::new(0, 30),
        });
        surface.rules.push(Rule {
            name: "expr".to_string(),
            expr: SurfaceExpr::terminal("NUMBER", Span::new(30, 36)),
            span: Span::new(30, 50),
        });
        surface.terminals.push(crate::parser::surface::Terminal {
            name: "NUMBER".to_string(),
            expr: SurfaceExpr::regex_literal("[0-9]+", Span::new(50, 60)),
            span: Span::new(50, 60),
        });

        let doc = Canonicalizer::new("test.ehwaz", "")
            .canonicalize(surface)
            .unwrap_err();
        match doc {
            CanonicalizeError::UnknownDirective(name) => {
                assert_eq!(name, "unknown_directive");
            }
            _ => panic!("expected UnknownDirective, got {doc:?}"),
        }
    }

    #[test]
    fn unsupported_annotation_is_error() {
        let source = r#"
    %grammar Test
    %start expr

    @unknown_annotation foo
    expr = NUMBER
    NUMBER = /[0-9]+/
    "#;
        let err = canonicalize(source).unwrap_err();
        match err {
            CanonicalizeError::UnsupportedAnnotation(name) => {
                assert_eq!(name, "unknown_annotation");
            }
            _ => panic!("expected UnsupportedAnnotation, got {err:?}"),
        }
    }

    #[test]
    fn inline_skip_directive_creates_anonymous_terminal() {
        let source = r#"
    %grammar Test
    %start expr
    %skip /[ \t\n]+/
    expr = NUMBER
    NUMBER = /[0-9]+/
    "#;
        let doc = canonicalize(source).unwrap();
        let skip_terminals: Vec<_> = doc.lexicon.terminals.iter().filter(|t| t.skip).collect();
        assert!(!skip_terminals.is_empty());
        assert!(skip_terminals.iter().any(|t| t.anonymous));
    }

    #[test]
    fn string_literal_terminal_is_created() {
        let source = r#"
    %grammar Test
    %start expr
    SEMI = ";"
    expr = NUMBER SEMI
    NUMBER = /[0-9]+/
    "#;
        let doc = canonicalize(source).unwrap();
        let semi = doc
            .lexicon
            .terminals
            .iter()
            .find(|t| t.name == Some("SEMI".to_string()))
            .expect("SEMI terminal");
        assert_eq!(semi.kind, "literal");
        assert_eq!(semi.value.as_deref(), Some(";"));
    }

    #[test]
    fn grammar_name_derived_from_camelcase_filename() {
        let source = "expr = NUMBER; NUMBER = /[0-9]+/;";
        let doc = canonicalize_with_filename("my_complex_grammar.ehwaz", source).unwrap();
        assert_eq!(doc.grammar.name, "MyComplexGrammar");
    }

    #[test]
    fn grammar_name_defaults_when_no_filename() {
        let source = "expr = NUMBER; NUMBER = /[0-9]+/;";
        let doc = canonicalize_with_filename("", source).unwrap();
        // Empty filename falls back to "Grammar".
        assert_eq!(doc.grammar.name, "Grammar");
    }

    #[test]
    fn canonicalize_without_passes_skips_optimization() {
        let source = r#"
    %grammar Test
    %start expr
    expr = (NUMBER)
    NUMBER = /[0-9]+/
    "#;
        let surface = Parser::new().parse(source).unwrap();
        let doc = Canonicalizer::new("test.ehwaz", source)
            .canonicalize_without_passes(surface)
            .unwrap();
        // Without passes, the singleton alternative/sequence wrapping may remain.
        assert_eq!(doc.grammar.name, "Test");
    }

    #[test]
    fn include_file_error_when_file_missing() {
        let temp = tempfile::TempDir::new().expect("temp dir");
        let grammar_path = temp.path().join("main.ehwaz");
        std::fs::write(
                &grammar_path,
                "%grammar Test\n%start expr\n@import \"./missing.ehwaz\"\nexpr = NUMBER\nNUMBER = /[0-9]+/\n",
            )
            .expect("write grammar");

        let source = std::fs::read_to_string(&grammar_path).expect("read grammar");
        let surface = Parser::new().parse(&source).expect("parse");
        let result = Canonicalizer::new(&grammar_path, &source).canonicalize(surface);
        assert!(result.is_err());
    }

    #[test]
    fn include_file_success() {
        let temp = tempfile::TempDir::new().expect("temp dir");
        let included_path = temp.path().join("included.ehwaz");
        std::fs::write(&included_path, "EXTRA = /x/\n").expect("write included");

        let grammar_path = temp.path().join("main.ehwaz");
        std::fs::write(
                &grammar_path,
                "%grammar Test\n%start expr\n@import \"./included.ehwaz\"\nexpr = NUMBER\nNUMBER = /[0-9]+/\n",
            )
            .expect("write grammar");

        let source = std::fs::read_to_string(&grammar_path).expect("read grammar");
        let surface = Parser::new().parse(&source).expect("parse");
        let doc = Canonicalizer::new(&grammar_path, &source)
            .canonicalize(surface)
            .expect("canonicalize");
        assert!(doc.imports.iter().any(|i| i.kind == "file"));
    }

    #[test]
    fn op_directive_stores_binding_power_and_associativity() {
        let source = r#"
%grammar Ops
%start expr
%skip WHITESPACE

@import std.NUMBER
@import std.WHITESPACE

%op {
  infix(1, left) { "+": Add }
  infix(2, left) { "*": Mul }
  infix(3, right) { "^": Pow }
}
expr = NUMBER
"#;
        let doc = canonicalize(source).unwrap();
        assert_eq!(doc.ast.op_groups.len(), 3);
        assert_eq!(doc.ast.op_groups[0].binding_power, 1);
        assert_eq!(doc.ast.op_groups[0].associativity, "left");
        assert_eq!(doc.ast.op_groups[0].fixity, "infix");
        assert_eq!(doc.ast.op_groups[1].binding_power, 2);
        assert_eq!(doc.ast.op_groups[2].binding_power, 3);
        assert_eq!(doc.ast.op_groups[2].associativity, "right");
    }

    #[test]
    fn op_directive_per_operator_override() {
        let source = r#"
%grammar Ops
%start expr
%skip WHITESPACE

@import std.NUMBER
@import std.WHITESPACE

%op {
  infix(1, left) { "+": Add, "^": Pow(3, right) }
}
expr = NUMBER
"#;
        let doc = canonicalize(source).unwrap();
        let group = &doc.ast.op_groups[0];
        assert_eq!(group.binding_power, 1);
        let add = group.mappings.get("+").unwrap();
        assert_eq!(add.op_name, "Add");
        assert!(add.binding_power.is_none());
        let pow = group.mappings.get("^").unwrap();
        assert_eq!(pow.op_name, "Pow");
        assert_eq!(pow.binding_power, Some(3));
        assert_eq!(pow.associativity.as_deref(), Some("right"));
    }

    #[test]
    fn pratt_annotation_stores_rule_name() {
        let source = r#"
%grammar Test
%start expr
%skip WHITESPACE

@import std.NUMBER
@import std.WHITESPACE

@pratt expr
expr = NUMBER
"#;
        let doc = canonicalize(source).unwrap();
        assert!(doc.ast.pratt_rules.contains("expr"));
        assert!(!doc.ast.pratt_rules.contains("term"));
    }

    #[test]
    fn pratt_annotation_unknown_rule_is_error() {
        let source = r#"
%grammar Test
%start expr
%skip WHITESPACE

@import std.NUMBER
@import std.WHITESPACE

@pratt nonexistent
expr = NUMBER
"#;
        let err = canonicalize(source).unwrap_err();
        let msg = format!("{err}");
        assert!(msg.contains("nonexistent"));
    }

    #[test]
    fn op_directive_invalid_associativity_is_error() {
        let source = r#"
%grammar Ops
%start expr
%skip WHITESPACE

@import std.NUMBER
@import std.WHITESPACE

%op { infix(1, sideways) { "+": Add } }
expr = NUMBER
"#;
        let err = canonicalize(source).unwrap_err();
        let msg = format!("{err}");
        assert!(msg.contains("sideways"));
        assert!(msg.contains("left") || msg.contains("right") || msg.contains("none"));
    }
}
