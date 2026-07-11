use super::finalize::finalize;
use super::ir::{
    AstField, AstNode, Expr, Import, ImportProvider, IrDocument, RuleDef, SourceInfo, Span, Symbol,
    SymbolOrigin, TerminalDef,
};
use super::passes::run_to_fixpoint;
use super::stdlib::find_std_terminal;
use crate::dfa_compiler::compiler::{DfaCompileError, compile_dfa};
use crate::dfa_compiler::dense::extract_dfa;
use crate::parser::surface::{
    Annotation, Directive, DirectiveValue, Expr as SurfaceExpr, ExprKind as SurfaceExprKind,
    GrammarFile, ImportArg, Rule as SurfaceRule, Terminal as SurfaceTerminal,
};
use crate::util::fingerprint::fingerprint_str;
use crate::util::id::{expr_id, rule_id, terminal_id};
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

        // Process local rule definitions.
        ctx.process_rules(&surface.rules)?;

        // Collect labels from rule expressions and populate AstField entries.
        ctx.collect_labels()?;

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
                },
                "type" => {
                    // MVP: %type is accepted but ignored except for validation.
                    if let DirectiveValue::Ident(value) = &directive.value
                        && value != "LL"
                    {
                        return Err(CanonicalizeError::InvalidDirectiveValue {
                            name: "type".to_string(),
                            message: format!("only 'LL' is supported in MVP, got '{value}'"),
                        });
                    }
                }
                _ => return Err(CanonicalizeError::UnknownDirective(directive.name.clone())),
            }
        }
        Ok(())
    }

    fn process_annotations(&mut self, annotations: &[Annotation]) -> Result<(), CanonicalizeError> {
        for annotation in annotations {
            if annotation.name != "import" {
                return Err(CanonicalizeError::UnsupportedAnnotation(
                    annotation.name.clone(),
                ));
            }

            match &annotation.arg {
                ImportArg::Symbol(parts) => {
                    self.process_std_import(parts)?;
                }
                ImportArg::File(path) => {
                    self.process_file_include(path)?;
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

        self.doc.lexicon.terminals.push(TerminalDef {
            id: entity_id.clone(),
            name: Some(symbol_name.clone()),
            kind: "regex".to_string(),
            value: None,
            pattern: Some(std_term.pattern.to_string()),
            regex_dialect: Some("rust-regex-1".to_string()),
            flags: Vec::new(),
            priority: self.doc.lexicon.match_policy.regex_default_priority,
            skip: false,
            anonymous: false,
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
                name: Some(name.clone()),
                kind,
                value,
                pattern,
                regex_dialect: Some("rust-regex-1".to_string()),
                flags,
                priority,
                skip: false,
                anonymous: false,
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
                name: Some(name.clone()),
                kind: "regex".to_string(),
                value: None,
                pattern: Some(pattern),
                regex_dialect: Some("rust-regex-1".to_string()),
                flags: Vec::new(),
                priority: self.doc.lexicon.match_policy.regex_default_priority,
                skip: true,
                anonymous: true,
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
                name: None,
                kind: "literal".to_string(),
                value: Some(value.clone()),
                pattern: None,
                regex_dialect: None,
                flags: Vec::new(),
                priority: self.doc.lexicon.match_policy.literal_default_priority,
                skip: false,
                anonymous: true,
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
                id: entity_id,
                name: name.clone(),
                expr,
                annotations: Vec::new(),
                fingerprint: String::new(),
            });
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

        match &expr.kind {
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
        }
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
            let mut labels: Vec<(String, String, LabelCardinality, String)> = Vec::new();
            collect_labels_from_expr(&rule.expr, &mut labels, LabelCardinality::One);

            if labels.is_empty() {
                continue;
            }

            self.doc.ast.annotations_enabled = true;

            // Group labels by name.
            let mut by_name: BTreeMap<String, Vec<(String, LabelCardinality, String)>> =
                BTreeMap::new();
            for (name, expr_id, cardinality, element) in labels {
                by_name
                    .entry(name)
                    .or_default()
                    .push((expr_id, cardinality, element));
            }

            // Check for duplicate names that aren't valid many-groups.
            for (name, occurrences) in &by_name {
                if occurrences.len() > 1 {
                    // Multiple occurrences → merge into `many`.
                    // All occurrences must have the same element type.
                    let first_element = &occurrences[0].2;
                    for (_, _, element) in &occurrences[1..] {
                        if element != first_element {
                            return Err(CanonicalizeError::InvalidDirectiveValue {
                                name: "label".to_string(),
                                message: format!(
                                    "label '{name}' on rule '{rule_name}' has inconsistent element types: '{first_element}' vs '{element}'"
                                ),
                            });
                        }
                    }
                }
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
                let from: Vec<String> = occurrences.iter().map(|(id, _, _)| id.clone()).collect();

                fields.push(AstField {
                    name: name.clone(),
                    kind: format_label_cardinality(cardinality),
                    element,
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
    out: &mut Vec<(String, String, LabelCardinality, String)>,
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
            out.push((label_name.clone(), expr.id.clone(), effective, element));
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
}
