use crate::analyze::analyzer::Analyzer;
use crate::backend::kotlin::generate::KotlinBackend;
use crate::backend::manifest::{GeneratedFile, GenerationManifest};
use crate::backend::rust::generate::RustBackend;
use crate::canonical::canonicalizer::Canonicalizer;
use crate::cli::Args;
use crate::lower::lower::Lowerer;
use crate::parser::parser::Parser;
use anyhow::{Result, bail};
use std::fs;

/// Parsed skip-passes configuration.
#[derive(Debug, Clone, Default)]
pub struct SkipPasses {
    pub skip_canonicalizer: bool,
    pub skip_analyzer: bool,
    pub skip_lowerer: bool,
}

impl SkipPasses {
    pub fn from_arg(arg: Option<&str>) -> Result<Self> {
        let Some(arg) = arg else {
            return Ok(Self::default());
        };
        let mut skip = Self::default();
        for token in arg.split(',') {
            match token.trim().to_uppercase().as_str() {
                "C" => skip.skip_canonicalizer = true,
                "A" => skip.skip_analyzer = true,
                "L" => skip.skip_lowerer = true,
                other => bail!("unknown pass group '{other}'; expected C, A, or L"),
            }
        }
        Ok(skip)
    }
}

/// Run the full Ehwaz compiler pipeline.
pub fn run(args: &Args) -> Result<()> {
    fs::create_dir_all(&args.out_dir)?;

    let skip_passes = SkipPasses::from_arg(args.skip_passes.as_deref())?;

    let source = fs::read_to_string(&args.input)?;

    let mut parser = Parser::new();
    let surface = parser.parse(&source)?;

    let canonicalizer = Canonicalizer::new(&args.input, &source);
    let ir = if skip_passes.skip_canonicalizer {
        canonicalizer.canonicalize_without_passes(surface)?
    } else {
        canonicalizer.canonicalize(surface)?
    };

    let analyzer = Analyzer::new();
    let ir = if skip_passes.skip_analyzer {
        analyzer.analyze_without_passes(ir)
    } else {
        analyzer.analyze(ir)
    };

    fail_on_error_diagnostics(&ir)?;

    let lowerer = Lowerer::new();
    let ir = if skip_passes.skip_lowerer {
        lowerer.lower_without_passes(ir)
    } else {
        lowerer.lower(ir)
    };

    let ir_json = serde_json::to_string_pretty(&ir)?;
    let ir_path = args.out_dir.join("ir.json");
    fs::write(&ir_path, ir_json)?;

    let has_start = ir.grammar.start_rule.is_some();
    let parser_entry = resolve_parser_entry(&ir, args)?;
    if !args.lib && !has_start && parser_entry.is_none() {
        eprintln!(
            "warning: grammar has no %start rule and --lib was not provided; generating lexer/symbols without top-level parser entry point"
        );
    }

    match args.target.as_str() {
        "rust" => {
            let backend = RustBackend::new(parser_entry, args.lib, args.keep_trivia);
            let generated = backend.generate(&ir);

            let parser_path = args.out_dir.join("parser.rs");
            fs::write(&parser_path, &generated.source)?;

            let manifest = GenerationManifest::new(
                &ir,
                "rust",
                vec![GeneratedFile {
                    path: "parser.rs".to_string(),
                    regions: generated.regions,
                }],
            );
            let manifest_path = args.out_dir.join("manifest.json");
            fs::write(&manifest_path, serde_json::to_string_pretty(&manifest)?)?;
        }
        "kotlin" => {
            let backend = KotlinBackend::new(
                parser_entry,
                args.lib,
                args.package.clone(),
                args.keep_trivia,
            );
            let generated = backend.generate(&ir);

            let parser_path = args.out_dir.join("Parser.kt");
            fs::write(&parser_path, &generated.source)?;

            let manifest = GenerationManifest::new(
                &ir,
                "kotlin",
                vec![GeneratedFile {
                    path: "Parser.kt".to_string(),
                    regions: generated.regions,
                }],
            );
            let manifest_path = args.out_dir.join("manifest.json");
            fs::write(&manifest_path, serde_json::to_string_pretty(&manifest)?)?;
        }
        other => bail!("unsupported target: {other}"),
    }

    Ok(())
}

fn fail_on_error_diagnostics(ir: &crate::canonical::ir::IrDocument) -> Result<()> {
    let errors: Vec<&crate::canonical::ir::Diagnostic> = ir
        .analysis
        .diagnostics
        .iter()
        .filter(|d| d.severity == "error")
        .collect();

    if errors.is_empty() {
        return Ok(());
    }

    let mut message = String::from("analysis failed with diagnostics:\n");
    for diagnostic in errors {
        message.push_str("- ");
        message.push_str(&diagnostic.message);
        if let Some(span) = &diagnostic.span {
            message.push_str(&format!(" (bytes {}..{})", span.start_byte, span.end_byte));
        }
        message.push('\n');
    }

    bail!(message)
}

fn resolve_parser_entry(
    ir: &crate::canonical::ir::IrDocument,
    args: &Args,
) -> Result<Option<String>> {
    if args.lib {
        return Ok(None);
    }

    let Some(entry) = args.entry.as_deref() else {
        return Ok(ir.grammar.start_rule.clone());
    };

    let entry_id = if entry.starts_with("rule:") {
        entry.to_string()
    } else {
        format!("rule:{}.{}", ir.grammar.name, entry)
    };

    let exists = ir.syntax.rules.iter().any(|rule| rule.id == entry_id);
    if !exists {
        bail!("entry rule not found: {entry}");
    }

    Ok(Some(entry_id))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::canonical::ir::{IrDocument, RuleDef};
    use std::path::PathBuf;

    fn make_args(
        input: PathBuf,
        target: &str,
        lib: bool,
        entry: Option<String>,
        skip_passes: Option<String>,
    ) -> Args {
        Args {
            input,
            target: target.to_string(),
            out_dir: PathBuf::from("."),
            emit_ir: false,
            lib,
            entry,
            package: "com.ehwaz.generated".to_string(),
            skip_passes,
            keep_trivia: false,
        }
    }

    fn make_ir_with_rules(grammar_name: &str, rule_names: &[&str]) -> IrDocument {
        let mut doc = IrDocument::new(grammar_name);
        for name in rule_names {
            doc.syntax.rules.push(RuleDef {
                id: format!("rule:{grammar_name}.{name}"),
                uid: None,
                name: name.to_string(),
                expr: crate::canonical::ir::Expr::empty(format!("expr:{grammar_name}.{name}.e1")),
                annotations: Vec::new(),
                fingerprint: String::new(),
                expect_message: None,
            });
        }
        doc
    }

    #[test]
    fn skip_passes_from_arg_returns_default_when_none() {
        let skip = SkipPasses::from_arg(None).unwrap();
        assert!(!skip.skip_canonicalizer);
        assert!(!skip.skip_analyzer);
        assert!(!skip.skip_lowerer);
    }

    #[test]
    fn skip_passes_from_arg_parses_canonicalizer_flag() {
        let skip = SkipPasses::from_arg(Some("C")).unwrap();
        assert!(skip.skip_canonicalizer);
        assert!(!skip.skip_analyzer);
        assert!(!skip.skip_lowerer);
    }

    #[test]
    fn skip_passes_from_arg_parses_analyzer_flag() {
        let skip = SkipPasses::from_arg(Some("A")).unwrap();
        assert!(!skip.skip_canonicalizer);
        assert!(skip.skip_analyzer);
        assert!(!skip.skip_lowerer);
    }

    #[test]
    fn skip_passes_from_arg_parses_lowerer_flag() {
        let skip = SkipPasses::from_arg(Some("L")).unwrap();
        assert!(!skip.skip_canonicalizer);
        assert!(!skip.skip_analyzer);
        assert!(skip.skip_lowerer);
    }

    #[test]
    fn skip_passes_from_arg_parses_multiple_flags() {
        let skip = SkipPasses::from_arg(Some("C,A,L")).unwrap();
        assert!(skip.skip_canonicalizer);
        assert!(skip.skip_analyzer);
        assert!(skip.skip_lowerer);
    }

    #[test]
    fn skip_passes_from_arg_accepts_lowercase_flags() {
        let skip = SkipPasses::from_arg(Some("c,a,l")).unwrap();
        assert!(skip.skip_canonicalizer);
        assert!(skip.skip_analyzer);
        assert!(skip.skip_lowerer);
    }

    #[test]
    fn skip_passes_from_arg_rejects_unknown_flag() {
        let err = SkipPasses::from_arg(Some("X")).unwrap_err();
        assert!(err.to_string().contains("unknown pass group 'X'"));
    }

    #[test]
    fn skip_passes_from_arg_rejects_mixed_valid_and_invalid() {
        let err = SkipPasses::from_arg(Some("C,X")).unwrap_err();
        assert!(err.to_string().contains("unknown pass group 'X'"));
    }

    #[test]
    fn resolve_parser_entry_returns_none_for_lib_mode() {
        let ir = make_ir_with_rules("Test", &["expr"]);
        let args = make_args(PathBuf::from("x"), "rust", true, None, None);
        let entry = resolve_parser_entry(&ir, &args).unwrap();
        assert!(entry.is_none());
    }

    #[test]
    fn resolve_parser_entry_returns_start_rule_when_no_entry_override() {
        let mut ir = make_ir_with_rules("Test", &["expr"]);
        ir.grammar.start_rule = Some("rule:Test.expr".to_string());
        let args = make_args(PathBuf::from("x"), "rust", false, None, None);
        let entry = resolve_parser_entry(&ir, &args).unwrap();
        assert_eq!(entry, Some("rule:Test.expr".to_string()));
    }

    #[test]
    fn resolve_parser_entry_returns_none_when_no_start_and_no_entry() {
        let ir = make_ir_with_rules("Test", &["expr"]);
        let args = make_args(PathBuf::from("x"), "rust", false, None, None);
        let entry = resolve_parser_entry(&ir, &args).unwrap();
        assert!(entry.is_none());
    }

    #[test]
    fn resolve_parser_entry_uses_entry_override_with_short_name() {
        let ir = make_ir_with_rules("Test", &["expr", "term"]);
        let args = make_args(
            PathBuf::from("x"),
            "rust",
            false,
            Some("term".to_string()),
            None,
        );
        let entry = resolve_parser_entry(&ir, &args).unwrap();
        assert_eq!(entry, Some("rule:Test.term".to_string()));
    }

    #[test]
    fn resolve_parser_entry_uses_entry_override_with_full_id() {
        let ir = make_ir_with_rules("Test", &["expr", "term"]);
        let args = make_args(
            PathBuf::from("x"),
            "rust",
            false,
            Some("rule:Test.term".to_string()),
            None,
        );
        let entry = resolve_parser_entry(&ir, &args).unwrap();
        assert_eq!(entry, Some("rule:Test.term".to_string()));
    }

    #[test]
    fn resolve_parser_entry_fails_for_unknown_entry() {
        let ir = make_ir_with_rules("Test", &["expr"]);
        let args = make_args(
            PathBuf::from("x"),
            "rust",
            false,
            Some("nonexistent".to_string()),
            None,
        );
        let err = resolve_parser_entry(&ir, &args).unwrap_err();
        assert!(
            err.to_string()
                .contains("entry rule not found: nonexistent")
        );
    }

    #[test]
    fn resolve_parser_entry_fails_for_unknown_full_id_entry() {
        let ir = make_ir_with_rules("Test", &["expr"]);
        let args = make_args(
            PathBuf::from("x"),
            "rust",
            false,
            Some("rule:Test.nonexistent".to_string()),
            None,
        );
        let err = resolve_parser_entry(&ir, &args).unwrap_err();
        assert!(
            err.to_string()
                .contains("entry rule not found: rule:Test.nonexistent")
        );
    }

    #[test]
    fn fail_on_error_diagnostics_returns_ok_when_no_errors() {
        let mut ir = IrDocument::new("Test");
        ir.analysis
            .diagnostics
            .push(crate::canonical::ir::Diagnostic {
                id: "diag:Test.warning.1".to_string(),
                uid: None,
                kind: "unused_terminal".to_string(),
                severity: "warning".to_string(),
                decision: None,
                lookahead_k: None,
                conflicting_arms: Vec::new(),
                witness: Vec::new(),
                message: "unused".to_string(),
                suggestions: Vec::new(),
                span: None,
            });
        assert!(fail_on_error_diagnostics(&ir).is_ok());
    }

    #[test]
    fn fail_on_error_diagnostics_returns_err_when_errors_present() {
        let mut ir = IrDocument::new("Test");
        ir.analysis
            .diagnostics
            .push(crate::canonical::ir::Diagnostic {
                id: "diag:Test.error.1".to_string(),
                uid: None,
                kind: "ll_conflict".to_string(),
                severity: "error".to_string(),
                decision: Some("decision:Test.x.alt".to_string()),
                lookahead_k: Some(1),
                conflicting_arms: Vec::new(),
                witness: Vec::new(),
                message: "conflict".to_string(),
                suggestions: Vec::new(),
                span: None,
            });
        let err = fail_on_error_diagnostics(&ir).unwrap_err();
        let msg = err.to_string();
        assert!(msg.contains("analysis failed with diagnostics"));
        assert!(msg.contains("conflict"));
    }

    #[test]
    fn fail_on_error_diagnostics_includes_all_error_messages() {
        let mut ir = IrDocument::new("Test");
        ir.analysis
            .diagnostics
            .push(crate::canonical::ir::Diagnostic {
                id: "diag:Test.error.1".to_string(),
                uid: None,
                kind: "ll_conflict".to_string(),
                severity: "error".to_string(),
                decision: None,
                lookahead_k: None,
                conflicting_arms: Vec::new(),
                witness: Vec::new(),
                message: "first error".to_string(),
                suggestions: Vec::new(),
                span: None,
            });
        ir.analysis
            .diagnostics
            .push(crate::canonical::ir::Diagnostic {
                id: "diag:Test.error.2".to_string(),
                uid: None,
                kind: "ll_conflict".to_string(),
                severity: "error".to_string(),
                decision: None,
                lookahead_k: None,
                conflicting_arms: Vec::new(),
                witness: Vec::new(),
                message: "second error".to_string(),
                suggestions: Vec::new(),
                span: None,
            });
        let err = fail_on_error_diagnostics(&ir).unwrap_err();
        let msg = err.to_string();
        assert!(msg.contains("first error"));
        assert!(msg.contains("second error"));
    }
}
