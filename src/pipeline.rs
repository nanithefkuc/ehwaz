use crate::analyze::analyzer::Analyzer;
use crate::backend::kotlin::generate::KotlinBackend;
use crate::backend::manifest::{GeneratedFile, GenerationManifest};
use crate::backend::rust::codegen::RustBackend;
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
            let backend = RustBackend::new(parser_entry, args.lib);
            let backend = if args.regex_lexer {
                backend.with_regex_lexer()
            } else {
                backend
            };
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
            if args.regex_lexer {
                eprintln!(
                    "warning: --regex-lexer is not supported for the Kotlin backend; ignoring"
                );
            }
            let backend = KotlinBackend::new(parser_entry, args.lib, args.package.clone());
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
