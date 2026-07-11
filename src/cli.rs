use anyhow::Result;
use clap::Parser;
use std::path::PathBuf;

/// Command-line interface for the Ehwaz parser generator.
#[derive(Parser, Debug)]
#[command(name = "ehwazc")]
#[command(about = "Ehwaz parser generator")]
pub struct Args {
    /// Input `.ehwaz` grammar file.
    pub input: PathBuf,

    /// Target language for generated code.
    #[arg(long, default_value = "rust")]
    pub target: String,

    /// Output directory for generated files.
    #[arg(long, default_value = ".")]
    pub out_dir: PathBuf,

    /// Accepted for compatibility. `ir.json` is emitted by default.
    #[arg(long)]
    pub emit_ir: bool,

    /// Treat the input as a library grammar (no parser entry point).
    #[arg(long)]
    pub lib: bool,

    /// Override the parser entry point rule.
    #[arg(long)]
    pub entry: Option<String>,

    /// Kotlin package name for generated code (Kotlin target only).
    #[arg(long, default_value = "com.ehwaz.generated")]
    pub package: String,

    /// Emit the legacy regex-based lexer instead of the portable DFA lexer.
    /// Intended for benchmarking comparisons.
    #[arg(long, hide = true)]
    pub regex_lexer: bool,

    /// Skip optimization pass groups. Comma-separated: C (canonicalizer), A (analyzer), L (lowerer).
    /// Example: `--skip-passes A,L` runs only canonicalizer passes.
    /// Intended for per-pass performance profiling.
    #[arg(long, hide = true)]
    pub skip_passes: Option<String>,
}

/// Parse command-line arguments.
pub fn parse_args() -> Args {
    Args::parse()
}

/// Validate that the CLI arguments are consistent.
pub fn validate_args(args: &Args) -> Result<()> {
    if !args.input.exists() {
        anyhow::bail!("Input file does not exist: {}", args.input.display());
    }
    if args.target != "rust" && args.target != "kotlin" {
        anyhow::bail!(
            "Unsupported target '{}'. Supported targets: rust, kotlin",
            args.target
        );
    }
    if args.lib && args.entry.is_some() {
        anyhow::bail!("--lib cannot be used together with --entry");
    }
    Ok(())
}
