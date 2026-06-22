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

    /// Skip optimization pass groups. Comma-separated: C (canonicalizer), A (analyzer), L (lowerer).
    /// Example: `--skip-passes A,L` runs only canonicalizer passes.
    /// Intended for per-pass performance profiling.
    #[arg(long, hide = true)]
    pub skip_passes: Option<String>,

    /// Keep @trivia terminals in the generated AST (in addition to CST).
    /// Useful for linters and LSPs that want to preserve comments/docstrings.
    #[arg(long)]
    pub keep_trivia: bool,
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

#[cfg(test)]
mod tests {
    use super::*;
    use std::path::PathBuf;

    fn make_args(input: PathBuf, target: &str, lib: bool, entry: Option<String>) -> Args {
        Args {
            input,
            target: target.to_string(),
            out_dir: PathBuf::from("."),
            emit_ir: false,
            lib,
            entry,
            package: "com.ehwaz.generated".to_string(),
            skip_passes: None,
            keep_trivia: false,
        }
    }

    #[test]
    fn validate_args_accepts_valid_rust_target() {
        let args = make_args(PathBuf::from("Cargo.toml"), "rust", false, None);
        assert!(validate_args(&args).is_ok());
    }

    #[test]
    fn validate_args_accepts_valid_kotlin_target() {
        let args = make_args(PathBuf::from("Cargo.toml"), "kotlin", false, None);
        assert!(validate_args(&args).is_ok());
    }

    #[test]
    fn validate_args_rejects_missing_input_file() {
        let args = make_args(
            PathBuf::from("/nonexistent/path/file.ehwaz"),
            "rust",
            false,
            None,
        );
        let err = validate_args(&args).unwrap_err();
        assert!(err.to_string().contains("Input file does not exist"));
    }

    #[test]
    fn validate_args_rejects_unsupported_target() {
        let args = make_args(PathBuf::from("Cargo.toml"), "python", false, None);
        let err = validate_args(&args).unwrap_err();
        assert!(err.to_string().contains("Unsupported target 'python'"));
    }

    #[test]
    fn validate_args_rejects_lib_with_entry() {
        let args = make_args(
            PathBuf::from("Cargo.toml"),
            "rust",
            true,
            Some("expr".to_string()),
        );
        let err = validate_args(&args).unwrap_err();
        assert!(
            err.to_string()
                .contains("--lib cannot be used together with --entry")
        );
    }

    #[test]
    fn validate_args_accepts_lib_without_entry() {
        let args = make_args(PathBuf::from("Cargo.toml"), "rust", true, None);
        assert!(validate_args(&args).is_ok());
    }

    #[test]
    fn validate_args_accepts_entry_without_lib() {
        let args = make_args(
            PathBuf::from("Cargo.toml"),
            "rust",
            false,
            Some("expr".to_string()),
        );
        assert!(validate_args(&args).is_ok());
    }
}
