use anyhow::{Context, Result};
use clap::{Args, Parser, Subcommand, ValueEnum};
use ehwaz::analysis::compute_facts;
use ehwaz::emit::symbols::{NameCase, normalize};
use ehwaz::hir::{RuleVisibility, TokenChannel};
use ehwaz::schema::{Cardinality, FieldType, SchemaField, TypeDef, VariantKind};
use ehwaz::{
    CompiledGrammar, Diagnostics, EngineKind, EnginePlan, FsSourceProvider, LrKind,
    RecoveryOptions, SourceMap, TargetKind,
};
use std::fmt::Write as _;
use std::path::{Path, PathBuf};

#[derive(Debug, Parser)]
#[command(name = "ehwaz", version, about = "ehwaz v2 parser generator")]
struct Cli {
    #[command(subcommand)]
    command: Command,
}

#[derive(Debug, Subcommand)]
enum Command {
    /// Compile a grammar and generate parser code.
    Generate(GenerateArgs),
    /// Check a grammar across one or more parser engines.
    Check(CheckArgs),
    /// Format an ehwaz grammar file.
    Fmt(FmtArgs),
    /// Parse a sample input using a compiled grammar.
    Parse(ParseArgs),
    /// Inspect grammar facts, engine tables, lexer DFA, and AST schema.
    Inspect(InspectArgs),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, ValueEnum)]
enum EngineCli {
    Ll,
    Lalr,
    Ielr,
    Glr,
    Packrat,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, ValueEnum)]
enum CheckEngineCli {
    Ll,
    Lalr,
    Ielr,
    Glr,
    Packrat,
    All,
}

impl EngineCli {
    const fn as_str(self) -> &'static str {
        match self {
            EngineCli::Ll => "ll",
            EngineCli::Lalr => "lalr",
            EngineCli::Ielr => "ielr",
            EngineCli::Glr => "glr",
            EngineCli::Packrat => "packrat",
        }
    }
}

impl From<EngineCli> for EngineKind {
    fn from(value: EngineCli) -> Self {
        match value {
            EngineCli::Ll => EngineKind::Ll,
            EngineCli::Lalr => EngineKind::Lalr,
            EngineCli::Ielr => EngineKind::Ielr,
            EngineCli::Glr => EngineKind::Glr,
            EngineCli::Packrat => EngineKind::Packrat,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, ValueEnum)]
enum TargetCli {
    Rust,
}

impl From<TargetCli> for TargetKind {
    fn from(value: TargetCli) -> Self {
        match value {
            TargetCli::Rust => TargetKind::Rust,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, ValueEnum)]
enum DiagnosticFormat {
    Human,
    Json,
}

#[derive(Debug, Args)]
struct GenerateArgs {
    /// Input grammar file.
    input: PathBuf,
    /// Parser engine to generate code for.
    #[arg(long, value_enum)]
    engine: EngineCli,
    /// Target output language.
    #[arg(long, value_enum, default_value_t = TargetCli::Rust)]
    target: TargetCli,
    /// Write generated parser to a specific file.
    #[arg(long, value_name = "FILE", conflicts_with = "out_dir")]
    out: Option<PathBuf>,
    /// Write generated parser to `<DIR>/<snake_name>.rs`.
    #[arg(long, value_name = "DIR", conflicts_with = "out")]
    out_dir: Option<PathBuf>,
    /// Override grammar module name (defaults to input file stem).
    #[arg(long)]
    name: Option<String>,
}

#[derive(Debug, Args)]
struct CheckArgs {
    /// Input grammar file.
    input: PathBuf,
    /// Comma-separated parser engines to check (or `all`).
    #[arg(
        long,
        value_enum,
        value_delimiter = ',',
        default_values_t = [CheckEngineCli::Ll, CheckEngineCli::Lalr]
    )]
    engine: Vec<CheckEngineCli>,
    /// Output format for compiler diagnostics (written to stderr).
    #[arg(long, value_enum, default_value_t = DiagnosticFormat::Human)]
    diagnostic_format: DiagnosticFormat,
}

#[derive(Debug, Args)]
struct FmtArgs {
    /// Input grammar file.
    input: PathBuf,
    /// Exit with non-zero status if the input is not formatted.
    #[arg(long, conflicts_with = "write")]
    check: bool,
    /// Overwrite the input file with formatted output.
    #[arg(long, conflicts_with = "check")]
    write: bool,
    /// Maximum target line width.
    #[arg(long, default_value_t = 100)]
    width: usize,
}

#[derive(Debug, Args)]
struct ParseArgs {
    /// Input grammar file.
    input: PathBuf,
    /// Sample input file to parse.
    sample: PathBuf,
    /// Parser engine to use.
    #[arg(long, value_enum, default_value_t = EngineCli::Ll)]
    engine: EngineCli,
    /// Print the parsed CST as an S-expression.
    #[arg(long)]
    tree: bool,
    /// Continue parsing after syntax errors using error recovery.
    #[arg(long)]
    recover: bool,
}

#[derive(Debug, Args)]
struct InspectArgs {
    /// Input grammar file.
    input: PathBuf,
    /// Parser engine to inspect.
    #[arg(long, value_enum, default_value_t = EngineCli::Ll)]
    engine: EngineCli,
    /// Print grammar analysis facts.
    #[arg(long)]
    facts: bool,
    /// Print parser state/decision table summary.
    #[arg(long)]
    states: bool,
    /// Print lexer DFA summary and terminals.
    #[arg(long)]
    dfa: bool,
    /// Print inferred AST schema types and variants.
    #[arg(long)]
    schema: bool,
}

fn main() -> Result<()> {
    let cli = Cli::parse();
    match cli.command {
        Command::Generate(args) => run_generate(args),
        Command::Check(args) => run_check(args),
        Command::Fmt(args) => run_fmt(args),
        Command::Parse(args) => run_parse(args),
        Command::Inspect(args) => run_inspect(args),
    }
}

fn read_source(path: &Path, label: &str) -> Result<String> {
    std::fs::read_to_string(path)
        .with_context(|| format!("failed to read {label} file '{}'", path.display()))
}

fn derive_grammar_name(name: Option<&str>, input: &Path) -> String {
    if let Some(explicit) = name.filter(|s| !s.is_empty()) {
        return explicit.to_string();
    }
    input
        .file_stem()
        .and_then(|s| s.to_str())
        .filter(|s| !s.is_empty())
        .unwrap_or("grammar")
        .to_string()
}

fn dedup_engines(engines: &[EngineCli]) -> Vec<EngineCli> {
    let source = if engines.is_empty() {
        &[EngineCli::Ll, EngineCli::Lalr][..]
    } else {
        engines
    };
    let mut out = Vec::with_capacity(source.len());
    for &engine in source {
        if !out.contains(&engine) {
            out.push(engine);
        }
    }
    out
}

fn expand_check_engines(engines: &[CheckEngineCli]) -> Vec<EngineCli> {
    if engines.is_empty() {
        return vec![EngineCli::Ll, EngineCli::Lalr];
    }
    const ALL_ENGINES: [EngineCli; 5] = [
        EngineCli::Ll,
        EngineCli::Lalr,
        EngineCli::Ielr,
        EngineCli::Glr,
        EngineCli::Packrat,
    ];
    let mut expanded = Vec::with_capacity(ALL_ENGINES.len());
    for &item in engines {
        match item {
            CheckEngineCli::Ll => expanded.push(EngineCli::Ll),
            CheckEngineCli::Lalr => expanded.push(EngineCli::Lalr),
            CheckEngineCli::Ielr => expanded.push(EngineCli::Ielr),
            CheckEngineCli::Glr => expanded.push(EngineCli::Glr),
            CheckEngineCli::Packrat => expanded.push(EngineCli::Packrat),
            CheckEngineCli::All => expanded.extend_from_slice(&ALL_ENGINES),
        }
    }
    dedup_engines(&expanded)
}

fn render_diagnostics_to_stderr(files: &SourceMap, diags: &Diagnostics, format: DiagnosticFormat) {
    match format {
        DiagnosticFormat::Human => {
            let rendered = diags.render_human(files, false);
            if rendered.ends_with('\n') || rendered.is_empty() {
                eprint!("{rendered}");
            } else {
                eprintln!("{rendered}");
            }
        }
        DiagnosticFormat::Json => {
            eprintln!("{}", diags.render_json(files));
        }
    }
}

fn exit_with_diagnostics(files: &SourceMap, diags: &Diagnostics, format: DiagnosticFormat) -> ! {
    render_diagnostics_to_stderr(files, diags, format);
    std::process::exit(1);
}

fn compile_or_exit(name: &str, input: &Path, src: &str, engine: EngineKind) -> CompiledGrammar {
    let input_str = input.display().to_string();
    match ehwaz::compile_source(name, &input_str, src, engine, &FsSourceProvider) {
        Ok(compiled) => compiled,
        Err((files, diags)) => exit_with_diagnostics(&files, &diags, DiagnosticFormat::Human),
    }
}

fn run_generate(args: GenerateArgs) -> Result<()> {
    let src = read_source(&args.input, "grammar")?;
    let name = derive_grammar_name(args.name.as_deref(), &args.input);
    let compiled = compile_or_exit(&name, &args.input, &src, args.engine.into());
    if !compiled.warnings.is_empty() {
        render_diagnostics_to_stderr(
            &compiled.hir.files,
            &compiled.warnings,
            DiagnosticFormat::Human,
        );
    }

    let code = match TargetKind::from(args.target) {
        TargetKind::Rust => match ehwaz::emit_rust(&compiled) {
            Ok(code) => code,
            Err(diags) => {
                exit_with_diagnostics(&compiled.hir.files, &diags, DiagnosticFormat::Human)
            }
        },
    };

    if let Some(out_file) = args.out {
        if let Some(parent) = out_file.parent().filter(|p| !p.as_os_str().is_empty()) {
            std::fs::create_dir_all(parent).with_context(|| {
                format!("failed to create output directory '{}'", parent.display())
            })?;
        }
        std::fs::write(&out_file, code)
            .with_context(|| format!("failed to write '{}'", out_file.display()))?;
    } else if let Some(out_dir) = args.out_dir {
        std::fs::create_dir_all(&out_dir).with_context(|| {
            format!("failed to create output directory '{}'", out_dir.display())
        })?;
        let snake_name = normalize(&compiled.name, NameCase::Snake, "grammar");
        let out_file = out_dir.join(format!("{snake_name}.rs"));
        std::fs::write(&out_file, code)
            .with_context(|| format!("failed to write '{}'", out_file.display()))?;
    } else {
        print!("{code}");
    }

    Ok(())
}

fn run_check(args: CheckArgs) -> Result<()> {
    let src = read_source(&args.input, "grammar")?;
    let name = derive_grammar_name(None, &args.input);
    let input_str = args.input.display().to_string();
    let selected = expand_check_engines(&args.engine);
    let engine_kinds: Vec<EngineKind> = selected.iter().copied().map(EngineKind::from).collect();

    let compiled =
        match ehwaz::check_source(&name, &input_str, &src, &engine_kinds, &FsSourceProvider) {
            Ok(compiled) => compiled,
            Err((files, diags)) => exit_with_diagnostics(&files, &diags, args.diagnostic_format),
        };

    let first = &compiled[0];
    let mut warnings = Diagnostics::new();
    for unit in &compiled {
        for diag in unit.warnings.iter() {
            if !warnings.iter().any(|existing| existing == diag) {
                warnings.push(diag.clone());
            }
        }
    }
    if !warnings.is_empty() {
        render_diagnostics_to_stderr(&first.hir.files, &warnings, args.diagnostic_format);
    }

    let checked = selected
        .iter()
        .map(|e| e.as_str())
        .collect::<Vec<_>>()
        .join(", ");
    println!(
        "ok: {} ({} rules, {} terminals; checked: {checked})",
        first.name,
        first.hir.rules.len(),
        first.hir.terminals.len()
    );
    Ok(())
}

fn run_fmt(args: FmtArgs) -> Result<()> {
    let src = read_source(&args.input, "grammar")?;
    let formatted = match ehwaz::format_source(&src, args.width) {
        Ok(formatted) => formatted,
        Err(diags) => {
            let mut files = SourceMap::new();
            files.add_file(args.input.display().to_string(), src);
            exit_with_diagnostics(&files, &diags, DiagnosticFormat::Human);
        }
    };

    if args.check {
        if formatted != src {
            eprintln!("fmt check failed: '{}'", args.input.display());
            std::process::exit(1);
        }
    } else if args.write {
        if formatted != src {
            std::fs::write(&args.input, formatted)
                .with_context(|| format!("failed to write '{}'", args.input.display()))?;
        }
    } else {
        print!("{formatted}");
    }

    Ok(())
}

fn run_parse(args: ParseArgs) -> Result<()> {
    let grammar_src = read_source(&args.input, "grammar")?;
    let sample_src = read_source(&args.sample, "sample")?;
    let name = derive_grammar_name(None, &args.input);
    let compiled = compile_or_exit(&name, &args.input, &grammar_src, args.engine.into());

    if args.recover {
        let report =
            ehwaz::parse_source_recovering(&compiled, &sample_src, RecoveryOptions::default());
        if args.tree {
            println!(
                "{}",
                ehwaz::format_sexpr(&report.tree, &compiled.hir, &compiled.schema)
            );
        } else if report.errors.is_empty() {
            println!(
                "ok: {} tokens, {} nodes",
                report.tree.tokens.len(),
                report.tree.nodes.len()
            );
        }
        if !report.errors.is_empty() {
            for err in &report.errors {
                let (line, col) = err.line_col(&sample_src);
                eprintln!("{}:{line}:{col}: {err}", args.sample.display());
            }
            std::process::exit(1);
        }
    } else {
        match ehwaz::parse_source(&compiled, &sample_src) {
            Ok(tree) => {
                if args.tree {
                    println!(
                        "{}",
                        ehwaz::format_sexpr(&tree, &compiled.hir, &compiled.schema)
                    );
                } else {
                    println!(
                        "ok: {} tokens, {} nodes",
                        tree.tokens.len(),
                        tree.nodes.len()
                    );
                }
            }
            Err(err) => {
                let (line, col) = err.line_col(&sample_src);
                eprintln!("{}:{line}:{col}: {err}", args.sample.display());
                std::process::exit(1);
            }
        }
    }

    Ok(())
}

#[derive(Debug, Clone, Copy)]
struct InspectSections {
    facts: bool,
    states: bool,
    dfa: bool,
    schema: bool,
}

impl InspectSections {
    fn from_args(args: &InspectArgs) -> Self {
        let all = !args.facts && !args.states && !args.dfa && !args.schema;
        Self {
            facts: all || args.facts,
            states: all || args.states,
            dfa: all || args.dfa,
            schema: all || args.schema,
        }
    }
}

fn run_inspect(args: InspectArgs) -> Result<()> {
    let sections = InspectSections::from_args(&args);
    let src = read_source(&args.input, "grammar")?;
    let name = derive_grammar_name(None, &args.input);
    let compiled = compile_or_exit(&name, &args.input, &src, args.engine.into());
    print!("{}", render_inspect(&compiled, sections));
    Ok(())
}

fn render_inspect(compiled: &CompiledGrammar, sections: InspectSections) -> String {
    let mut out = String::new();
    let mut first = true;
    let mut sep = |out: &mut String| {
        if !first {
            out.push('\n');
        }
        first = false;
    };

    if sections.facts {
        sep(&mut out);
        write_facts(&mut out, compiled);
    }
    if sections.states {
        sep(&mut out);
        write_states(&mut out, compiled);
    }
    if sections.dfa {
        sep(&mut out);
        write_dfa(&mut out, compiled);
    }
    if sections.schema {
        sep(&mut out);
        write_schema(&mut out, compiled);
    }
    out
}

fn write_facts(out: &mut String, compiled: &CompiledGrammar) {
    let facts = compute_facts(&compiled.hir);
    let _ = writeln!(out, "== Facts ==");
    let _ = writeln!(
        out,
        "  {:<24} {:<9} {:<11} {:<10} visibility",
        "rule", "nullable", "productive", "reachable"
    );
    for (rule_id, rule) in compiled.hir.rules.iter() {
        let vis = match rule.visibility {
            RuleVisibility::Normal => "normal",
            RuleVisibility::Inline => "inline",
        };
        let _ = writeln!(
            out,
            "  {:<24} {:<9} {:<11} {:<10} {vis}",
            rule.name,
            facts.is_nullable(rule_id),
            facts.is_productive(rule_id),
            facts.is_reachable(rule_id),
        );
    }
    if facts.left_recursive_cycles.is_empty() {
        let _ = writeln!(out, "  left_recursive_cycles: none");
    } else {
        let _ = writeln!(
            out,
            "  left_recursive_cycles ({}):",
            facts.left_recursive_cycles.len()
        );
        for cycle in &facts.left_recursive_cycles {
            let names: Vec<&str> = cycle
                .iter()
                .map(|&rid| {
                    compiled
                        .hir
                        .rules
                        .get(rid)
                        .map(|r| r.name.as_str())
                        .unwrap_or("<unknown>")
                })
                .collect();
            let _ = writeln!(out, "    - {}", names.join(" -> "));
        }
    }
}

fn write_states(out: &mut String, compiled: &CompiledGrammar) {
    let _ = writeln!(out, "== States ==");
    match &compiled.engine {
        EnginePlan::Lr(lr) => {
            let engine_name = match lr.kind {
                LrKind::Lalr => "lalr",
                LrKind::Ielr => "ielr",
            };
            let _ = writeln!(out, "  engine: {engine_name}");
            let _ = writeln!(out, "  num_states: {}", lr.num_states);
            if lr.kind == LrKind::Ielr {
                let _ = writeln!(
                    out,
                    "  split_states: {}",
                    lr.num_states.saturating_sub(lr.lr0_states)
                );
            }
            let _ = writeln!(out, "  num_terminals: {}", lr.num_terminals);
            let _ = writeln!(out, "  num_nonterminals: {}", lr.num_nonterminals);
            let _ = writeln!(out, "  productions: {}", lr.productions.len());
            let _ = writeln!(out, "  action: {}", lr.action.len());
            let _ = writeln!(out, "  goto: {}", lr.goto.len());
        }
        EnginePlan::Predictive(ll) => {
            let _ = writeln!(out, "  engine: ll");
            let _ = writeln!(out, "  max_k: {}", ll.max_k);
            let _ = writeln!(out, "  decisions: {}", ll.decisions.len());
            let _ = writeln!(out, "  pratt: {}", ll.pratt.len());
        }
        EnginePlan::Glr(glr) => {
            let _ = writeln!(out, "  engine: glr");
            let _ = writeln!(out, "  num_states: {}", glr.num_states);
            let _ = writeln!(
                out,
                "  split_states: {}",
                glr.num_states.saturating_sub(glr.lr0_states)
            );
            let _ = writeln!(out, "  num_terminals: {}", glr.num_terminals);
            let _ = writeln!(out, "  num_nonterminals: {}", glr.num_nonterminals);
            let _ = writeln!(out, "  productions: {}", glr.productions.len());
            let _ = writeln!(out, "  rn_reductions: {}", glr.rn_reductions.len());
            let _ = writeln!(out, "  conflict_cells: {}", glr.conflict_cell_count());
            let _ = writeln!(out, "  max_cell_actions: {}", glr.max_cell_actions());
            let _ = writeln!(out, "  eps_nodes: {}", glr.eps_nodes.len());
        }
        EnginePlan::Packrat(packrat) => {
            let _ = writeln!(out, "  engine: packrat");
            let _ = writeln!(out, "  rules: {}", packrat.rules.len());
            let _ = writeln!(out, "  pratt: {}", packrat.pratt.len());
            let _ = writeln!(out, "  warnings: {}", compiled.warnings.len());
        }
    }
    if !compiled.warnings.is_empty() {
        if !matches!(compiled.engine, EnginePlan::Packrat(_)) {
            let _ = writeln!(out, "  warnings: {}", compiled.warnings.len());
        }
        for diag in compiled.warnings.iter() {
            let _ = writeln!(out, "    - [{}] {}", diag.code, diag.message);
        }
    }
}

fn write_dfa(out: &mut String, compiled: &CompiledGrammar) {
    let _ = writeln!(out, "== DFA ==");
    let _ = writeln!(out, "  modes: {}", compiled.lex.modes.len());
    for (idx, mode) in compiled.lex.modes.iter().enumerate() {
        let _ = writeln!(
            out,
            "  mode[{idx}]: class_count={}, states={}, transitions={}, start={}, dead={}",
            mode.class_count,
            mode.accept.len(),
            mode.transitions.len(),
            mode.start,
            mode.dead
        );
    }
    let _ = writeln!(out, "  terminals ({}):", compiled.lex.terminals.len());
    for term in &compiled.lex.terminals {
        let channel = match term.channel {
            TokenChannel::Normal => "normal",
            TokenChannel::Skip => "skip",
            TokenChannel::Trivia => "trivia",
        };
        let _ = writeln!(
            out,
            "    #{}: {} ({}) [channel: {channel}]",
            term.id.0, term.name, term.display
        );
    }
}

fn format_field(compiled: &CompiledGrammar, field: &SchemaField) -> String {
    let ty_name = match field.ty {
        FieldType::Token => "Token",
        FieldType::Node(id) => compiled
            .schema
            .types
            .get(id)
            .map(TypeDef::name)
            .unwrap_or("<unknown>"),
    };
    let card = match field.cardinality {
        Cardinality::One => "one",
        Cardinality::Optional => "optional",
        Cardinality::Many => "many",
        Cardinality::OneOrMore => "one_or_more",
    };
    format!("{}: {ty_name} ({card})", field.name)
}

fn write_schema(out: &mut String, compiled: &CompiledGrammar) {
    let _ = writeln!(out, "== Schema ==");
    if compiled.schema.types.is_empty() {
        let _ = writeln!(out, "  (no types)");
        return;
    }
    for (_, typedef) in compiled.schema.types.iter() {
        match typedef {
            TypeDef::Struct(s) => {
                let rule_name = compiled
                    .hir
                    .rules
                    .get(s.rule)
                    .map(|r| r.name.as_str())
                    .unwrap_or("<unknown>");
                let node_name = compiled
                    .schema
                    .node_kinds
                    .get(s.node_kind)
                    .map(|n| n.name.as_str())
                    .unwrap_or("<unknown>");
                let _ = writeln!(
                    out,
                    "  struct {} (rule: {rule_name}, node: {node_name})",
                    s.name
                );
                if s.fields.is_empty() {
                    let _ = writeln!(out, "    (no fields)");
                } else {
                    for field in &s.fields {
                        let _ = writeln!(out, "    - {}", format_field(compiled, field));
                    }
                }
            }
            TypeDef::Enum(e) => {
                let rule_name = compiled
                    .hir
                    .rules
                    .get(e.rule)
                    .map(|r| r.name.as_str())
                    .unwrap_or("<unknown>");
                let _ = writeln!(out, "  enum {} (rule: {rule_name})", e.name);
                if e.variants.is_empty() {
                    let _ = writeln!(out, "    (no variants)");
                } else {
                    for variant in &e.variants {
                        match &variant.kind {
                            VariantKind::Inline { node_kind, fields } => {
                                let node_name = compiled
                                    .schema
                                    .node_kinds
                                    .get(*node_kind)
                                    .map(|n| n.name.as_str())
                                    .unwrap_or("<unknown>");
                                let _ = writeln!(
                                    out,
                                    "    - {} [inline, node: {node_name}]",
                                    variant.name
                                );
                                for field in fields {
                                    let _ =
                                        writeln!(out, "      - {}", format_field(compiled, field));
                                }
                            }
                            VariantKind::Delegate {
                                target_rule,
                                target_type,
                            } => {
                                let target_rule_name = compiled
                                    .hir
                                    .rules
                                    .get(*target_rule)
                                    .map(|r| r.name.as_str())
                                    .unwrap_or("<unknown>");
                                let target_type_name = compiled
                                    .schema
                                    .types
                                    .get(*target_type)
                                    .map(TypeDef::name)
                                    .unwrap_or("<unknown>");
                                let _ = writeln!(
                                    out,
                                    "    - {} [delegate -> {target_type_name} (rule: {target_rule_name})]",
                                    variant.name
                                );
                            }
                        }
                    }
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use clap::error::ErrorKind;
    use ehwaz::MemorySourceProvider;

    #[test]
    fn parse_generate_subcommand_and_defaults() {
        let cli = Cli::try_parse_from(["ehwaz", "generate", "mini.ehwaz", "--engine", "ll"])
            .expect("generate with required --engine should parse");
        match cli.command {
            Command::Generate(args) => {
                assert_eq!(args.input, PathBuf::from("mini.ehwaz"));
                assert_eq!(args.engine, EngineCli::Ll);
                assert_eq!(args.target, TargetCli::Rust);
                assert!(args.out.is_none());
                assert!(args.out_dir.is_none());
                assert!(args.name.is_none());
            }
            other => panic!("unexpected command: {other:?}"),
        }

        let cli = Cli::try_parse_from([
            "ehwaz",
            "generate",
            "mini.ehwaz",
            "--engine",
            "lalr",
            "--target",
            "rust",
            "--out-dir",
            "gen",
            "--name",
            "MiniLang",
        ])
        .expect("generate with all flags should parse");
        match cli.command {
            Command::Generate(args) => {
                assert_eq!(args.engine, EngineCli::Lalr);
                assert_eq!(args.target, TargetCli::Rust);
                assert_eq!(args.out_dir, Some(PathBuf::from("gen")));
                assert_eq!(args.name.as_deref(), Some("MiniLang"));
            }
            other => panic!("unexpected command: {other:?}"),
        }

        let cli = Cli::try_parse_from([
            "ehwaz",
            "generate",
            "mini.ehwaz",
            "--engine",
            "ielr",
            "--out",
            "out.rs",
        ])
        .expect("generate with --engine ielr should parse");
        match cli.command {
            Command::Generate(args) => {
                assert_eq!(args.engine, EngineCli::Ielr);
                assert_eq!(args.out, Some(PathBuf::from("out.rs")));
            }
            other => panic!("unexpected command: {other:?}"),
        }

        let missing_engine = Cli::try_parse_from(["ehwaz", "generate", "mini.ehwaz"])
            .expect_err("generate without --engine should fail");
        assert_eq!(missing_engine.kind(), ErrorKind::MissingRequiredArgument);
    }

    #[test]
    fn generate_out_and_out_dir_conflict() {
        let err = Cli::try_parse_from([
            "ehwaz",
            "generate",
            "mini.ehwaz",
            "--engine",
            "ll",
            "--out",
            "out.rs",
            "--out-dir",
            "out_dir",
        ])
        .expect_err("--out and --out-dir must conflict");
        assert_eq!(err.kind(), ErrorKind::ArgumentConflict);
    }

    #[test]
    fn parse_check_subcommand_defaults_and_comma_engines() {
        let cli = Cli::try_parse_from(["ehwaz", "check", "mini.ehwaz"])
            .expect("check with defaults should parse");
        match cli.command {
            Command::Check(args) => {
                assert_eq!(args.input, PathBuf::from("mini.ehwaz"));
                assert_eq!(args.engine, vec![CheckEngineCli::Ll, CheckEngineCli::Lalr]);
                assert_eq!(args.diagnostic_format, DiagnosticFormat::Human);
            }
            other => panic!("unexpected command: {other:?}"),
        }

        let cli = Cli::try_parse_from([
            "ehwaz",
            "check",
            "mini.ehwaz",
            "--engine",
            "lalr,ll,ielr",
            "--diagnostic-format",
            "json",
        ])
        .expect("check with comma-separated engines and json should parse");
        match cli.command {
            Command::Check(args) => {
                assert_eq!(
                    args.engine,
                    vec![
                        CheckEngineCli::Lalr,
                        CheckEngineCli::Ll,
                        CheckEngineCli::Ielr
                    ]
                );
                assert_eq!(args.diagnostic_format, DiagnosticFormat::Json);
            }
            other => panic!("unexpected command: {other:?}"),
        }

        let cli = Cli::try_parse_from(["ehwaz", "check", "mini.ehwaz", "--engine", "all"])
            .expect("check with --engine all should parse");
        match cli.command {
            Command::Check(args) => {
                assert_eq!(args.engine, vec![CheckEngineCli::All]);
                assert_eq!(
                    expand_check_engines(&args.engine),
                    vec![
                        EngineCli::Ll,
                        EngineCli::Lalr,
                        EngineCli::Ielr,
                        EngineCli::Glr,
                        EngineCli::Packrat,
                    ]
                );
            }
            other => panic!("unexpected command: {other:?}"),
        }
    }

    #[test]
    fn parse_fmt_subcommand_and_conflicts() {
        let cli = Cli::try_parse_from(["ehwaz", "fmt", "mini.ehwaz"])
            .expect("fmt with defaults should parse");
        match cli.command {
            Command::Fmt(args) => {
                assert_eq!(args.input, PathBuf::from("mini.ehwaz"));
                assert!(!args.check);
                assert!(!args.write);
                assert_eq!(args.width, 100);
            }
            other => panic!("unexpected command: {other:?}"),
        }

        let cli = Cli::try_parse_from(["ehwaz", "fmt", "mini.ehwaz", "--check", "--width", "80"])
            .expect("fmt --check --width 80 should parse");
        match cli.command {
            Command::Fmt(args) => {
                assert!(args.check);
                assert!(!args.write);
                assert_eq!(args.width, 80);
            }
            other => panic!("unexpected command: {other:?}"),
        }

        let err = Cli::try_parse_from(["ehwaz", "fmt", "mini.ehwaz", "--check", "--write"])
            .expect_err("--check and --write must conflict");
        assert_eq!(err.kind(), ErrorKind::ArgumentConflict);
    }

    #[test]
    fn parse_parse_subcommand() {
        let cli = Cli::try_parse_from(["ehwaz", "parse", "mini.ehwaz", "sample.txt"])
            .expect("parse with defaults should parse");
        match cli.command {
            Command::Parse(args) => {
                assert_eq!(args.input, PathBuf::from("mini.ehwaz"));
                assert_eq!(args.sample, PathBuf::from("sample.txt"));
                assert_eq!(args.engine, EngineCli::Ll);
                assert!(!args.tree);
                assert!(!args.recover);
            }
            other => panic!("unexpected command: {other:?}"),
        }

        let cli = Cli::try_parse_from([
            "ehwaz",
            "parse",
            "mini.ehwaz",
            "sample.txt",
            "--engine",
            "lalr",
            "--tree",
            "--recover",
        ])
        .expect("parse with all flags should parse");
        match cli.command {
            Command::Parse(args) => {
                assert_eq!(args.engine, EngineCli::Lalr);
                assert!(args.tree);
                assert!(args.recover);
            }
            other => panic!("unexpected command: {other:?}"),
        }

        let cli = Cli::try_parse_from([
            "ehwaz",
            "parse",
            "mini.ehwaz",
            "sample.txt",
            "--engine",
            "ielr",
            "--tree",
        ])
        .expect("parse with --engine ielr should parse");
        match cli.command {
            Command::Parse(args) => {
                assert_eq!(args.engine, EngineCli::Ielr);
                assert!(args.tree);
                assert!(!args.recover);
            }
            other => panic!("unexpected command: {other:?}"),
        }

        for (flag, expected) in [("glr", EngineCli::Glr), ("packrat", EngineCli::Packrat)] {
            let cli = Cli::try_parse_from([
                "ehwaz",
                "parse",
                "mini.ehwaz",
                "sample.txt",
                "--engine",
                flag,
            ])
            .expect("parse with new engine flag should parse");
            match cli.command {
                Command::Parse(args) => assert_eq!(args.engine, expected),
                other => panic!("unexpected command: {other:?}"),
            }
        }
    }

    #[test]
    fn parse_inspect_subcommand() {
        let cli = Cli::try_parse_from(["ehwaz", "inspect", "mini.ehwaz"])
            .expect("inspect with defaults should parse");
        match cli.command {
            Command::Inspect(args) => {
                assert_eq!(args.input, PathBuf::from("mini.ehwaz"));
                assert_eq!(args.engine, EngineCli::Ll);
                assert!(!args.facts);
                assert!(!args.states);
                assert!(!args.dfa);
                assert!(!args.schema);
            }
            other => panic!("unexpected command: {other:?}"),
        }

        let cli = Cli::try_parse_from([
            "ehwaz",
            "inspect",
            "mini.ehwaz",
            "--engine",
            "lalr",
            "--facts",
            "--states",
            "--dfa",
            "--schema",
        ])
        .expect("inspect with all flags should parse");
        match cli.command {
            Command::Inspect(args) => {
                assert_eq!(args.engine, EngineCli::Lalr);
                assert!(args.facts);
                assert!(args.states);
                assert!(args.dfa);
                assert!(args.schema);
            }
            other => panic!("unexpected command: {other:?}"),
        }

        let cli = Cli::try_parse_from([
            "ehwaz",
            "inspect",
            "mini.ehwaz",
            "--engine",
            "ielr",
            "--states",
        ])
        .expect("inspect with --engine ielr should parse");
        match cli.command {
            Command::Inspect(args) => {
                assert_eq!(args.engine, EngineCli::Ielr);
                assert!(args.states);
            }
            other => panic!("unexpected command: {other:?}"),
        }

        for (flag, expected) in [("glr", EngineCli::Glr), ("packrat", EngineCli::Packrat)] {
            let cli = Cli::try_parse_from([
                "ehwaz",
                "inspect",
                "mini.ehwaz",
                "--engine",
                flag,
                "--states",
            ])
            .expect("inspect with new engine flag should parse");
            match cli.command {
                Command::Inspect(args) => {
                    assert_eq!(args.engine, expected);
                    assert!(args.states);
                }
                other => panic!("unexpected command: {other:?}"),
            }
        }
    }

    #[test]
    fn helpers_derive_name_and_dedup_engines() {
        assert_eq!(
            derive_grammar_name(Some("CalcLang"), Path::new("foo/bar.ehwaz")),
            "CalcLang"
        );
        assert_eq!(
            derive_grammar_name(None, Path::new("foo/mini_lang.ehwaz")),
            "mini_lang"
        );
        assert_eq!(derive_grammar_name(None, Path::new(".")), "grammar");
        assert_eq!(
            dedup_engines(&[EngineCli::Ll, EngineCli::Lalr, EngineCli::Ll]),
            vec![EngineCli::Ll, EngineCli::Lalr]
        );
        assert_eq!(dedup_engines(&[]), vec![EngineCli::Ll, EngineCli::Lalr]);
    }

    #[test]
    fn render_inspect_covers_all_sections_for_ll_and_lalr() {
        let src = r#"
use std.ws.WHITESPACE
use std.ascii.IDENT
use std.num.UINT
skip WHITESPACE
trivia /\/\/[^\n]*/

start program = items:item*

item = stmt -> Stmt
     | "do" value:expr ";" -> DoStmt

stmt = "let" name:IDENT "=" value:expr ";"

expr = UINT          -> Lit
     | IDENT         -> Var
     > left
       left:expr "+" right:expr -> Add
"#;
        let provider = MemorySourceProvider::new();

        let ll = ehwaz::compile_source("mini", "mini.ehwaz", src, EngineKind::Ll, &provider)
            .expect("LL compile should succeed");
        let ll_out = render_inspect(
            &ll,
            InspectSections::from_args(&InspectArgs {
                input: PathBuf::from("mini.ehwaz"),
                engine: EngineCli::Ll,
                facts: false,
                states: false,
                dfa: false,
                schema: false,
            }),
        );
        assert!(ll_out.contains("== Facts =="));
        assert!(ll_out.contains("== States =="));
        assert!(ll_out.contains("engine: ll"));
        assert!(ll_out.contains("max_k:"));
        assert!(ll_out.contains("== DFA =="));
        assert!(ll_out.contains("[channel: skip]"));
        assert!(ll_out.contains("[channel: trivia]"));
        assert!(ll_out.contains("== Schema =="));
        assert!(ll_out.contains("struct Program"));
        assert!(ll_out.contains("items: Item (many)"));
        assert!(ll_out.contains("struct Stmt"));
        assert!(ll_out.contains("enum Item"));
        assert!(ll_out.contains("[delegate -> Stmt"));
        assert!(ll_out.contains("DoStmt [inline,"));
        assert!(ll_out.contains("enum Expr"));

        let lr = ehwaz::compile_source("mini", "mini.ehwaz", src, EngineKind::Lalr, &provider)
            .expect("LALR compile should succeed");
        let lr_states = render_inspect(
            &lr,
            InspectSections::from_args(&InspectArgs {
                input: PathBuf::from("mini.ehwaz"),
                engine: EngineCli::Lalr,
                facts: false,
                states: true,
                dfa: false,
                schema: false,
            }),
        );
        assert!(!lr_states.contains("== Facts =="));
        assert!(lr_states.contains("== States =="));
        assert!(lr_states.contains("engine: lalr"));
        assert!(lr_states.contains("num_states:"));
        assert!(lr_states.contains("num_terminals:"));
        assert!(lr_states.contains("num_nonterminals:"));
        assert!(lr_states.contains("productions:"));
        assert!(lr_states.contains("action:"));
        assert!(lr_states.contains("goto:"));

        let ielr = ehwaz::compile_source("mini", "mini.ehwaz", src, EngineKind::Ielr, &provider)
            .expect("IELR compile should succeed");
        let ielr_states = render_inspect(
            &ielr,
            InspectSections::from_args(&InspectArgs {
                input: PathBuf::from("mini.ehwaz"),
                engine: EngineCli::Ielr,
                facts: false,
                states: true,
                dfa: false,
                schema: false,
            }),
        );
        assert!(ielr_states.contains("engine: ielr"));
        assert!(ielr_states.contains("split_states: 0"));
    }
}
