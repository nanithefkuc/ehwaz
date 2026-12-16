pub mod analysis;
pub mod arena;
pub mod cst;
pub mod diagnostic;
pub mod emit;
pub mod engine;
pub mod hir;
pub mod interpret;
pub mod lex;
pub mod plan;
pub mod schema;
pub mod span;
pub mod stdlib;
pub mod syntax;

pub use cst::{Tree, format_sexpr};
pub use diagnostic::Diagnostics;
pub use interpret::{ParseError, ParseReport, RecoveryOptions};
pub use plan::{CompiledGrammar, EngineKind, EnginePlan, LrKind, TargetKind};
pub use span::{FsSourceProvider, MemorySourceProvider, SourceMap, SourceProvider};

pub const DEFAULT_MAX_K: u8 = 4;

pub fn compile_source(
    name: &str,
    root_path: &str,
    source: &str,
    engine: EngineKind,
    provider: &dyn SourceProvider,
) -> Result<CompiledGrammar, (SourceMap, Diagnostics)> {
    let hir = hir::lower_grammar(name, root_path, source, provider)?;
    let lex = match lex::compile_lex_plan(&hir) {
        Ok(l) => l,
        Err(d) => return Err((hir.files, d)),
    };
    let facts = analysis::compute_facts(&hir);
    let (schema, trees) = match schema::infer_schema(&hir) {
        Ok(st) => st,
        Err(d) => return Err((hir.files, d)),
    };

    let engine_plan = match compile_engine(&hir, &facts, &schema, &trees, engine) {
        Ok(ep) => ep,
        Err(d) => return Err((hir.files, d)),
    };

    Ok(CompiledGrammar {
        name: hir.name.clone(),
        hir,
        lex,
        schema,
        trees,
        engine: engine_plan,
    })
}

pub fn check_source(
    name: &str,
    root_path: &str,
    source: &str,
    engines: &[EngineKind],
    provider: &dyn SourceProvider,
) -> Result<Vec<CompiledGrammar>, (SourceMap, Diagnostics)> {
    let hir = hir::lower_grammar(name, root_path, source, provider)?;
    let lex = match lex::compile_lex_plan(&hir) {
        Ok(l) => l,
        Err(d) => return Err((hir.files, d)),
    };
    let facts = analysis::compute_facts(&hir);
    let (schema, trees) = match schema::infer_schema(&hir) {
        Ok(st) => st,
        Err(d) => return Err((hir.files, d)),
    };

    let requested = if engines.is_empty() {
        &[EngineKind::Ll, EngineKind::Lalr][..]
    } else {
        engines
    };

    let mut compiled = Vec::with_capacity(requested.len());
    let mut all_diags = Diagnostics::new();

    for &engine in requested {
        match compile_engine(&hir, &facts, &schema, &trees, engine) {
            Ok(engine_plan) => compiled.push(CompiledGrammar {
                name: hir.name.clone(),
                hir: hir.clone(),
                lex: lex.clone(),
                schema: schema.clone(),
                trees: trees.clone(),
                engine: engine_plan,
            }),
            Err(diags) => all_diags.extend(diags.into_vec()),
        }
    }

    if all_diags.has_errors() {
        Err((hir.files, all_diags))
    } else {
        Ok(compiled)
    }
}

fn compile_engine(
    hir: &hir::Hir,
    facts: &analysis::GrammarFacts,
    schema: &schema::Schema,
    trees: &schema::TreePlan,
    engine: EngineKind,
) -> Result<EnginePlan, Diagnostics> {
    match engine {
        EngineKind::Ll => {
            let ll_analysis = analysis::analyze_ll(hir, facts, DEFAULT_MAX_K)?;
            let plan = engine::ll::build_ll_plan(hir, facts, &ll_analysis, schema, trees)?;
            Ok(EnginePlan::Predictive(plan))
        }
        EngineKind::Lalr => {
            let plan = engine::lr::build_lr_plan(hir, schema, trees)?;
            Ok(EnginePlan::Lr(plan))
        }
        EngineKind::Ielr => {
            let plan = engine::lr::build_ielr_plan(hir, schema, trees)?;
            Ok(EnginePlan::Lr(plan))
        }
        EngineKind::Glr => {
            let plan = engine::lr::build_glr_plan(hir, schema, trees)?;
            Ok(EnginePlan::Glr(Box::new(plan)))
        }
        EngineKind::Packrat => {
            let plan = engine::packrat::build_packrat_plan(hir, facts, schema, trees)?;
            Ok(EnginePlan::Packrat(plan))
        }
    }
}

pub fn format_source(source: &str, width: usize) -> Result<String, Diagnostics> {
    syntax::format_grammar(source, width)
}

pub fn parse_source<'src>(
    compiled: &CompiledGrammar,
    source: &'src str,
) -> Result<cst::Tree<'src>, interpret::ParseError> {
    interpret::parse(compiled, source)
}

pub fn parse_source_recovering<'src>(
    compiled: &CompiledGrammar,
    source: &'src str,
    options: interpret::RecoveryOptions,
) -> interpret::ParseReport<'src> {
    interpret::parse_recovering(compiled, source, options)
}

pub fn emit_rust(compiled: &CompiledGrammar) -> Result<String, Diagnostics> {
    emit::rust::emit_rust(compiled)
}
