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

    let (engine_plan, warnings) = match compile_engine(&hir, &facts, &schema, &trees, engine) {
        Ok(res) => res,
        Err(d) => return Err((hir.files, d)),
    };

    Ok(CompiledGrammar {
        name: hir.name.clone(),
        hir,
        lex,
        schema,
        trees,
        engine: engine_plan,
        warnings,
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
            Ok((engine_plan, warnings)) => compiled.push(CompiledGrammar {
                name: hir.name.clone(),
                hir: hir.clone(),
                lex: lex.clone(),
                schema: schema.clone(),
                trees: trees.clone(),
                engine: engine_plan,
                warnings,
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

fn collect_unreachable_warnings(hir: &hir::Hir, facts: &analysis::GrammarFacts) -> Diagnostics {
    let mut warnings = Diagnostics::new();
    for (rid, rule) in hir.rules.iter() {
        if !facts.is_reachable(rid) {
            warnings.push(
                diagnostic::Diagnostic::warning(
                    "W_GRAMMAR_UNREACHABLE",
                    format!("rule `{}` is unreachable from start rule", rule.name),
                )
                .with_label(rule.span, "unreachable rule"),
            );
        }
    }
    warnings
}

fn compile_engine(
    hir: &hir::Hir,
    facts: &analysis::GrammarFacts,
    schema: &schema::Schema,
    trees: &schema::TreePlan,
    engine: EngineKind,
) -> Result<(EnginePlan, Diagnostics), Diagnostics> {
    match engine {
        EngineKind::Ll => {
            let mut ll_analysis = analysis::analyze_ll(hir, facts, DEFAULT_MAX_K)?;
            let warnings = std::mem::take(&mut ll_analysis.warnings);
            let plan = engine::ll::build_ll_plan(hir, facts, &ll_analysis, schema, trees)?;
            Ok((EnginePlan::Predictive(plan), warnings))
        }
        EngineKind::Lalr => {
            let plan = engine::lr::build_lr_plan(hir, schema, trees)?;
            Ok((
                EnginePlan::Lr(plan),
                collect_unreachable_warnings(hir, facts),
            ))
        }
        EngineKind::Ielr => {
            let plan = engine::lr::build_ielr_plan(hir, schema, trees)?;
            Ok((
                EnginePlan::Lr(plan),
                collect_unreachable_warnings(hir, facts),
            ))
        }
        EngineKind::Glr => {
            let plan = engine::lr::build_glr_plan(hir, schema, trees)?;
            Ok((
                EnginePlan::Glr(Box::new(plan)),
                collect_unreachable_warnings(hir, facts),
            ))
        }
        EngineKind::Packrat => {
            let plan = engine::packrat::build_packrat_plan(hir, facts, schema, trees)?;
            let warnings = plan.warnings.clone();
            Ok((EnginePlan::Packrat(plan), warnings))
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn warnings_surfaced_on_compiled_grammar_across_engines() {
        let unreachable_grammar = r#"
            use std.ws.WHITESPACE
            skip WHITESPACE
            start main = "ok" ;
            unused = "never" ;
        "#;
        for engine in [
            EngineKind::Ll,
            EngineKind::Lalr,
            EngineKind::Ielr,
            EngineKind::Glr,
            EngineKind::Packrat,
        ] {
            let compiled = compile_source(
                "warn_test",
                "warn.ehwaz",
                unreachable_grammar,
                engine,
                &MemorySourceProvider::new(),
            )
            .unwrap_or_else(|(sm, d)| panic!("compile failed: {}", d.render_human(&sm, false)));
            assert_eq!(
                compiled
                    .warnings
                    .warnings()
                    .filter(|d| d.code == "W_GRAMMAR_UNREACHABLE")
                    .count(),
                1,
                "{engine:?} should record exactly one W_GRAMMAR_UNREACHABLE"
            );
        }

        let shadowed_grammar = r#"
            use std.ws.WHITESPACE
            skip WHITESPACE
            start main = opt | "tail" ;
            opt = "head"? ;
            unused = "never" ;
        "#;
        let pk = compile_source(
            "peg_warn",
            "peg_warn.ehwaz",
            shadowed_grammar,
            EngineKind::Packrat,
            &MemorySourceProvider::new(),
        )
        .expect("packrat compiles with warnings");
        assert_eq!(
            pk.warnings
                .warnings()
                .filter(|d| d.code == "W_GRAMMAR_UNREACHABLE")
                .count(),
            1
        );
        assert!(
            pk.warnings
                .warnings()
                .any(|d| d.code == "W_PEG_SHADOWED_ARM")
        );
    }

    #[test]
    fn max_errors_zero_honored_by_all_five_interpreters() {
        let grammar = r#"
            use std.ws.WHITESPACE
            skip WHITESPACE
            start pair = "a" "b" ;
        "#;
        for engine in [
            EngineKind::Ll,
            EngineKind::Lalr,
            EngineKind::Ielr,
            EngineKind::Glr,
            EngineKind::Packrat,
        ] {
            let compiled = compile_source(
                "zero_err",
                "zero_err.ehwaz",
                grammar,
                engine,
                &MemorySourceProvider::new(),
            )
            .expect("grammar compiles");
            let report_zero =
                parse_source_recovering(&compiled, "a 🚀 c", RecoveryOptions { max_errors: 0 });
            assert!(
                report_zero.errors.is_empty(),
                "{engine:?} should return 0 errors when max_errors == 0"
            );
            let report_default =
                parse_source_recovering(&compiled, "a 🚀 c", RecoveryOptions::default());
            assert!(
                !report_default.errors.is_empty(),
                "{engine:?} should record errors under default RecoveryOptions"
            );
        }
    }
}
