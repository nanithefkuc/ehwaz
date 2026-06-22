use crate::canonical::ir::{Expr, IrDocument, Lexicon, RuleDef, TerminalDef};
use crate::util::fingerprint::fingerprint_str;
use crate::util::id::grammar_id;
use std::collections::BTreeSet;

/// Recompute the dependency graph and all fingerprints for an `IrDocument`.
///
/// This is the shared freeze point used after any pass that rewrites `Expr`
/// trees, removes rules, or changes call sites. It performs a full recompute
/// (not an incremental one) so that downstream analysis and lowering always
/// observe a consistent document.
pub fn finalize(doc: &mut IrDocument) {
    build_dependencies(doc);
    compute_fingerprints(doc);
}

fn build_dependencies(doc: &mut IrDocument) {
    let grammar_name = doc.grammar.name.clone();
    doc.dependencies.clear();

    for rule in &doc.syntax.rules {
        let mut deps = BTreeSet::new();
        collect_expr_deps(&rule.expr, &mut deps);
        doc.dependencies
            .insert(rule.id.clone(), deps.into_iter().collect());
    }

    // Lexer dependencies.
    let lexer_deps: Vec<String> = doc.lexicon.terminals.iter().map(|t| t.id.clone()).collect();
    doc.dependencies
        .insert(format!("lexer:{grammar_name}.default"), lexer_deps);
}

fn collect_expr_deps(expr: &Expr, deps: &mut BTreeSet<String>) {
    match expr.kind.as_str() {
        "terminal" | "rule" => {
            if let Some(ref_id) = &expr.ref_id {
                deps.insert(ref_id.clone());
            }
        }
        "sequence" => {
            for item in &expr.items {
                collect_expr_deps(item, deps);
            }
        }
        "alternative" => {
            for arm in &expr.arms {
                collect_expr_deps(arm, deps);
            }
        }
        "repeat" | "annotation" => {
            if let Some(body) = &expr.body {
                collect_expr_deps(body, deps);
            }
        }
        _ => {}
    }
}

fn compute_fingerprints(doc: &mut IrDocument) {
    let grammar_name = doc.grammar.name.clone();

    // Terminal fingerprints.
    for terminal in &mut doc.lexicon.terminals {
        let fingerprint = fingerprint_terminal(terminal);
        terminal.fingerprint = fingerprint.clone();
        doc.fingerprints.insert(terminal.id.clone(), fingerprint);
    }

    // Rule fingerprints.
    for rule in &mut doc.syntax.rules {
        let fingerprint = fingerprint_rule(rule);
        rule.fingerprint = fingerprint.clone();
        doc.fingerprints.insert(rule.id.clone(), fingerprint);
    }

    // Lexer fingerprint.
    let lexer_id = format!("lexer:{grammar_name}.default");
    let lexer_fingerprint = fingerprint_lexer(&doc.lexicon);
    doc.fingerprints.insert(lexer_id, lexer_fingerprint);

    // Grammar fingerprint.
    let grammar_fingerprint = fingerprint_grammar(doc);
    doc.fingerprints
        .insert(grammar_id(&grammar_name), grammar_fingerprint);
}

fn fingerprint_terminal(terminal: &TerminalDef) -> String {
    let mut data = String::new();
    data.push_str(&terminal.kind);
    if let Some(value) = &terminal.value {
        data.push_str(";value=");
        data.push_str(value);
    }
    if let Some(pattern) = &terminal.pattern {
        data.push_str(";pattern=");
        data.push_str(pattern);
    }
    for flag in &terminal.flags {
        data.push_str(";flag=");
        data.push_str(flag);
    }
    data.push_str(";priority=");
    data.push_str(&terminal.priority.to_string());
    data.push_str(";skip=");
    data.push_str(&terminal.skip.to_string());
    data.push_str(";anonymous=");
    data.push_str(&terminal.anonymous.to_string());
    fingerprint_str(data)
}

fn fingerprint_rule(rule: &RuleDef) -> String {
    let mut data = String::new();
    data.push_str(&rule.name);
    data.push(';');
    append_expr_fingerprint(&rule.expr, &mut data);
    fingerprint_str(data)
}

fn append_expr_fingerprint(expr: &Expr, data: &mut String) {
    data.push_str(&expr.kind);
    data.push(':');
    if let Some(ref_id) = &expr.ref_id {
        data.push_str(ref_id);
    }
    for item in &expr.items {
        data.push('[');
        append_expr_fingerprint(item, data);
        data.push(']');
    }
    for arm in &expr.arms {
        data.push('(');
        append_expr_fingerprint(arm, data);
        data.push(')');
    }
    if let Some(body) = &expr.body {
        data.push('{');
        append_expr_fingerprint(body, data);
        data.push('}');
    }
    if let Some(annotation) = &expr.annotation {
        data.push_str(";ann=");
        data.push_str(&annotation.name);
        for arg in &annotation.args {
            data.push_str(";arg=");
            data.push_str(arg);
        }
    }
    data.push_str(";min=");
    data.push_str(&expr.min.to_string());
    data.push_str(";max=");
    data.push_str(
        &expr
            .max
            .map(|m| m.to_string())
            .unwrap_or_else(|| "null".to_string()),
    );
}

fn fingerprint_lexer(lexicon: &Lexicon) -> String {
    let mut data = String::new();
    data.push_str(&lexicon.match_policy.primary);
    data.push(';');
    data.push_str(&lexicon.match_policy.tie_breaker);
    for terminal in &lexicon.terminals {
        data.push_str(";term=");
        data.push_str(&terminal.fingerprint);
    }
    for skip in &lexicon.skip {
        data.push_str(";skip=");
        data.push_str(skip);
    }
    fingerprint_str(data)
}

fn fingerprint_grammar(doc: &IrDocument) -> String {
    let mut data = String::new();
    data.push_str(&doc.grammar.name);
    data.push_str(";version=");
    data.push_str(&doc.grammar.version.to_string());

    for import in &doc.imports {
        data.push_str(";import=");
        data.push_str(&import.source);
    }

    for (id, symbol) in &doc.symbols {
        data.push_str(";symbol=");
        data.push_str(id);
        data.push(':');
        data.push_str(&symbol.kind);
    }

    for terminal in &doc.lexicon.terminals {
        data.push_str(";terminal=");
        data.push_str(&terminal.fingerprint);
    }

    for rule in &doc.syntax.rules {
        data.push_str(";rule=");
        data.push_str(&rule.fingerprint);
    }

    fingerprint_str(data)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::canonical::ir::{IrDocument, Lexicon, RuleDef, TerminalDef};

    #[test]
    fn finalize_recomputes_rule_fingerprint_after_expr_change() {
        let mut doc = IrDocument::new("Test");
        doc.lexicon = Lexicon::default_policy();
        doc.lexicon.terminals.push(TerminalDef {
            id: "term:Test.NUMBER".to_string(),
            kind: "regex".to_string(),
            pattern: Some("[0-9]+".to_string()),
            fingerprint: String::new(),
            ..Default::default()
        });
        doc.syntax.rules.push(RuleDef {
            id: "rule:Test.expr".to_string(),
            uid: None,
            name: "expr".to_string(),
            expr: Expr::terminal("expr:Test.expr.t1", "term:Test.NUMBER"),
            fingerprint: String::new(),
            annotations: Vec::new(),
            expect_message: None,
        });

        finalize(&mut doc);

        let rule_fp = doc.fingerprints.get("rule:Test.expr").unwrap();
        assert!(!rule_fp.is_empty());
        assert_eq!(&doc.syntax.rules[0].fingerprint, rule_fp);
        assert!(
            doc.dependencies
                .get("rule:Test.expr")
                .unwrap()
                .contains(&"term:Test.NUMBER".to_string())
        );
    }

    #[test]
    fn finalize_clears_old_dependencies() {
        let mut doc = IrDocument::new("Test");
        doc.dependencies.insert(
            "rule:Test.old".to_string(),
            vec!["term:Test.OLD".to_string()],
        );
        doc.syntax.rules.push(RuleDef {
            id: "rule:Test.new".to_string(),
            uid: None,
            name: "new".to_string(),
            expr: Expr::empty("expr:Test.new.e1"),
            fingerprint: String::new(),
            annotations: Vec::new(),
            expect_message: None,
        });

        finalize(&mut doc);

        assert!(!doc.dependencies.contains_key("rule:Test.old"));
        assert!(doc.dependencies.contains_key("rule:Test.new"));
    }
}
