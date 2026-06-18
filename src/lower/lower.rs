use crate::canonical::ir::{
    Decision, Expr, IrDocument, ParserOp, ParserOpArm, ParserSection, ParserStrategy, ParserUnit,
    RuleDef,
};
use crate::util::fingerprint::fingerprint_str;
use std::collections::{BTreeMap, BTreeSet};

/// Lowering: transforms Analyzed IR into Executable Parser IR.
pub struct Lowerer;

impl Lowerer {
    pub fn new() -> Self {
        Self
    }

    pub fn lower(&self, mut ir: IrDocument) -> IrDocument {
        let decision_map = build_decision_map(&ir.analysis.decisions);

        let mut units = Vec::new();
        let mut empty_rules = BTreeSet::new();

        for rule in &ir.syntax.rules {
            let body = lower_rule(rule, &decision_map, &ir);
            if body.is_empty() {
                empty_rules.insert(rule.id.clone());
            }

            units.push(ParserUnit {
                id: format!("parsefn:{}", rule.id.trim_start_matches("rule:")),
                rule: rule.id.clone(),
                body,
                fingerprint: String::new(),
            });
        }

        if !empty_rules.is_empty() {
            for unit in &mut units {
                unit.body = prune_empty_rule_calls(&unit.body, &empty_rules);
            }
        }

        for unit in &mut units {
            unit.fingerprint = fingerprint_ops(&unit.body);
        }

        ir.parser = ParserSection {
            strategy: ParserStrategy {
                family: "recursive_descent".to_string(),
                lookahead_k: ir.analysis.grammar_class.effective_k.max(1),
            },
            units,
        };

        // Add parser unit fingerprints.
        for unit in &ir.parser.units {
            ir.fingerprints
                .insert(unit.id.clone(), unit.fingerprint.clone());
        }

        ir
    }
}

impl Default for Lowerer {
    fn default() -> Self {
        Self::new()
    }
}

fn build_decision_map(decisions: &[Decision]) -> BTreeMap<String, &Decision> {
    decisions.iter().map(|d| (d.expr.clone(), d)).collect()
}

fn lower_rule(
    rule: &RuleDef,
    decision_map: &BTreeMap<String, &Decision>,
    ir: &IrDocument,
) -> Vec<ParserOp> {
    let body_ops = lower_expr(&rule.expr, decision_map, ir);
    if body_ops.is_empty() {
        return Vec::new();
    }

    let mut body = Vec::new();
    body.push(ParserOp::start_node(rule.name.clone()));
    body.extend(body_ops);
    body.push(ParserOp::finish_node());
    body
}

fn prune_empty_rule_calls(ops: &[ParserOp], empty_rules: &BTreeSet<String>) -> Vec<ParserOp> {
    let mut out = Vec::new();

    for op in ops {
        if op.op == "call"
            && op
                .rule
                .as_ref()
                .is_some_and(|rule_id| empty_rules.contains(rule_id))
        {
            continue;
        }

        let mut rewritten = op.clone();
        if !rewritten.arms.is_empty() {
            rewritten.arms = rewritten
                .arms
                .iter()
                .map(|arm| ParserOpArm {
                    when: arm.when.clone(),
                    do_ops: prune_empty_rule_calls(&arm.do_ops, empty_rules),
                })
                .collect();
        }

        out.push(rewritten);
    }

    out
}

fn lower_expr(
    expr: &Expr,
    decision_map: &BTreeMap<String, &Decision>,
    ir: &IrDocument,
) -> Vec<ParserOp> {
    match expr.kind.as_str() {
        "empty" => Vec::new(),
        "terminal" => {
            let ref_id = expr.ref_id.as_ref().expect("terminal ref missing");
            vec![ParserOp::match_token(ref_id.clone())]
        }
        "rule" => {
            let ref_id = expr.ref_id.as_ref().expect("rule ref missing");
            vec![ParserOp::call(ref_id.clone())]
        }
        "sequence" => {
            let mut ops = Vec::new();
            for item in &expr.items {
                ops.extend(lower_expr(item, decision_map, ir));
            }
            ops
        }
        "alternative" => lower_alternative(expr, decision_map, ir),
        "repeat" => lower_repeat(expr, decision_map, ir),
        "annotation" => expr
            .body
            .as_ref()
            .map(|body| lower_expr(body, decision_map, ir))
            .unwrap_or_default(),
        _ => Vec::new(),
    }
}

fn lower_alternative(
    expr: &Expr,
    decision_map: &BTreeMap<String, &Decision>,
    ir: &IrDocument,
) -> Vec<ParserOp> {
    let decision = decision_map
        .get(&expr.id)
        .expect("missing decision for alternative");

    let mut arms = Vec::new();
    let mut expected = BTreeSet::new();

    for arm in &decision.arms {
        let arm_ops = lower_expr(
            find_expr_by_id(&expr.arms, &arm.expr).expect("missing alternative arm expr"),
            decision_map,
            ir,
        );
        arms.push(ParserOpArm {
            when: arm.lookahead.clone(),
            do_ops: arm_ops,
        });
        for tokens in &arm.lookahead {
            for token in tokens {
                expected.insert(token.clone());
            }
        }
    }

    let expected: Vec<String> = expected.into_iter().collect();
    let message = format!("Expected one of: {}", expected.join(", "));

    let choice_op = ParserOp::choice(decision.id.clone(), arms, expected.clone(), message.clone());

    if should_omit_choice_error(decision, ir) {
        vec![choice_op]
    } else {
        vec![choice_op, ParserOp::error(expected, message)]
    }
}

fn should_omit_choice_error(decision: &Decision, ir: &IrDocument) -> bool {
    if ir
        .analysis
        .diagnostics
        .iter()
        .any(|d| d.severity == "error")
    {
        return false;
    }

    // If any arm has epsilon lookahead, the choice is nullable-open.
    if decision
        .arms
        .iter()
        .any(|arm| arm.lookahead.iter().any(|seq| seq.is_empty()))
    {
        return false;
    }

    let all_terminals: BTreeSet<String> = ir
        .lexicon
        .terminals
        .iter()
        .map(|terminal| terminal.id.clone())
        .collect();

    if all_terminals.is_empty() {
        return false;
    }

    let mut coverage = BTreeSet::new();
    for arm in &decision.arms {
        for seq in &arm.lookahead {
            for token_id in seq {
                coverage.insert(token_id.clone());
            }
        }
    }

    coverage == all_terminals
}

fn lower_repeat(
    expr: &Expr,
    decision_map: &BTreeMap<String, &Decision>,
    ir: &IrDocument,
) -> Vec<ParserOp> {
    let body = expr.body.as_ref().expect("repeat body missing");
    let decision = decision_map
        .get(&expr.id)
        .expect("missing decision for repeat");

    let do_ops = lower_expr(body, decision_map, ir);

    // Optional is a repeat with min == 0 and max == 1.
    let is_optional = expr.min == 0 && expr.max == Some(1);

    let when: Vec<Vec<String>> = decision
        .arms
        .first()
        .map(|arm| arm.lookahead.clone())
        .unwrap_or_default();

    if is_optional {
        vec![ParserOp::optional(decision.id.clone(), when, do_ops)]
    } else {
        vec![ParserOp::repeat(
            decision.id.clone(),
            expr.min,
            expr.max,
            when,
            do_ops,
        )]
    }
}

fn find_expr_by_id<'a>(exprs: &'a [Expr], id: &str) -> Option<&'a Expr> {
    exprs.iter().find(|e| e.id == id)
}

fn fingerprint_ops(ops: &[ParserOp]) -> String {
    let mut data = String::new();
    for op in ops {
        append_op_fingerprint(op, &mut data);
    }
    fingerprint_str(data)
}

fn append_op_fingerprint(op: &ParserOp, data: &mut String) {
    data.push_str(&op.op);
    data.push(':');
    if let Some(terminal) = &op.terminal {
        data.push_str(terminal);
    }
    if let Some(rule) = &op.rule {
        data.push_str(rule);
    }
    if let Some(decision) = &op.decision {
        data.push_str(decision);
    }
    if let Some(node) = &op.node {
        data.push_str(node);
    }
    if let Some(message) = &op.message {
        data.push_str(message);
    }
    for arm in &op.arms {
        data.push('[');
        for when in &arm.when {
            data.push_str("when=");
            data.push_str(&when.join(","));
        }
        for do_op in &arm.do_ops {
            append_op_fingerprint(do_op, data);
        }
        data.push(']');
    }
    data.push(';');
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::analyze::analyzer::Analyzer;
    use crate::canonical::canonicalizer::Canonicalizer;
    use crate::canonical::ir::Expr;
    use crate::parser::parser::Parser;

    fn lower(source: &str) -> IrDocument {
        let surface = Parser::new().parse(source).unwrap();
        let ir = Canonicalizer::new("test.ehwaz", source)
            .canonicalize(surface)
            .unwrap();
        let ir = Analyzer::new().analyze(ir);
        Lowerer::new().lower(ir)
    }

    fn canonicalize_analyze(source: &str) -> IrDocument {
        let surface = Parser::new().parse(source).unwrap();
        let ir = Canonicalizer::new("test.ehwaz", source)
            .canonicalize(surface)
            .unwrap();
        Analyzer::new().analyze(ir)
    }

    #[test]
    fn lower_simple_rule() {
        let source = "%grammar Test; %start expr; expr = NUMBER; NUMBER = /[0-9]+/;";
        let ir = lower(source);
        assert_eq!(ir.parser.units.len(), 1);
        assert_eq!(ir.parser.units[0].body.len(), 3); // start_node, match_token, finish_node
        assert_eq!(ir.parser.units[0].body[1].op, "match_token");
    }

    #[test]
    fn lower_alternative() {
        let source = "%grammar Test; %start expr; expr = NUMBER | STRING; NUMBER = /[0-9]+/; STRING = /\".*/;";
        let ir = lower(source);
        let unit = &ir.parser.units[0];
        assert!(unit.body.iter().any(|op| op.op == "choice"));
    }

    #[test]
    fn pass_l2_omits_redundant_error_for_full_coverage_choice() {
        let source = "%grammar Test; %start expr; expr = \"a\" | \"b\";";
        let ir = lower(source);
        let unit = ir
            .parser
            .units
            .iter()
            .find(|u| u.rule == "rule:Test.expr")
            .expect("expr unit missing");

        assert!(unit.body.iter().any(|op| op.op == "choice"));
        assert!(!unit.body.iter().any(|op| op.op == "error"));
    }

    #[test]
    fn pass_l2_keeps_error_when_terminal_set_is_not_fully_covered() {
        let source = "%grammar Test; %start expr; expr = \"a\" | \"b\"; EXTRA = /x/;";
        let ir = lower(source);
        let unit = ir
            .parser
            .units
            .iter()
            .find(|u| u.rule == "rule:Test.expr")
            .expect("expr unit missing");

        assert!(unit.body.iter().any(|op| op.op == "choice"));
        assert!(unit.body.iter().any(|op| op.op == "error"));
    }

    #[test]
    fn lower_repeat() {
        let source = "%grammar Test; %start list; list = item (\",\" item)*; item = NUMBER; NUMBER = /[0-9]+/;";
        let ir = lower(source);
        let unit = ir
            .parser
            .units
            .iter()
            .find(|u| u.rule == "rule:Test.list")
            .unwrap();
        assert!(unit.body.iter().any(|op| op.op == "repeat"));
    }

    #[test]
    fn pass_l3_empty_rule_has_no_node_wrappers_and_callers_skip_call() {
        let source = "%grammar Test; %start s; s = t; t = NUMBER; NUMBER = /[0-9]+/;";
        let mut ir = canonicalize_analyze(source);

        let t_rule = ir
            .syntax
            .rules
            .iter_mut()
            .find(|rule| rule.name == "t")
            .expect("t rule missing");
        t_rule.expr = Expr::empty("expr:test:t_empty");

        let lowered = Lowerer::new().lower(ir);
        let t_unit = lowered
            .parser
            .units
            .iter()
            .find(|unit| unit.rule == "rule:Test.t")
            .expect("t parser unit missing");
        assert!(t_unit.body.is_empty());

        let s_unit = lowered
            .parser
            .units
            .iter()
            .find(|unit| unit.rule == "rule:Test.s")
            .expect("s parser unit missing");
        assert!(!s_unit.body.iter().any(|op| op.op == "call"));
    }
}
