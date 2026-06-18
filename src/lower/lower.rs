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
        for rule in &ir.syntax.rules {
            let body = lower_rule(rule, &decision_map, &ir);
            let fingerprint = fingerprint_ops(&body);

            units.push(ParserUnit {
                id: format!("parsefn:{}", rule.id.trim_start_matches("rule:")),
                rule: rule.id.clone(),
                body,
                fingerprint,
            });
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
    let mut body = Vec::new();

    // CST: start a node for this rule.
    body.push(ParserOp::start_node(rule.name.clone()));

    // Lower the rule expression.
    body.extend(lower_expr(&rule.expr, decision_map, ir));

    // CST: finish the node.
    body.push(ParserOp::finish_node());

    body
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
            vec![
                ParserOp::emit_token(ref_id.clone()),
                ParserOp::expect(ref_id.clone()),
            ]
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
    use crate::parser::parser::Parser;

    fn lower(source: &str) -> IrDocument {
        let surface = Parser::new().parse(source).unwrap();
        let ir = Canonicalizer::new("test.ehwaz", source)
            .canonicalize(surface)
            .unwrap();
        let ir = Analyzer::new().analyze(ir);
        Lowerer::new().lower(ir)
    }

    #[test]
    fn lower_simple_rule() {
        let source = "%grammar Test; %start expr; expr = NUMBER; NUMBER = /[0-9]+/;";
        let ir = lower(source);
        assert_eq!(ir.parser.units.len(), 1);
        assert_eq!(ir.parser.units[0].body.len(), 4); // start_node, emit_token, expect, finish_node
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
}
