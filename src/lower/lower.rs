use crate::canonical::ir::{
    Ast, Decision, Expr, IrDocument, ParserFamily, ParserOp, ParserOpArm, ParserSection,
    ParserStrategy, ParserUnit, RuleDef,
};
use crate::util::fingerprint::fingerprint_str;
use crate::util::uid::{self, generate_uid};
use std::collections::{BTreeMap, BTreeSet};

/// Lowering: transforms Analyzed IR into Executable Parser IR.
pub struct Lowerer;

impl Lowerer {
    pub fn new() -> Self {
        Self
    }

    pub fn lower(&self, ir: IrDocument) -> IrDocument {
        self.lower_internal(ir, true)
    }

    /// Lower without running optimization passes (L1..L4).
    pub fn lower_without_passes(&self, ir: IrDocument) -> IrDocument {
        self.lower_internal(ir, false)
    }

    fn lower_internal(&self, mut ir: IrDocument, run_passes: bool) -> IrDocument {
        // LALR(1) grammars: the LR tables in `ir.lr` are the source of truth
        // for the generated parser. The lowerer skips recursive-descent
        // `ParserOp` lowering (and the LL-specific L1..L4 passes) entirely;
        // it just records the strategy so the backend knows to emit a
        // table-driven driver instead of `emit_ops`. The actual tables were
        // built by `src/lr` during analysis and are left untouched here.
        if ir.grammar.parser_type.family == ParserFamily::Lalr {
            ir.parser = ParserSection {
                uid: Some(generate_uid(
                    uid::UID_PREFIX_LEXER,
                    &format!("lexer:{}", ir.grammar.name),
                )),
                strategy: ParserStrategy {
                    family: "lalr".to_string(),
                    lookahead_k: 1,
                },
                units: Vec::new(),
            };
            return ir;
        }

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
                uid: Some(generate_uid(
                    uid::UID_PREFIX_PARSEFN,
                    &format!("parsefn:{}", rule.id),
                )),
                rule: rule.id.clone(),
                body,
                fingerprint: String::new(),
            });
        }

        if run_passes && !empty_rules.is_empty() {
            for unit in &mut units {
                unit.body = prune_empty_rule_calls(&unit.body, &empty_rules);
            }
        }

        if run_passes {
            collapse_adjacent_cst_nodes(&mut units, &ir.ast);
        }

        if run_passes {
            inline_trivial_rules(&mut units, &mut ir.ast);
        }

        for unit in &mut units {
            unit.fingerprint = fingerprint_ops(&unit.body);
        }

        ir.parser = ParserSection {
            uid: Some(generate_uid(
                uid::UID_PREFIX_LEXER,
                &format!("lexer:{}", ir.grammar.name),
            )),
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
    // Pratt-marked rules are lowered as a single `pratt` op that references
    // the atom rule. The backend generates a precedence-climbing loop from
    // the operator table in `ir.ast.op_groups`.
    if ir.ast.pratt_rules.contains(&rule.name) {
        if let Some(atom_rule_id) = extract_pratt_atom_rule(&rule.expr) {
            let is_inlined = ir.ast.inlined_rules.contains(&rule.name);
            let mut body = Vec::new();
            if !is_inlined {
                body.push(ParserOp::start_node(rule.name.clone()));
            }
            body.push(ParserOp {
                op: "pratt".to_string(),
                rule: Some(atom_rule_id),
                ..Default::default()
            });
            if !is_inlined {
                body.push(ParserOp::finish_node());
            }
            return body;
        }
        // Malformed pratt rule (no recognizable atom): fall through to normal
        // lowering. The analyzer should have warned, but we don't panic here.
    }

    let mut body_ops = lower_expr(&rule.expr, decision_map, ir);
    if body_ops.is_empty() {
        return Vec::new();
    }

    let is_inlined = ir.ast.inlined_rules.contains(&rule.name);

    if let Some(custom_msg) = &rule.expect_message {
        body_ops = override_error_messages(body_ops, custom_msg);
    }

    let mut body = Vec::new();
    if !is_inlined {
        body.push(ParserOp::start_node(rule.name.clone()));
    }
    body.extend(body_ops);
    if !is_inlined {
        body.push(ParserOp::finish_node());
    }
    body
}

/// Extract the atom rule ID from a pratt rule's expression.
///
/// A pratt rule is expected to have the shape `atom (op atom)*`, i.e. a
/// sequence (or bare rule reference) whose first item is a rule reference.
/// Returns the referenced rule ID, or `None` if the shape doesn't match.
fn extract_pratt_atom_rule(expr: &Expr) -> Option<String> {
    match expr.kind.as_str() {
        "rule" => expr.ref_id.clone(),
        "sequence" => expr.items.first().and_then(|first| {
            if first.kind == "rule" {
                first.ref_id.clone()
            } else {
                None
            }
        }),
        // Labels wrapping a rule reference: `atom:primary_expr`.
        "annotation"
            if expr
                .annotation
                .as_ref()
                .is_some_and(|a| a.name == "label") =>
        {
            expr.body.as_ref().and_then(|body| {
                if body.kind == "rule" {
                    body.ref_id.clone()
                } else {
                    None
                }
            })
        }
        _ => None,
    }
}

/// Recursively override any "error" or choice messages with the custom @expect message.
/// This ensures custom diagnostics apply to parse failures within (or at the top of) the annotated rule.
fn override_error_messages(mut ops: Vec<ParserOp>, msg: &str) -> Vec<ParserOp> {
    for op in &mut ops {
        if op.op == "error" || op.op == "choice" {
            if op.message.is_some() {
                op.message = Some(msg.to_string());
            }
        }
        for arm in &mut op.arms {
            arm.do_ops = override_error_messages(std::mem::take(&mut arm.do_ops), msg);
        }
    }
    ops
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
        "annotation" => {
            let ann = expr.annotation.as_ref();
            match ann.map(|a| a.name.as_str()) {
                Some("label") => {
                    let field_name = ann
                        .and_then(|a| a.args.first())
                        .cloned()
                        .unwrap_or_default();
                    let mut ops = vec![ParserOp::start_field(field_name)];
                    if let Some(body) = &expr.body {
                        ops.extend(lower_expr(body, decision_map, ir));
                    }
                    ops.push(ParserOp::finish_field());
                    ops
                }
                Some("op") => {
                    let group = ann.and_then(|a| a.args.first()).cloned();
                    let mut ops = vec![ParserOp::emit_op(group)];
                    if let Some(body) = &expr.body {
                        ops.extend(lower_expr(body, decision_map, ir));
                    }
                    ops
                }
                _ => expr
                    .body
                    .as_ref()
                    .map(|body| lower_expr(body, decision_map, ir))
                    .unwrap_or_default(),
            }
        }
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

fn collapse_adjacent_cst_nodes(units: &mut Vec<ParserUnit>, ast: &Ast) {
    loop {
        let incoming_calls = build_incoming_call_counts(units);
        let mut collapse: Option<(usize, usize)> = None;

        for (caller_idx, caller) in units.iter().enumerate() {
            if caller.body.len() != 3 {
                continue;
            }

            let start_node = &caller.body[0];
            let call = &caller.body[1];
            let finish_node = &caller.body[2];

            if start_node.op != "start_node" || call.op != "call" || finish_node.op != "finish_node"
            {
                continue;
            }

            let Some(callee_rule_id) = call.rule.as_ref() else {
                continue;
            };

            if callee_rule_id == &caller.rule {
                continue;
            }

            if incoming_calls.get(callee_rule_id).copied().unwrap_or(0) != 1 {
                continue;
            }

            let Some(callee_idx) = units.iter().position(|unit| unit.rule == *callee_rule_id)
            else {
                continue;
            };

            if callee_idx == caller_idx {
                continue;
            }

            let callee = &units[callee_idx];
            if callee.body.len() < 2 {
                continue;
            }
            if callee.body.first().is_none_or(|op| op.op != "start_node")
                || callee.body.last().is_none_or(|op| op.op != "finish_node")
            {
                continue;
            }

            let inner_ops = &callee.body[1..callee.body.len() - 1];
            if contains_op(inner_ops, "choice") {
                continue;
            }

            // AST guard: a callee with an AST node carrying fields would lose
            // those fields when its `start_node`/`finish_node` wrapper is
            // replaced by the caller's, so skip it.
            if let Some(node) = ast.nodes.iter().find(|n| &n.source_rule == callee_rule_id) {
                if !node.fields.is_empty() {
                    continue;
                }
            }

            collapse = Some((caller_idx, callee_idx));
            break;
        }

        let Some((caller_idx, callee_idx)) = collapse else {
            break;
        };

        let caller_start = units[caller_idx].body[0].clone();
        let caller_finish = units[caller_idx].body[2].clone();
        let callee_inner = units[callee_idx].body[1..units[callee_idx].body.len() - 1].to_vec();

        let mut rewritten = Vec::new();
        rewritten.push(caller_start);
        rewritten.extend(callee_inner);
        rewritten.push(caller_finish);
        units[caller_idx].body = rewritten;

        units.remove(callee_idx);
    }
}

fn build_incoming_call_counts(units: &[ParserUnit]) -> BTreeMap<String, usize> {
    let mut counts = BTreeMap::new();
    for unit in units {
        count_calls_in_ops(&unit.body, &mut counts);
    }
    counts
}

fn count_calls_in_ops(ops: &[ParserOp], counts: &mut BTreeMap<String, usize>) {
    for op in ops {
        if op.op == "call" {
            if let Some(rule_id) = &op.rule {
                *counts.entry(rule_id.clone()).or_insert(0) += 1;
            }
        }

        for arm in &op.arms {
            count_calls_in_ops(&arm.do_ops, counts);
        }
    }
}

fn contains_op(ops: &[ParserOp], target: &str) -> bool {
    for op in ops {
        if op.op == target {
            return true;
        }

        for arm in &op.arms {
            if contains_op(&arm.do_ops, target) {
                return true;
            }
        }
    }

    false
}

/// L5: inline trivial wrapper rules into their sole caller.
///
/// A rule is eligible when:
/// - it has exactly one incoming call site,
/// - its body is `[start_node, <flat ops...>, finish_node]` (or just `<flat
///   ops...>` when `@inline`d) where the flat ops contain no `choice`,
///   `start_field`, or `finish_field`, and
/// - it has no AST node with fields (those would be lost by inlining).
///
/// When inlined, the callee's `start_node`/`finish_node` are dropped and its
/// inner ops are spliced into the caller at the call site. If the callee has an
/// AST node without fields, its `source_rule` is rewritten to the caller's rule
/// id so the AST shape is preserved.
fn inline_trivial_rules(units: &mut Vec<ParserUnit>, ast: &mut Ast) {
    loop {
        let incoming_calls = build_incoming_call_counts(units);
        let mut inline: Option<(usize, usize)> = None;

        for (callee_idx, callee) in units.iter().enumerate() {
            let callee_rule_id = callee.rule.clone();

            if incoming_calls.get(&callee_rule_id).copied().unwrap_or(0) != 1 {
                continue;
            }

            let callee_short_name = callee_rule_id
                .rsplit_once('.')
                .map(|(_, n)| n)
                .unwrap_or(&callee_rule_id);
            let is_inlined = ast.inlined_rules.contains(callee_short_name);

            // Determine the inner ops (between start_node/finish_node, or the
            // whole body when @inline suppresses the wrapper).
            let inner_ops: &[ParserOp] = if is_inlined {
                callee.body.as_slice()
            } else {
                if callee.body.len() < 2 {
                    continue;
                }
                if callee.body.first().is_none_or(|op| op.op != "start_node")
                    || callee.body.last().is_none_or(|op| op.op != "finish_node")
                {
                    continue;
                }
                &callee.body[1..callee.body.len() - 1]
            };
            if contains_op(inner_ops, "choice")
                || contains_op(inner_ops, "start_field")
                || contains_op(inner_ops, "finish_field")
                || contains_op(inner_ops, "pratt")
            {
                continue;
            }

            // AST guard: a callee with an AST node carrying fields would lose
            // those fields when its `start_node`/`finish_node` wrapper is
            // dropped, so skip it.
            if let Some(node) = ast.nodes.iter().find(|n| n.source_rule == callee_rule_id) {
                if !node.fields.is_empty() {
                    continue;
                }
            }

            // Find the sole caller. A caller is any unit whose body contains a
            // `call(callee_rule_id)` op (recursively). The caller must differ
            // from the callee (no self-inlining).
            let caller_idx = units.iter().enumerate().find(|(idx, unit)| {
                *idx != callee_idx && contains_call(&unit.body, &callee_rule_id)
            });

            let Some((caller_idx, _)) = caller_idx else {
                continue;
            };

            // Don't inline away the sole remaining unit.
            if units.len() == 1 {
                continue;
            }

            inline = Some((caller_idx, callee_idx));
            break;
        }

        let Some((caller_idx, callee_idx)) = inline else {
            break;
        };

        let callee_rule_id = units[callee_idx].rule.clone();
        let caller_rule_id = units[caller_idx].rule.clone();
        let is_inlined = {
            let short = callee_rule_id
                .rsplit_once('.')
                .map(|(_, n)| n)
                .unwrap_or(&callee_rule_id);
            ast.inlined_rules.contains(short)
        };
        let callee_body = units[callee_idx].body.clone();
        let inner_ops: Vec<ParserOp> = if is_inlined {
            callee_body
        } else {
            callee_body[1..callee_body.len() - 1].to_vec()
        };

        // Splice the callee's inner ops into the caller at the call site.
        let caller_body = std::mem::take(&mut units[caller_idx].body);
        units[caller_idx].body = splice_call(&caller_body, &callee_rule_id, &inner_ops);

        // Preserve AST node identity: if the callee had a field-less AST node,
        // repoint it at the caller's rule so `cst_to_ast` still produces it.
        if let Some(node) = ast
            .nodes
            .iter_mut()
            .find(|n| n.source_rule == callee_rule_id)
        {
            node.source_rule = caller_rule_id.clone();
        }

        units.remove(callee_idx);
    }
}

/// Recursively check whether `ops` contains a `call(rule_id)` op.
fn contains_call(ops: &[ParserOp], rule_id: &str) -> bool {
    for op in ops {
        if op.op == "call" && op.rule.as_deref() == Some(rule_id) {
            return true;
        }
        for arm in &op.arms {
            if contains_call(&arm.do_ops, rule_id) {
                return true;
            }
        }
    }
    false
}

/// Recursively replace the first `call(rule_id)` op with `inner_ops`, returning a
/// new op vector. Returns `None` if no call site was found.
fn splice_call(ops: &[ParserOp], rule_id: &str, inner_ops: &[ParserOp]) -> Vec<ParserOp> {
    let mut out = Vec::new();
    let mut spliced = false;
    for op in ops {
        if !spliced && op.op == "call" && op.rule.as_deref() == Some(rule_id) {
            out.extend(inner_ops.iter().cloned());
            spliced = true;
            continue;
        }
        let mut rewritten = op.clone();
        if !rewritten.arms.is_empty() {
            for arm in &mut rewritten.arms {
                if !spliced && contains_call(&arm.do_ops, rule_id) {
                    arm.do_ops = splice_call(&arm.do_ops, rule_id, inner_ops);
                    spliced = true;
                }
            }
        }
        out.push(rewritten);
    }
    out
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
    if let Some(field) = &op.field {
        data.push_str(field);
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
        let source = "%grammar Test; %start s; s = t; t = NUMBER NUMBER; NUMBER = /[0-9]+/;";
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

    #[test]
    fn pass_l4_collapses_single_use_wrapper_unit() {
        let source = "%grammar Test; %start s; s = t; t = NUMBER; NUMBER = /[0-9]+/;";
        let ir = lower(source);

        assert!(!ir.parser.units.iter().any(|u| u.rule == "rule:Test.t"));

        let s_unit = ir
            .parser
            .units
            .iter()
            .find(|u| u.rule == "rule:Test.s")
            .expect("s parser unit missing");
        assert!(!s_unit.body.iter().any(|op| op.op == "call"));
        assert!(s_unit.body.iter().any(|op| op.op == "match_token"));
    }
    #[test]
    fn label_emits_start_field_and_finish_field() {
        let source = r#"
%grammar Test
%start expr
%skip WHITESPACE

@import std.NUMBER
@import std.WHITESPACE

expr = left:term (op:("+" | "-") right:term)*
term = NUMBER
"#;
        let ir = lower(source);
        let expr_unit = ir
            .parser
            .units
            .iter()
            .find(|u| u.rule == "rule:Test.expr")
            .expect("expr unit missing");

        // Should contain start_field("left") and finish_field
        assert!(
            expr_unit.body.iter().any(|op| op.op == "start_field"),
            "expr should have start_field ops"
        );
        assert!(
            expr_unit.body.iter().any(|op| op.op == "finish_field"),
            "expr should have finish_field ops"
        );

        // Check that the left field is named correctly
        let left_start = expr_unit
            .body
            .iter()
            .find(|op| op.op == "start_field" && op.field.as_deref() == Some("left"));
        assert!(left_start.is_some(), "should have start_field for 'left'");
    }

    /// Recursively search for an op with the given name in a ParserOp tree.
    fn find_op<'a>(ops: &'a [ParserOp], target: &str) -> Option<&'a ParserOp> {
        for op in ops {
            if op.op == target {
                return Some(op);
            }
            for arm in &op.arms {
                if let Some(found) = find_op(&arm.do_ops, target) {
                    return Some(found);
                }
            }
        }
        None
    }

    #[test]
    fn op_annotation_emits_emit_op() {
        let source = r#"
%grammar Test
%start expr
%skip WHITESPACE

@import std.NUMBER
@import std.WHITESPACE

%op { infix { "+": Add } }
expr = term ("+"@op term)*
term = NUMBER
"#;
        let ir = lower(source);
        let expr_unit = ir
            .parser
            .units
            .iter()
            .find(|u| u.rule == "rule:Test.expr")
            .expect("expr unit missing");

        let emit_op = find_op(&expr_unit.body, "emit_op").expect("emit_op missing in expr body");
        // Bare @op should have no group name.
        assert_eq!(emit_op.field.as_deref(), None);
    }

    #[test]
    fn op_annotation_with_group_emits_emit_op_with_group() {
        let source = r#"
%grammar Test
%start expr
%skip WHITESPACE

@import std.NUMBER
@import std.WHITESPACE

%op { infix { "+": Add } }
expr = term ("+"@op(infix) term)*
term = NUMBER
"#;
        let ir = lower(source);
        let expr_unit = ir
            .parser
            .units
            .iter()
            .find(|u| u.rule == "rule:Test.expr")
            .expect("expr unit missing");

        let emit_op = find_op(&expr_unit.body, "emit_op").expect("emit_op missing in expr body");
        assert_eq!(emit_op.field.as_deref(), Some("infix"));
    }

    #[test]
    fn inline_suppresses_node_wrappers() {
        let source = r#"
%grammar Test
%start expr

@inline inner
expr = inner "+" NUMBER
inner = NUMBER NUMBER

NUMBER = /[0-9]+/
"#;
        let ir = {
            let surface = Parser::new().parse(source).unwrap();
            let c = Canonicalizer::new("test.ehwaz", source)
                .canonicalize(surface)
                .unwrap();
            let a = Analyzer::new().analyze(c);
            Lowerer::new().lower_without_passes(a)
        };
        // expr unit should have start/finish
        let expr_unit = ir
            .parser
            .units
            .iter()
            .find(|u| u.rule == "rule:Test.expr")
            .expect("expr unit");
        assert!(expr_unit.body.iter().any(|op| op.op == "start_node"));
        assert!(expr_unit.body.iter().any(|op| op.op == "finish_node"));

        // inner unit should NOT have start/finish (inlined)
        let inner_unit = ir
            .parser
            .units
            .iter()
            .find(|u| u.rule == "rule:Test.inner")
            .expect("inner unit");
        assert!(!inner_unit.body.iter().any(|op| op.op == "start_node"));
        assert!(!inner_unit.body.iter().any(|op| op.op == "finish_node"));
        assert!(inner_unit.body.iter().any(|op| op.op == "match_token"));
    }

    #[test]
    fn expect_overrides_error_message() {
        let source = r#"
%grammar Test
%start stmt

@expect stmt "custom message for stmt"
stmt = "a" | "b"

NUMBER = /[0-9]+/
"#;
        let ir = lower(source);
        let stmt_unit = ir
            .parser
            .units
            .iter()
            .find(|u| u.rule == "rule:Test.stmt")
            .expect("stmt unit");
        // Should have an error op with the custom message
        let err_op = stmt_unit
            .body
            .iter()
            .find(|op| op.op == "error")
            .expect("error op for non-covering choice");
        assert_eq!(err_op.message.as_deref(), Some("custom message for stmt"));
    }

    #[test]
    fn pass_l5_inlines_flat_sequence_callee_into_caller() {
        // `inner` is a flat sequence (call + optional) with a single caller; it
        // should be inlined into `outer`, dropping `inner`'s start/finish node.
        let source = r#"
%grammar Test
%start outer

outer = inner
inner = NUMBER ("," NUMBER)?

NUMBER = /[0-9]+/
"#;
        let ir = lower(source);

        // `inner` unit should be gone.
        assert!(!ir.parser.units.iter().any(|u| u.rule == "rule:Test.inner"));

        let outer = ir
            .parser
            .units
            .iter()
            .find(|u| u.rule == "rule:Test.outer")
            .expect("outer unit missing");
        // outer should no longer call inner; it should directly contain the
        // match_token + optional ops that came from inner's body.
        assert!(!outer.body.iter().any(|op| op.op == "call"));
        assert!(outer.body.iter().any(|op| op.op == "optional"));
    }

    #[test]
    fn pass_l5_skips_callee_with_ast_fields() {
        // `inner` has an AST node with a field; inlining would lose it, so the
        // pass must skip.
        let source = r#"
%grammar Test
%start outer

outer = inner
inner = value:NUMBER

NUMBER = /[0-9]+/
"#;
        let ir = lower(source);

        // `inner` survives because it has a labelled field.
        assert!(ir.parser.units.iter().any(|u| u.rule == "rule:Test.inner"));
        let outer = ir
            .parser
            .units
            .iter()
            .find(|u| u.rule == "rule:Test.outer")
            .expect("outer unit missing");
        assert!(outer.body.iter().any(|op| op.op == "call"));
    }

    #[test]
    fn pass_l5_inlines_expression_chain() {
        // Mirrors the JavaScript fixture's `expr = assign_expr` chain (without
        // the recursive tail, which would make `assign_expr` multi-call and thus
        // ineligible). `expr` is a pure wrapper around `assign_expr`; `assign_expr`
        // is a flat sequence (call + optional). After L5, `assign_expr` should be
        // inlined into `expr`, and `expr`'s body should directly contain
        // `assign_expr`'s ops.
        let source = r#"
%grammar Test
%start expr

expr = assign_expr
assign_expr = logic_or_expr ("=")?
logic_or_expr = NUMBER

NUMBER = /[0-9]+/
"#;
        let ir = lower(source);

        assert!(
            !ir.parser
                .units
                .iter()
                .any(|u| u.rule == "rule:Test.assign_expr")
        );

        let expr = ir
            .parser
            .units
            .iter()
            .find(|u| u.rule == "rule:Test.expr")
            .expect("expr unit missing");
        // expr should no longer call assign_expr; it should directly contain
        // the optional tail from assign_expr and (after further inlining of
        // logic_or_expr) a match_token for NUMBER.
        assert!(
            !expr
                .body
                .iter()
                .any(|op| op.op == "call" && op.rule.as_deref() == Some("rule:Test.assign_expr"))
        );
        assert!(expr.body.iter().any(|op| op.op == "optional"));
        assert!(expr.body.iter().any(|op| op.op == "match_token"));
    }

    #[test]
    fn pass_l5_respects_inlined_callee() {
        // An `@inline`d callee has no start_node/finish_node wrapper; L5 should
        // splice its body directly.
        let source = r#"
%grammar Test
%start outer

@inline inner
outer = inner "," NUMBER
inner = NUMBER NUMBER

NUMBER = /[0-9]+/
"#;
        let ir = lower(source);

        // `inner` is inlined away.
        assert!(!ir.parser.units.iter().any(|u| u.rule == "rule:Test.inner"));

        let outer = ir
            .parser
            .units
            .iter()
            .find(|u| u.rule == "rule:Test.outer")
            .expect("outer unit missing");
        // outer should contain four match_token ops (two from inner, one for
        // ",", one for the trailing NUMBER) — no calls.
        assert!(!outer.body.iter().any(|op| op.op == "call"));
        let match_count = outer
            .body
            .iter()
            .filter(|op| op.op == "match_token")
            .count();
        assert_eq!(match_count, 4);
    }

    #[test]
    fn pratt_rule_emits_pratt_op() {
        let source = r#"
%grammar Test
%start expr
%skip WHITESPACE

@import std.NUMBER
@import std.WHITESPACE

%op {
  infix(1, left) { "+": Add, "-": Sub }
  infix(2, left) { "*": Mul, "/": Div }
}

@pratt expr
expr = primary (("+" | "-" | "*" | "/") primary)*
primary = NUMBER | "(" expr ")"
"#;
        let ir = lower(source);

        // The expr rule should be lowered as [start_node, pratt, finish_node].
        let expr_unit = ir
            .parser
            .units
            .iter()
            .find(|u| u.rule == "rule:Test.expr")
            .expect("expr unit missing");

        assert_eq!(expr_unit.body.len(), 3);
        assert_eq!(expr_unit.body[0].op, "start_node");
        assert_eq!(expr_unit.body[1].op, "pratt");
        assert_eq!(expr_unit.body[2].op, "finish_node");

        // The pratt op should reference the atom rule (primary).
        let pratt_op = &expr_unit.body[1];
        assert_eq!(
            pratt_op.rule.as_deref(),
            Some("rule:Test.primary"),
            "pratt op should reference the atom rule"
        );
    }

    #[test]
    fn pratt_rule_not_inlined_by_l4() {
        // The pratt rule should survive the L4 trivial-rule inlining pass
        // even though it looks trivial (single inner op).
        let source = r#"
%grammar Test
%start expr
%skip WHITESPACE

@import std.NUMBER
@import std.WHITESPACE

%op { infix(1, left) { "+": Add } }

@pratt expr
expr = primary ("+" primary)*
primary = NUMBER
"#;
        let ir = lower(source);
        let expr_unit = ir
            .parser
            .units
            .iter()
            .find(|u| u.rule == "rule:Test.expr");
        assert!(expr_unit.is_some(), "expr unit should not be inlined away");
    }
}
