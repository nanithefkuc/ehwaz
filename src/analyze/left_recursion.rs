use crate::canonical::ir::{Expr, RuleDef};
use std::collections::{BTreeMap, BTreeSet};

/// Detects left-recursive cycles in a grammar.
#[derive(Debug, Default)]
pub struct LeftRecursionDetector {
    cycles: Vec<Vec<String>>,
}

impl LeftRecursionDetector {
    pub fn new() -> Self {
        Self::default()
    }

    /// Detect all left-recursive cycles among the given rules.
    pub fn detect(&mut self, rules: &[RuleDef]) -> Vec<Vec<String>> {
        let mut graph: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();

        for rule in rules {
            let mut starts = BTreeSet::new();
            collect_starts(&rule.expr, &mut starts);
            graph.insert(rule.id.clone(), starts);
        }

        self.cycles = find_cycles(&graph, rules);
        self.cycles.clone()
    }

    pub fn has_left_recursion(&self) -> bool {
        !self.cycles.is_empty()
    }
}

/// Collect rule references that can appear at the beginning of `expr` without
/// consuming any terminals.
fn collect_starts(expr: &Expr, starts: &mut BTreeSet<String>) {
    match expr.kind.as_str() {
        "rule" => {
            if let Some(ref_id) = &expr.ref_id {
                starts.insert(ref_id.clone());
            }
        }
        "sequence" => {
            for item in &expr.items {
                collect_starts(item, starts);
                if !is_nullable(item) {
                    break;
                }
            }
        }
        "alternative" => {
            for arm in &expr.arms {
                collect_starts(arm, starts);
            }
        }
        "repeat" => {
            if let Some(body) = &expr.body {
                collect_starts(body, starts);
            }
        }
        "annotation" => {
            if let Some(body) = &expr.body {
                collect_starts(body, starts);
            }
        }
        _ => {}
    }
}

fn is_nullable(expr: &Expr) -> bool {
    match expr.kind.as_str() {
        "empty" => true,
        "terminal" => false,
        "rule" => false, // Approximation; proper nullability comes from FirstFollow.
        "sequence" => expr.items.iter().all(is_nullable),
        "alternative" => expr.arms.iter().any(is_nullable),
        "repeat" => expr.min == 0,
        "annotation" => expr
            .body
            .as_ref()
            .map(|body| is_nullable(body))
            .unwrap_or(false),
        _ => false,
    }
}

fn find_cycles(graph: &BTreeMap<String, BTreeSet<String>>, rules: &[RuleDef]) -> Vec<Vec<String>> {
    let mut cycles = Vec::new();
    let mut visited = BTreeSet::new();

    for rule in rules {
        let mut path = Vec::new();
        let mut on_path = BTreeSet::new();
        dfs(
            rule.id.clone(),
            graph,
            &mut visited,
            &mut path,
            &mut on_path,
            &mut cycles,
        );
    }

    cycles
}

fn dfs(
    node: String,
    graph: &BTreeMap<String, BTreeSet<String>>,
    visited: &mut BTreeSet<String>,
    path: &mut Vec<String>,
    on_path: &mut BTreeSet<String>,
    cycles: &mut Vec<Vec<String>>,
) {
    if on_path.contains(&node) {
        // Extract the cycle from the path.
        let cycle_start = path.iter().position(|n| n == &node).unwrap();
        let cycle: Vec<String> = path[cycle_start..].to_vec();
        cycles.push(cycle);
        return;
    }

    if visited.contains(&node) {
        return;
    }

    visited.insert(node.clone());
    path.push(node.clone());
    on_path.insert(node.clone());

    if let Some(neighbors) = graph.get(&node) {
        for neighbor in neighbors {
            dfs(neighbor.clone(), graph, visited, path, on_path, cycles);
        }
    }

    path.pop();
    on_path.remove(&node);
}
