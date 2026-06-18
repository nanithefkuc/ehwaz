/// Helpers for constructing stable entity IDs.
pub fn grammar_id(name: &str) -> String {
    format!("grammar:{name}")
}

pub fn terminal_id(grammar: &str, name: &str) -> String {
    format!("term:{grammar}.{name}")
}

pub fn rule_id(grammar: &str, name: &str) -> String {
    format!("rule:{grammar}.{name}")
}

pub fn expr_id(grammar: &str, rule: &str, suffix: &str) -> String {
    format!("expr:{grammar}.{rule}.{suffix}")
}
