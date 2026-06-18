/// Compile Rust regex syntax into a portable DFA stored in the IR.
///
/// This module uses `regex-automata` at compile time to build a deterministic
/// finite automaton from the regex terminal patterns in a grammar. The resulting
/// DFA is encoded as a dense two-dimensional table indexed by state and byte
/// equivalence class, stored in the IR so that generated parsers in any target
/// language can interpret it without relying on a host-language regex engine.
pub mod compiler;
pub mod dense;
