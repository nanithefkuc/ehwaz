use regex_automata::dfa::StartKind;
use regex_automata::dfa::dense;
use regex_automata::util::syntax;
use thiserror::Error;

/// Errors that can occur while compiling a regex terminal into a DFA.
#[derive(Debug, Error)]
pub enum DfaCompileError {
    #[error("failed to build DFA for terminal regex '{pattern}': {source}")]
    BuildError {
        pattern: String,
        #[source]
        source: Box<regex_automata::dfa::dense::BuildError>,
    },

    #[error("failed to build combined DFA: {source}")]
    CombinedBuildError {
        #[source]
        source: Box<regex_automata::dfa::dense::BuildError>,
    },

    #[error("regex feature not supported in terminal regex '{pattern}': {message}")]
    UnsupportedFeature { pattern: String, message: String },

    #[error("unsupported regex flag '{flag}' in terminal regex '{pattern}'")]
    UnsupportedFlag { pattern: String, flag: String },
}

/// Compile a single regex pattern into a DFA suitable for lexer matching.
///
/// The returned DFA is anchored: matches must start at the beginning of the
/// input slice, which matches lexer terminal semantics. Flags are applied to
/// the regex syntax configuration at build time so the resulting transition
/// table already encodes case-insensitive or dot-all behaviour.
pub fn compile_dfa(
    pattern: &str,
    flags: &[String],
) -> Result<dense::DFA<Vec<u32>>, DfaCompileError> {
    // Validate unsupported features before building. Unicode word boundaries
    // are not supported because dense DFAs cannot handle them reliably on
    // non-ASCII input.
    if pattern.contains("\\b") || pattern.contains("\\B") {
        return Err(DfaCompileError::UnsupportedFeature {
            pattern: pattern.to_string(),
            message: "Unicode word boundaries (\\b, \\B) are not supported in terminal regexes"
                .to_string(),
        });
    }

    let syntax_config = build_syntax_config(pattern, flags)?;

    // MatchKind::All lets the DFA continue past the first match so the
    // extraction step can build a true longest-match table. Accept states are
    // recomputed during extraction; they are not taken from is_match_state.
    let dense_config = dense::Config::new()
        .start_kind(StartKind::Anchored)
        .match_kind(regex_automata::MatchKind::All);

    dense::Builder::new()
        .syntax(syntax_config)
        .configure(dense_config)
        .build(pattern)
        .map_err(|source| DfaCompileError::BuildError {
            pattern: pattern.to_string(),
            source: Box::new(source),
        })
}

fn build_syntax_config(pattern: &str, flags: &[String]) -> Result<syntax::Config, DfaCompileError> {
    let mut config = syntax::Config::new();
    for flag in flags {
        match flag.as_str() {
            "i" => config = config.case_insensitive(true),
            "s" => config = config.dot_matches_new_line(true),
            "m" => config = config.multi_line(true),
            "x" => config = config.ignore_whitespace(true),
            "u" => config = config.unicode(true),
            _ => {
                return Err(DfaCompileError::UnsupportedFlag {
                    pattern: pattern.to_string(),
                    flag: flag.clone(),
                });
            }
        }
    }
    Ok(config)
}

/// Embed per-pattern flags as inline regex syntax so multi-pattern DFAs can
/// be built with a single global syntax config.
///
/// Each flag maps to a group modifier: `i` → `(?i:...)`, `s` → `(?s:...)`, etc.
fn embed_flags(pattern: &str, flags: &[String]) -> String {
    if flags.is_empty() {
        return pattern.to_string();
    }
    let prefix: String = flags.iter().map(|f| format!("?{f}")).collect();
    format!("({prefix}:{pattern})")
}

/// Compile multiple regex patterns into a single combined dense DFA.
///
/// Each pattern may have its own set of flags (e.g. `i` for case-insensitive).
/// Per-pattern flags are embedded as inline modifiers so the multi-pattern
/// builder can use one global syntax config. Word boundary features are
/// rejected for the same reasons as `compile_dfa`.
pub fn compile_combined_dfa(
    patterns: &[(String, Vec<String>)],
) -> Result<dense::DFA<Vec<u32>>, DfaCompileError> {
    for (pattern, flags) in patterns {
        // Validate: same restrictions as per-terminal DFAs.
        if pattern.contains("\\b") || pattern.contains("\\B") {
            return Err(DfaCompileError::UnsupportedFeature {
                pattern: pattern.clone(),
                message: "Unicode word boundaries (\\b, \\B) are not supported in terminal regexes"
                    .to_string(),
            });
        }
        // Validate flags are all supported.
        for flag in flags {
            if !["i", "s", "m", "x", "u"].contains(&flag.as_str()) {
                return Err(DfaCompileError::UnsupportedFlag {
                    pattern: pattern.clone(),
                    flag: flag.clone(),
                });
            }
        }
    }

    let embedded: Vec<String> = patterns
        .iter()
        .map(|(pat, flags)| embed_flags(pat, flags))
        .collect();

    let dense_config = dense::Config::new()
        .start_kind(StartKind::Anchored)
        .match_kind(regex_automata::MatchKind::All);

    dense::Builder::new()
        .configure(dense_config)
        .build_many(&embedded)
        .map_err(|source| DfaCompileError::CombinedBuildError {
            source: Box::new(source),
        })
}

#[cfg(test)]
mod tests {
    use super::*;
    use regex_automata::dfa::Automaton;
    use regex_automata::{Anchored, Input};

    fn match_end(dfa: &dense::DFA<Vec<u32>>, input: &[u8]) -> Option<usize> {
        let input = Input::new(input).anchored(Anchored::Yes);
        dfa.try_search_fwd(&input)
            .unwrap()
            .map(|half| half.offset())
    }

    #[test]
    fn dfa_matches_pattern() {
        let dfa = compile_dfa(r"[0-9]+", &[]).unwrap();
        assert_eq!(match_end(&dfa, b"123"), Some(3));
        assert_eq!(match_end(&dfa, b"123abc"), Some(3));
        assert_eq!(match_end(&dfa, b"abc"), None);
    }

    #[test]
    fn dfa_matches_identifier() {
        let dfa = compile_dfa(r"[a-zA-Z_][a-zA-Z0-9_]*", &[]).unwrap();
        assert_eq!(match_end(&dfa, b"_x1"), Some(3));
        assert_eq!(match_end(&dfa, b"1abc"), None);
    }

    #[test]
    fn dfa_honours_case_insensitive_flag() {
        let dfa = compile_dfa(r"[a-z]+", &["i".to_string()]).unwrap();
        assert_eq!(match_end(&dfa, b"ABC"), Some(3));
    }

    #[test]
    fn dfa_honours_dot_all_flag() {
        let dfa = compile_dfa(r".", &["s".to_string()]).unwrap();
        assert_eq!(match_end(&dfa, b"\n"), Some(1));
    }

    #[test]
    fn word_boundary_is_rejected() {
        let err = compile_dfa(r"\bword\b", &[]).unwrap_err();
        assert!(format!("{err}").contains("word boundaries"));
    }

    #[test]
    fn unsupported_flag_is_rejected() {
        let err = compile_dfa(r"[a-z]+", &["z".to_string()]).unwrap_err();
        assert!(format!("{err}").contains("unsupported regex flag"));
    }
}
