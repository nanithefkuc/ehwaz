use crate::cst::Tree;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ParseError {
    pub code: &'static str,
    pub message: String,
    pub start: u32,
    pub end: u32,
    pub found: Option<String>,
    pub expected: Vec<String>,
    pub rules: Vec<String>,
}

impl ParseError {
    /// Compute 1-based `(line, col)` in `source` (UTF-8 char column).
    pub fn line_col(&self, source: &str) -> (u32, u32) {
        let byte = (self.start as usize).min(source.len());
        // Walk safely to nearest char boundary <= byte
        let mut clamped = byte;
        while clamped > 0 && !source.is_char_boundary(clamped) {
            clamped -= 1;
        }
        let prefix = &source[..clamped];
        let line = prefix.bytes().filter(|&b| b == b'\n').count() as u32 + 1;
        let line_start = prefix.rfind('\n').map_or(0, |i| i + 1);
        let col = prefix[line_start..].chars().count() as u32 + 1;
        (line, col)
    }
}

impl std::fmt::Display for ParseError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "[{}] {}", self.code, self.message)?;
        if !self.expected.is_empty() {
            write!(f, " (expected: {})", self.expected.join(", "))?;
        }
        Ok(())
    }
}

impl std::error::Error for ParseError {}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct RecoveryOptions {
    pub max_errors: usize,
}

impl Default for RecoveryOptions {
    fn default() -> Self {
        Self { max_errors: 64 }
    }
}

#[derive(Debug, Clone)]
pub struct ParseReport<'src> {
    pub tree: Tree<'src>,
    pub errors: Vec<ParseError>,
}
