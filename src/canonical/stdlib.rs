/// Built-in `std` terminal definitions.
///
/// These match the terminals documented in the Ehwaz schema specification.
#[derive(Debug, Clone)]
pub struct StdTerminal {
    pub name: &'static str,
    pub pattern: &'static str,
}

pub const STD_TERMINALS: &[StdTerminal] = &[
    StdTerminal {
        name: "NUMBER",
        pattern: "-?(?:0|[1-9][0-9]*)(?:\\.[0-9]+)?(?:[eE][+-]?[0-9]+)?",
    },
    StdTerminal {
        name: "INTEGER",
        pattern: "-?(?:0|[1-9][0-9]*)",
    },
    StdTerminal {
        name: "HEX",
        pattern: "0x[0-9a-fA-F]+",
    },
    StdTerminal {
        name: "OCT",
        pattern: "0o[0-7]+",
    },
    StdTerminal {
        name: "BIN",
        pattern: "0b[01]+",
    },
    StdTerminal {
        name: "IDENT",
        pattern: "[a-zA-Z_][a-zA-Z0-9_]*",
    },
    StdTerminal {
        name: "STRING_DQ",
        pattern: "\"(?:[^\"\\\\]|\\\\.)*\"",
    },
    StdTerminal {
        name: "STRING_SQ",
        pattern: "'(?:[^'\\\\]|\\\\.)*'",
    },
    StdTerminal {
        name: "WHITESPACE",
        pattern: "[ \\t\\n\\r]+",
    },
    StdTerminal {
        name: "NEWLINE",
        pattern: "\\n",
    },
    StdTerminal {
        name: "WS_INLINE",
        pattern: "[ \\t]+",
    },
    StdTerminal {
        name: "COMMENT_SL",
        pattern: "\\/\\/.*",
    },
    StdTerminal {
        name: "COMMENT_ML",
        pattern: "\\/\\*[\\s\\S]*?\\*\\/",
    },
];

/// Look up a standard terminal by name.
pub fn find_std_terminal(name: &str) -> Option<&'static StdTerminal> {
    STD_TERMINALS.iter().find(|t| t.name == name)
}
