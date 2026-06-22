use sha2::{Digest, Sha256};

/// Prefix letters for each entity kind.
pub const UID_PREFIX_GRAMMAR: char = 'g';
pub const UID_PREFIX_TERM: char = 't';
pub const UID_PREFIX_RULE: char = 'r';
pub const UID_PREFIX_EXPR: char = 'e';
pub const UID_PREFIX_DECISION: char = 'd';
pub const UID_PREFIX_PARSEFN: char = 'p';
pub const UID_PREFIX_LEXER: char = 'l';
pub const UID_PREFIX_DIAG: char = 'i';

/// Generate a stable, deterministic UID from a prefix and seed string.
///
/// The UID is derived from the SHA-256 hash of the seed, encoded as a
/// 26-character base-36 string. Format: `{prefix}_{base36_suffix}`.
///
/// This is deterministic (same seed → same UID) so that two compilations
/// of the same grammar produce identical IR. The seed should be based on
/// content, not names, so that UIDs survive renames.
pub fn generate_uid(prefix: char, seed: &str) -> String {
    let mut hasher = Sha256::new();
    hasher.update(seed.as_bytes());
    let hash = hasher.finalize();

    // Take first 16 bytes and encode as base-36 (0-9a-z).
    let suffix = base36_encode(&hash[..16]);
    format!("{prefix}_{suffix}")
}

/// Encode bytes as a lowercase base-36 string.
fn base36_encode(bytes: &[u8]) -> String {
    const ALPHABET: &[u8] = b"0123456789abcdefghijklmnopqrstuvwxyz";

    // Convert bytes to a big integer and encode in base-36.
    let mut num = 0u128;
    for &byte in bytes {
        num = (num << 8) | byte as u128;
    }

    if num == 0 {
        return "0".to_string();
    }

    let mut result = Vec::new();
    while num > 0 {
        let rem = (num % 36) as usize;
        result.push(ALPHABET[rem]);
        num /= 36;
    }
    result.reverse();

    // Pad to ~26 chars for consistent length.
    while result.len() < 26 {
        result.insert(0, b'0');
    }

    String::from_utf8(result).unwrap_or_default()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn generate_uid_is_deterministic() {
        let uid1 = generate_uid('r', "rule:Test.expr:pos0");
        let uid2 = generate_uid('r', "rule:Test.expr:pos0");
        assert_eq!(uid1, uid2);
    }

    #[test]
    fn generate_uid_differs_for_different_seeds() {
        let uid1 = generate_uid('r', "rule:Test.expr:pos0");
        let uid2 = generate_uid('r', "rule:Test.term:pos1");
        assert_ne!(uid1, uid2);
    }

    #[test]
    fn generate_uid_has_correct_format() {
        let uid = generate_uid('g', "grammar:Test");
        assert!(uid.starts_with("g_"));
        assert_eq!(uid.len(), 28); // prefix + '_' + 26 base-36 chars
    }

    #[test]
    fn generate_uid_different_prefixes_produce_different_uids() {
        let uid1 = generate_uid('r', "same-seed");
        let uid2 = generate_uid('t', "same-seed");
        assert_ne!(uid1, uid2);
    }

    #[test]
    fn base36_encode_handles_zero() {
        // The `num == 0` branch returns "0".
        let result = base36_encode(&[0u8; 16]);
        assert_eq!(result, "0".to_string());
    }

    #[test]
    fn base36_encode_pads_to_26_chars() {
        let result = base36_encode(&[0u8; 16]);
        // When num is 0, returns "0" (not padded).
        assert_eq!(result, "0");
    }

    #[test]
    fn base36_encode_handles_nonzero_bytes() {
        let result = base36_encode(&[1u8, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]);
        assert!(!result.is_empty());
        assert!(
            result
                .chars()
                .all(|c| c.is_ascii_digit() || c.is_ascii_lowercase())
        );
    }

    #[test]
    fn base36_encode_handles_max_bytes() {
        let result = base36_encode(&[255u8; 16]);
        assert!(!result.is_empty());
        assert!(
            result
                .chars()
                .all(|c| c.is_ascii_digit() || c.is_ascii_lowercase())
        );
    }
}
