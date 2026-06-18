use sha2::{Digest, Sha256};

/// Compute a SHA-256 fingerprint for the given bytes.
pub fn fingerprint_bytes(bytes: impl AsRef<[u8]>) -> String {
    let mut hasher = Sha256::new();
    hasher.update(bytes);
    format!("sha256:{:x}", hasher.finalize())
}

/// Compute a SHA-256 fingerprint for the given string.
pub fn fingerprint_str(s: impl AsRef<str>) -> String {
    fingerprint_bytes(s.as_ref().as_bytes())
}

/// Compute a fingerprint from a canonical JSON-serializable value.
pub fn fingerprint_json(value: &impl serde::Serialize) -> String {
    let bytes = serde_json::to_vec(value).unwrap_or_default();
    fingerprint_bytes(bytes)
}
