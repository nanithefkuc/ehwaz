use std::cmp::Reverse;
use std::fmt::Write;

use rustc_hash::FxHashMap;

/// Exact row-deduplicated comb (row-displacement) table for large LR/GLR ACTION & GOTO tables.
///
/// Lookup for `(state, col)` is `O(1)` and bit-for-bit identical to dense 2D indexing:
/// ```ignore
/// let row = ROW[state] as usize;
/// let idx = (BASE[row] as isize + col as isize) as usize;
/// if idx < CHECK.len() && CHECK[idx] as usize == row { DATA[idx] } else { DEFAULT }
/// ```
pub(super) struct CombTable {
    pub state_row: Vec<u32>,
    pub row_base: Vec<i32>,
    pub check: Vec<u32>,
    pub data: Vec<u32>,
    pub num_unique_rows: usize,
}

impl CombTable {
    pub(super) fn build(flat: &[u32], num_rows: usize, num_cols: usize, default_val: u32) -> Self {
        debug_assert_eq!(flat.len(), num_rows * num_cols);

        let mut row_map: FxHashMap<&[u32], u32> = FxHashMap::default();
        let mut state_row = Vec::with_capacity(num_rows);
        let mut unique_sparse: Vec<Vec<(usize, u32)>> = Vec::new();

        for s in 0..num_rows {
            let slice = &flat[s * num_cols..(s + 1) * num_cols];
            let rid = if let Some(&existing) = row_map.get(slice) {
                existing
            } else {
                let id = unique_sparse.len() as u32;
                let sparse: Vec<(usize, u32)> = slice
                    .iter()
                    .enumerate()
                    .filter_map(|(c, &v)| (v != default_val).then_some((c, v)))
                    .collect();
                unique_sparse.push(sparse);
                row_map.insert(slice, id);
                id
            };
            state_row.push(rid);
        }

        let num_unique_rows = unique_sparse.len();
        let empty_check = if num_unique_rows < u16::MAX as usize {
            u16::MAX as u32
        } else {
            u32::MAX
        };

        // Pack densest rows first so sparse rows fill gaps tightly.
        let mut order: Vec<usize> = (0..num_unique_rows).collect();
        order.sort_by_key(|&rid| (Reverse(unique_sparse[rid].len()), rid));

        // Empty rows get a negative base `< -num_cols` so `base + col < 0` for every valid col.
        let empty_base = -((num_cols as i32).saturating_add(1));
        let mut row_base = vec![empty_base; num_unique_rows];
        let mut check: Vec<u32> = Vec::new();
        let mut data: Vec<u32> = Vec::new();
        let mut used_bits: Vec<u64> = Vec::new();
        let mut first_free: usize = 0;
        // Per-density-bucket monotonic search cursor (`ilog2(entries.len())`), preventing
        // quadratic rescanning of already-saturated regions by identically dense rows while
        // allowing every smaller density tier to start fresh from `first_free` and backfill holes.
        let mut bucket_cursor: [usize; 16] = [0; 16];

        for rid in order {
            let entries = &unique_sparse[rid];
            if entries.is_empty() {
                continue;
            }
            let c0 = entries[0].0;
            let c_last = entries.last().unwrap().0;
            let bucket = (entries.len().ilog2() as usize).min(15);

            // Advance `first_free` past fully occupied prefix words/bits.
            while (first_free >> 6) < used_bits.len() {
                let w = used_bits[first_free >> 6];
                let shifted = w >> (first_free & 63);
                if shifted == (u64::MAX >> (first_free & 63)) {
                    first_free = ((first_free >> 6) + 1) << 6;
                } else {
                    first_free += (!shifted).trailing_zeros() as usize;
                    break;
                }
            }

            // Scan free positions starting at `max(first_free, bucket_cursor[bucket])`.
            let mut pos = first_free.max(bucket_cursor[bucket]);
            let base: isize = loop {
                // Skip to next unoccupied bit at or after `pos`.
                while (pos >> 6) < used_bits.len() {
                    let w = used_bits[pos >> 6];
                    let bit = pos & 63;
                    let shifted = w >> bit;
                    if shifted == (u64::MAX >> bit) {
                        pos = ((pos >> 6) + 1) << 6;
                    } else {
                        pos += (!shifted).trailing_zeros() as usize;
                        break;
                    }
                }

                let cand_base = pos as isize - c0 as isize;
                let mut ok = true;
                for &(c, _) in &entries[1..] {
                    let idx = (cand_base + c as isize) as usize;
                    let word = idx >> 6;
                    if word < used_bits.len() && ((used_bits[word] >> (idx & 63)) & 1) != 0 {
                        ok = false;
                        break;
                    }
                }
                if ok {
                    break cand_base;
                }
                pos += 1;
            };
            if entries.len() >= 8 {
                bucket_cursor[bucket] = pos + 1;
            }

            let need_len = (base + c_last as isize) as usize + 1;
            if need_len > check.len() {
                check.resize(need_len, empty_check);
                data.resize(need_len, default_val);
                let need_words = (need_len + 63) >> 6;
                if need_words > used_bits.len() {
                    used_bits.resize(need_words, 0);
                }
            }

            row_base[rid] = base as i32;
            for &(c, val) in entries {
                let idx = (base + c as isize) as usize;
                debug_assert_eq!((used_bits[idx >> 6] >> (idx & 63)) & 1, 0);
                used_bits[idx >> 6] |= 1u64 << (idx & 63);
                check[idx] = rid as u32;
                data[idx] = val;
            }
        }

        Self {
            state_row,
            row_base,
            check,
            data,
            num_unique_rows,
        }
    }

    pub(super) fn uses_u16_row(&self) -> bool {
        self.num_unique_rows < u16::MAX as usize
    }

    pub(super) fn emit_consts(
        &self,
        out: &mut String,
        indent: &str,
        prefix: &str,
        data_is_u16: bool,
    ) {
        let row_is_u16 = self.uses_u16_row();
        if row_is_u16 {
            emit_u16_slice(out, indent, &format!("{prefix}_ROW"), &self.state_row);
            emit_i32_slice(out, indent, &format!("{prefix}_BASE"), &self.row_base);
            emit_u16_slice(out, indent, &format!("{prefix}_CHECK"), &self.check);
        } else {
            emit_u32_slice(out, indent, &format!("{prefix}_ROW"), &self.state_row);
            emit_i32_slice(out, indent, &format!("{prefix}_BASE"), &self.row_base);
            emit_u32_slice(out, indent, &format!("{prefix}_CHECK"), &self.check);
        }
        if data_is_u16 {
            emit_u16_slice(out, indent, &format!("{prefix}_DATA"), &self.data);
        } else {
            emit_u32_slice(out, indent, &format!("{prefix}_DATA"), &self.data);
        }
    }
}

fn emit_u16_slice(out: &mut String, indent: &str, name: &str, vals: &[u32]) {
    if vals.is_empty() {
        writeln!(
            out,
            "{indent}#[allow(dead_code)]\n{indent}const {name}: &[u16] = &[];"
        )
        .ok();
        return;
    }
    writeln!(
        out,
        "{indent}#[allow(dead_code)]\n{indent}const {name}: &[u16] = &["
    )
    .ok();
    for (i, &v) in vals.iter().enumerate() {
        if i % 16 == 0 {
            out.push_str(indent);
            out.push_str("    ");
        }
        write!(out, "{},", v as u16).ok();
        if i % 16 == 15 || i + 1 == vals.len() {
            out.push('\n');
        } else {
            out.push(' ');
        }
    }
    writeln!(out, "{indent}];").ok();
}

fn emit_u32_slice(out: &mut String, indent: &str, name: &str, vals: &[u32]) {
    if vals.is_empty() {
        writeln!(
            out,
            "{indent}#[allow(dead_code)]\n{indent}const {name}: &[u32] = &[];"
        )
        .ok();
        return;
    }
    writeln!(
        out,
        "{indent}#[allow(dead_code)]\n{indent}const {name}: &[u32] = &["
    )
    .ok();
    for (i, &v) in vals.iter().enumerate() {
        if i % 12 == 0 {
            out.push_str(indent);
            out.push_str("    ");
        }
        write!(out, "{v},").ok();
        if i % 12 == 11 || i + 1 == vals.len() {
            out.push('\n');
        } else {
            out.push(' ');
        }
    }
    writeln!(out, "{indent}];").ok();
}

fn emit_i32_slice(out: &mut String, indent: &str, name: &str, vals: &[i32]) {
    if vals.is_empty() {
        writeln!(
            out,
            "{indent}#[allow(dead_code)]\n{indent}const {name}: &[i32] = &[];"
        )
        .ok();
        return;
    }
    writeln!(
        out,
        "{indent}#[allow(dead_code)]\n{indent}const {name}: &[i32] = &["
    )
    .ok();
    for (i, &v) in vals.iter().enumerate() {
        if i % 16 == 0 {
            out.push_str(indent);
            out.push_str("    ");
        }
        write!(out, "{v},").ok();
        if i % 16 == 15 || i + 1 == vals.len() {
            out.push('\n');
        } else {
            out.push(' ');
        }
    }
    writeln!(out, "{indent}];").ok();
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn comb_table_exact_roundtrip_sparse_dense_empty_and_duplicates() {
        let num_rows = 64;
        let num_cols = 50;
        let default_val = u32::MAX;
        let mut flat = vec![default_val; num_rows * num_cols];

        // Row 0: completely empty
        // Row 1 & 2: identical dense rows
        for c in (0..num_cols).step_by(2) {
            flat[num_cols + c] = 100 + c as u32;
            flat[2 * num_cols + c] = 100 + c as u32;
        }
        // Row 3: single entry at last col (forces negative base!)
        flat[3 * num_cols + (num_cols - 1)] = 999;
        // Remaining rows: pseudo-random sparse & duplicate patterns
        for r in 4..num_rows {
            if r % 5 == 0 {
                continue; // empty row
            }
            for c in 0..num_cols {
                if (r * 13 + c * 7) % 11 == 0 {
                    flat[r * num_cols + c] = ((r * 31 + c) & 0xFFFF) as u32;
                }
            }
        }

        let comb = CombTable::build(&flat, num_rows, num_cols, default_val);
        assert!(
            comb.data.len() < flat.len() / 3,
            "comb should compress tightly"
        );

        for s in 0..num_rows {
            for c in 0..num_cols {
                let row = comb.state_row[s] as usize;
                let idx = (comb.row_base[row] as isize + c as isize) as usize;
                let got = if idx < comb.check.len() && comb.check[idx] as usize == row {
                    comb.data[idx]
                } else {
                    default_val
                };
                assert_eq!(got, flat[s * num_cols + c], "mismatch at ({s}, {c})");
            }
        }
    }
}
