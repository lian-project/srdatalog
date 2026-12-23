//! Additional paths for L1018/L1201 only. Never expose them as `block_next`:
//! other rules observe immediate successors and the last instruction of a block.
use crate::Facts;

// Don't build a second traversal for short runs. This is a cost choice, not a
// correctness condition: every one-hop rule remains active.
const MIN_EDGES: usize = 32;

// The loader returns sorted sets. Each guard cursor advances at most once per row.
fn contains_block<T>(rows: &mut &[T], block: u64, key: impl Fn(&T) -> u64) -> bool {
    while let Some((first, rest)) = rows.split_first() {
        if key(first) >= block {
            return key(first) == block;
        }
        *rows = rest;
    }
    false
}

// A sufficient witness of L0367. Missing a path (including paths added later
// by jump discovery) is safe; inventing an edge or crossing a kill is not.
fn fallthrough(f: &Facts, from: u64, to: u64) -> bool {
    let first = f.r_block_last_instruction.partition_point(|r| r.0 < from);
    f.r_block_last_instruction[first..]
        .iter()
        .take_while(|r| r.0 == from)
        .any(|&(_, ea)| {
            f.r_may_fallthrough.binary_search(&(ea, to)).is_ok()
                && f.r_no_return_call_propagated.binary_search(&(ea,)).is_err()
                && f.r_inter_procedural_edge.binary_search(&(ea, to)).is_err()
        })
}

// Every interval decomposes into at most two aligned intervals per level.
// Keeping only those dyadic edges takes fewer than n shortcuts for n steps,
// including when propagation starts in the middle of the path.
fn add_path(path: &[(u64,)], out: &mut Vec<(u64, u64)>) {
    let mut stride = 2;
    while stride < path.len() {
        for end in (stride..path.len()).step_by(stride) {
            out.push((path[end - stride].0, path[end].0));
        }
        stride *= 2;
    }
}

pub(super) fn shortcuts(f: &Facts) -> Vec<(u64, u64)> {
    let mut out = Vec::new();
    let blocks = &f.r_block;
    let mut regs = &f.r_reg_def_use_ref_in_block[..];
    let mut stack = &f.r_stack_def_use_ref_in_block[..];
    let mut defs = &f.r_reg_def_use_defined_in_block[..];
    // Facts can also be constructed directly. Negative probes must never miss
    // a barrier on an unsorted input. Positive probes only ever certify matches.
    if blocks.len() <= MIN_EDGES
        || !blocks.is_sorted()
        || !regs.is_sorted_by_key(|r| r.0)
        || !stack.is_sorted_by_key(|r| r.0)
        || !defs.is_sorted_by_key(|r| r.0)
        || !f.r_no_return_call_propagated.is_sorted()
        || !f.r_inter_procedural_edge.is_sorted()
    {
        return out;
    }
    let transparent_runs = blocks.split(|&(b,)| {
        contains_block(&mut regs, b, |r| r.0)
            || contains_block(&mut stack, b, |r| r.0)
            || contains_block(&mut defs, b, |r| r.0)
    });
    for run in transparent_runs.filter(|r| r.len() > MIN_EDGES) {
        for path in run.chunk_by(|a, b| fallthrough(f, a.0, b.0)) {
            if path.len() > MIN_EDGES {
                add_path(path, &mut out);
            }
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    fn chain(n: u64) -> Facts {
        Facts {
            r_block: (0..=n).map(|b| (b,)).collect(),
            r_block_last_instruction: (0..n).map(|b| (b, b + 1000)).collect(),
            r_may_fallthrough: (0..n).map(|b| (b + 1000, b + 1)).collect(),
            ..Facts::default()
        }
    }

    #[test]
    fn interior_arrivals_reach_every_predecessor_in_logarithmic_depth() {
        let jumps = shortcuts(&chain(137));
        assert!(jumps.len() < 137);
        for start in 1..=137 {
            let mut dist = vec![usize::MAX; start + 1];
            dist[start] = 0;
            for b in (1..=start).rev() {
                dist[b - 1] = dist[b - 1].min(dist[b] + 1);
                for &(p, q) in &jumps {
                    if q as usize == b {
                        dist[p as usize] = dist[p as usize].min(dist[b] + 1);
                    }
                }
            }
            assert!(dist.iter().all(|&d| d <= 16));
        }
    }

    #[test]
    fn no_shortcut_bypasses_a_block_or_edge_guard() {
        let mut f = chain(512);
        f.r_reg_def_use_ref_in_block.push((65, 1));
        f.r_stack_def_use_ref_in_block.push((130, 2, -8));
        f.r_reg_def_use_defined_in_block.push((195, 3));
        f.r_inter_procedural_edge.push((1260, 261));
        f.r_no_return_call_propagated.push((1325,));
        f.r_may_fallthrough.remove(390);
        f.r_block_last_instruction.remove(455);
        let jumps = shortcuts(&f);
        assert!(jumps.contains(&(0, 64)));
        for cut in [65, 130, 195, 260, 325, 390, 455] {
            assert!(jumps.iter().all(|&(a, b)| b <= cut || a > cut));
        }
        f.r_reg_def_use_ref_in_block.push((3, 1));
        assert!(shortcuts(&f).is_empty());
    }
}
