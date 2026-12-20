//! Split sorted point IDs at gaps crossed by no edge in either direction.
//! A range may contain several components, but never part of one.

// Amortize one warp's scheduling over at least one emission chunk where possible.
const CHUNK: usize = 1024;

/// Empty means a single range. Reuse the consumed CSR insertion cursors.
pub(super) fn cuts(edges: &[(u32, u32)], scratch: &mut [u32]) -> Vec<u32> {
    let nodes = scratch.len();
    let mut cuts = Vec::new();
    if nodes <= CHUNK {
        return cuts;
    }
    scratch.fill(0);
    for &(a, b) in edges {
        let far = &mut scratch[a.min(b) as usize];
        *far = (*far).max(a.max(b));
    }
    let mut right = 0;
    let mut first = 0;
    for (i, &far) in scratch[..nodes - 1].iter().enumerate() {
        right = right.max(far as usize);
        if i >= right && i + 1 - first >= CHUNK {
            if cuts.is_empty() {
                cuts.push(0);
            }
            first = i + 1;
            cuts.push(first as u32);
        }
    }
    if !cuts.is_empty() {
        cuts.push(nodes as u32);
    }
    cuts
}

/// A key seeded in one range cannot reach any other range. Such keys can
/// share a bit across ranges. A multi-range key keeps a private bit globally.
/// Point-code and RPO intervals coincide at cuts, not inside them.
pub(super) struct Columns {
    // Per logical key: physical bit, first point, exclusive end.
    slots: Vec<(u32, u32, u32)>,
    pub(super) width: usize,
}

impl Columns {
    pub(super) fn assign(
        cuts: &[u32], keys: usize, seed_keys: &[u32], seed_ranks: &[u32], scratch: &mut [u32],
    ) -> Self {
        if cuts.is_empty() {
            return Self { slots: Vec::new(), width: keys };
        }
        for (i, range) in cuts.windows(2).enumerate() {
            scratch[range[0] as usize..range[1] as usize].fill(i as u32);
        }
        let mut slots = vec![(0, u32::MAX, 0); keys];
        for (&key, &rank) in seed_keys.iter().zip(seed_ranks) {
            let range = scratch[rank as usize];
            let (_, first, last) = &mut slots[key as usize];
            *first = (*first).min(range);
            *last = (*last).max(range);
        }
        let global = slots.iter().filter(|(_, a, b)| a != b).count() as u32;
        let mut next = vec![global; cuts.len() - 1];
        let mut private = 0;
        for slot in &mut slots {
            let (_, first, last) = *slot;
            if first == last {
                let i = first as usize;
                *slot = (next[i], cuts[i], cuts[i + 1]);
                next[i] += 1;
            } else {
                *slot = (private, 0, scratch.len() as u32);
                private += 1;
            }
        }
        let width = *next.iter().max().unwrap() as usize;
        if width == keys {
            return Self { slots: Vec::new(), width };
        }
        Self { slots, width }
    }

    /// A guard may mention a key outside its seeded range. Never allow
    /// that guard to kill or enable a different key reusing the same bit.
    pub(super) fn bit(&self, key: u32, rank: u32) -> Option<u32> {
        if self.slots.is_empty() {
            return Some(key);
        }
        let (bit, first, end) = self.slots[key as usize];
        (first <= rank && rank < end).then_some(bit)
    }

    /// Four u32s per block. Clip both ends, even on unaligned cuts, so the
    /// emitted packed key always owns the bit being inspected. Empty denotes
    /// the ordinary rectangular grid.
    pub(super) fn jobs(&self) -> Vec<u32> {
        let count: usize = self.slots.iter()
            .map(|&(_, first, end)| ((end - first) as usize).div_ceil(CHUNK)).sum();
        let mut jobs = Vec::with_capacity(4 * count);
        for (key, &(bit, first, end)) in self.slots.iter().enumerate() {
            for start in (first..end).step_by(CHUNK) {
                jobs.extend([key as u32, bit, start, end]);
            }
        }
        jobs
    }
}

/// Probe directed distance from all sources, not DFS tree height: a shortcut
/// can turn a long DFS path into a few sparse rounds. This is a scheduling
/// proxy, not a bound on guarded propagation from individual seeds. Stop at
/// the crossover estimate (one sparse round per 64 serial points). If some
/// component has no source, we cannot reject a bit-vector closure on this evidence.
pub(super) fn shallow(
    span: usize,
    offsets: &[u32],
    successors: &[u32],
    indegree: &[u32],
    seen: &mut [u32],
    queue: &mut Vec<u32>,
) -> bool {
    if indegree.len() <= CHUNK {
        return false;
    }
    for (index, &degree) in indegree.iter().enumerate() {
        seen[index] = u32::from(degree == 0);
        if degree == 0 {
            queue.push(index as u32);
        }
    }
    let mut first = 0;
    for _ in 0..span.div_ceil(64) {
        let end = queue.len();
        if first == end {
            return end == indegree.len();
        }
        for i in first..end {
            let node = queue[i] as usize;
            for &next in &successors[offsets[node] as usize..offsets[node + 1] as usize] {
                if seen[next as usize] == 0 {
                    seen[next as usize] = 1;
                    queue.push(next);
                }
            }
        }
        first = end;
    }
    false
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn cannot_split_across_nested_reverse_or_transitive_edges() {
        let mut scratch = vec![u32::MAX; 4096];
        let edges = [(1800, 3), (16, 45), (1750, 2100), (2110, 2110), (4095, 2101)];
        assert_eq!(cuts(&edges, &mut scratch), [0, 2101, 4096]);
        assert!(cuts(&[(4095, 0)], &mut scratch).is_empty());
    }

    #[test]
    fn leaves_no_uncovered_points_or_empty_final_range() {
        let mut scratch = vec![0; 3072];
        let edges = [(1023, 0), (1024, 2047), (2047, 1024)];
        assert_eq!(cuts(&edges, &mut scratch), [0, 1024, 2048, 3072]);
        assert_eq!(cuts(&[], &mut scratch[..1025]), [0, 1024, 1025]);
        assert!(cuts(&[], &mut scratch[..1024]).is_empty());
    }

    #[test]
    fn reused_columns_isolate_guards_and_clip_unaligned_output() {
        let cuts = [0, 1450, 3000, 3500];
        let mut scratch = vec![0; 3500];
        let cols = Columns::assign(&cuts, 3, &[1, 2, 0, 2], &[1490, 3470, 2, 0], &mut scratch);
        assert_eq!(cols.width, 2);
        assert_eq!(cols.bit(0, 1449), Some(1));
        assert_eq!(cols.bit(1, 1450), Some(1));
        assert_eq!(cols.bit(0, 1450), None);
        assert_eq!(cols.bit(1, 1449), None);
        assert_eq!(cols.bit(2, 1490), Some(0));
        assert_eq!(cols.jobs(), [
            0,1,0,1450, 0,1,1024,1450, 1,1,1450,3000, 1,1,2474,3000,
            2,0,0,3500, 2,0,1024,3500, 2,0,2048,3500, 2,0,3072,3500,
        ]);
        let dense = Columns::assign(&cuts, 1, &[0, 0], &[0, 3456], &mut scratch);
        assert!(dense.jobs().is_empty());
        assert_eq!(dense.bit(0, 3456), Some(0));
    }

    #[test]
    fn shortcuts_reduce_distance_but_unreached_cycles_are_inconclusive() {
        let n = 2048u32;
        let mut offsets: Vec<_> = (0..n).chain([n - 1]).collect();
        let mut successors: Vec<_> = (1..n).collect();
        let mut indegree = vec![1; n as usize];
        indegree[0] = 0;
        let probe = |offsets: &[u32], successors: &[u32], indegree: &[u32]| {
            shallow(n as usize, offsets, successors, indegree, &mut vec![9; n as usize], &mut Vec::new())
        };
        assert!(!probe(&offsets, &successors, &indegree));
        // Keep the deep DFS path, but connect the source directly to all nodes.
        successors.extend(2..n);
        for offset in &mut offsets[1..] {
            *offset += n - 2;
        }
        indegree[2..].fill(2);
        assert!(probe(&offsets, &successors, &indegree));
        // A back edge to the only source makes every node non-root.
        successors.push(0);
        *offsets.last_mut().unwrap() += 1;
        indegree[0] = 1;
        assert!(!probe(&offsets, &successors, &indegree));
    }
}
