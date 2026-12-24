//! A segment is only a witness in the recursive jump-table rules. For a table
//! start x, retain the greatest end of any segment beginning at or before x.
//! No assumption about the ordering of x and the wrapping read end is needed.

/// Input starts and ends are static unsigned codes, hence ordered. Only the
/// peak is decoded. The inclusive upper bound is a cut in *code* space, not
/// necessarily a dictionary word. See doc/formal/proofs/calculus/SegmentCover.v.
pub(super) fn cover(segments: &mut [(u32, u32)]) -> Vec<(u32, u32, u32)> {
    segments.sort_unstable();
    let mut ranges = Vec::with_capacity(segments.len());
    for &(begin, end) in segments.iter() {
        if let Some((lo, hi, peak)) = ranges.last_mut() {
            if end <= *peak {
                continue;
            }
            if begin == *lo {
                *peak = end;
                continue;
            }
            // Sorted, distinct starts: begin > lo, so the cut cannot underflow.
            *hi = begin - 1;
        }
        ranges.push((begin, u32::MAX, end));
    }
    ranges
}

#[cfg(test)]
mod tests {
    use crate::{Facts, code_u, encode_inputs};

    #[test]
    fn table_start_selects_one_witness_even_across_gaps_and_wrapping_reads() {
        let max = u64::MAX;
        let far = 1_u64 << 45;
        let segments = [(20, 40), (3, 9), (3, 16), (7, 8), (10, 16), (20, 40),
                        (far, far + 4), (far + 1, far + 2), (max, max)];
        let starts = [0, 2, 3, 7, 10, 16, 19, 20, 40, far - 1, far, far + 1, far + 5, max - 1, max];
        let facts = Facts {
            r_data_segment: segments.to_vec(),
            r_mem: starts.map(|x| (x, 4, 0, 0)).to_vec(),
            ..Facts::default()
        };
        let (coded, words) = encode_inputs(facts).unwrap();
        for x in starts {
            let key = code_u(&words, x);
            let mut hits = coded.r_segment_cover.iter().filter(|&&(lo, hi, _)| lo <= key && key <= hi);
            let peak = hits.next().map(|&(_, _, p)| words.dec_u(p));
            assert!(hits.next().is_none(), "overlapping cells at {x}");
            for y in starts.into_iter().chain([x.wrapping_add(4), 17, 21, far + 4]) {
                let expected = segments.iter().any(|&(b, e)| b <= x && y <= e);
                assert_eq!(peak.is_some_and(|e| y <= e), expected, "table={x}, end={y}");
            }
        }
    }

    #[test]
    fn empty_prefix_is_not_a_zero_endpoint() {
        assert!(super::cover(&mut []).is_empty());
        assert_eq!(super::cover(&mut [(0, 0), (1, 0), (u32::MAX, 1)]),
                   [(0, u32::MAX - 1, 0), (u32::MAX, u32::MAX, 1)]);
    }
}
