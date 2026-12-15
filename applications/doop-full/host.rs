use rayon::slice::ParallelSliceMut;

fn equal_range<T, K: Ord>(rows: &[T], key: K, project: impl Fn(&T) -> K) -> &[T] {
    let at = rows.partition_point(|x| project(x) < key);
    let tail = &rows[at..];
    if tail.first().is_none_or(|x| project(x) != key) {
        return &[];
    }
    if tail.get(1).is_none_or(|x| project(x) != key) {
        return &tail[..1];
    }
    &tail[..2 + tail[2..].partition_point(|x| project(x) == key)]
}

// Split the outer scan, not the match range: each probe sees its complete
// equivalence class. Indexed collection preserves source order before union.
fn probe_chunks<T: Sync, U: Send>(
    input: &[T],
    rows: &mut Vec<U>,
    probe: impl Fn(&[T], &mut Vec<U>) + Sync,
) {
    use rayon::prelude::*;
    const BLOCK: usize = 4096;
    if input.len() < 2 * BLOCK || rayon::current_num_threads() == 1 {
        probe(input, rows);
        return;
    }
    let parts: Vec<_> = input
        .par_chunks(BLOCK)
        .map(|chunk| {
            let mut part = Vec::new();
            probe(chunk, &mut part);
            part
        })
        .collect();
    rows.reserve(parts.iter().map(Vec::len).sum());
    for mut part in parts {
        rows.append(&mut part);
    }
}
