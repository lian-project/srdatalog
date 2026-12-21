//! Parallel ingestion of text fact files and static dictionaries, shared by
//! the analysis applications.
//!
//! A file is cut into chunks of whole lines. Chunks decode on the Rayon pool
//! and their results keep file order, so a caller that publishes symbols chunk
//! by chunk assigns the identities a sequential reader would.
use rayon::prelude::*;

pub type Error = Box<dyn std::error::Error + Send + Sync>;

const CHUNK: usize = 64 << 10;
const ROWS: usize = 16 << 10;

/// A decode failure and its 1-based line in the file.
#[derive(Debug)]
pub struct LineError {
    pub line: usize,
    pub error: Error,
}

impl std::fmt::Display for LineError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}: {}", self.line, self.error)
    }
}

impl std::error::Error for LineError {}

/// Decode every line of `bytes` (terminators as [`str::lines`]). Each chunk
/// starts from `state()`; `decode` returns the row of one line, or `None` to
/// skip it. The first failing line in file order is reported.
pub fn lines<'a, T: Send, S: Send>(
    bytes: &'a [u8],
    state: impl Fn() -> S + Sync,
    decode: impl Fn(&mut S, &'a str) -> Result<Option<T>, Error> + Sync,
) -> Result<Vec<(S, Vec<T>)>, LineError> {
    let mut chunks = Vec::new();
    let mut rest = bytes;
    while !rest.is_empty() {
        let end = rest.get(CHUNK..).and_then(|tail| memchr::memchr(b'\n', tail)).map_or(rest.len(), |i| CHUNK + i + 1);
        chunks.push(&rest[..end]);
        rest = &rest[end..];
    }
    let decoded: Vec<Result<(S, Vec<T>), (usize, Error)>> = chunks
        .par_iter()
        .map(|chunk| {
            let mut state = state();
            let mut rows = Vec::new();
            let mut rest = *chunk;
            let mut line = 0;
            while !rest.is_empty() {
                line += 1;
                let end = memchr::memchr(b'\n', rest).unwrap_or(rest.len());
                let (text, tail) = (&rest[..end], rest.get(end + 1..).unwrap_or(&[]));
                rest = tail;
                let text = text.strip_suffix(b"\r").unwrap_or(text);
                let text = std::str::from_utf8(text).map_err(|e| (line, e.into()))?;
                if let Some(row) = decode(&mut state, text).map_err(|e| (line, e))? {
                    rows.push(row);
                }
            }
            Ok((state, rows))
        })
        .collect();
    let mut parts = Vec::with_capacity(decoded.len());
    for (index, part) in decoded.into_iter().enumerate() {
        match part {
            Ok(part) => parts.push(part),
            Err((line, error)) => {
                let before: usize = chunks[..index].iter().map(|chunk| memchr::memchr_iter(b'\n', chunk).count()).sum();
                return Err(LineError { line: before + line, error });
            }
        }
    }
    Ok(parts)
}

/// Sorted distinct rows: a relation is a set of complete rows.
pub fn set<T: Ord + Send>(parts: impl IntoIterator<Item = Vec<T>>) -> Vec<T> {
    let mut parts: Vec<Vec<T>> = parts.into_iter().collect();
    let mut rows = Vec::with_capacity(parts.iter().map(Vec::len).sum());
    for part in &mut parts {
        rows.append(part);
    }
    rows.par_sort_unstable();
    rows.dedup();
    rows
}

/// Sorted distinct words of `rows`; `words` appends every word of one row.
pub fn words<R: Sync, W: Ord + Send>(rows: &[R], words: impl Fn(&R, &mut Vec<W>) + Sync) -> Vec<W> {
    set(rows
        .par_chunks(ROWS)
        .map(|chunk| {
            let mut part = Vec::new();
            for row in chunk {
                words(row, &mut part);
            }
            part.sort_unstable();
            part.dedup();
            part
        })
        .collect::<Vec<_>>())
}

/// `rows` mapped in order.
pub fn map<R: Send, O: Send>(rows: Vec<R>, row: impl Fn(R) -> O + Sync) -> Vec<O> {
    rows.into_par_iter().with_min_len(ROWS).map(&row).collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn numbers(text: &str) -> Result<Vec<u64>, LineError> {
        let parts = lines(text.as_bytes(), || (), |_, line| if line.is_empty() { Ok(None) } else { Ok(Some(line.parse::<u64>()?)) })?;
        Ok(parts.into_iter().flat_map(|(_, rows)| rows).collect())
    }

    #[test]
    fn lines_keep_file_order_across_chunks_and_report_the_first_bad_line() {
        let count = 3 * CHUNK;
        let mut text: String = (0..count).map(|i| format!("{i}\r\n")).collect();
        text.push_str("\n7");
        let rows = numbers(&text).unwrap();
        assert_eq!(rows.len(), count + 1);
        assert!(rows[..count].iter().copied().eq(0..count as u64));
        assert_eq!(rows[count], 7);

        let bad: String = (0..count).map(|i| if i == count - 5 || i == 40 { "x\n".into() } else { format!("{i}\n") }).collect();
        assert_eq!(numbers(&bad).unwrap_err().line, 41);
        assert_eq!(numbers("1\n\u{fffd}\n").unwrap_err().line, 2);
        assert_eq!(lines(b"1\n\xff\n", || (), |_, _| Ok(Some(()))).unwrap_err().line, 2);
    }

    #[test]
    fn chunk_states_publish_first_sight_in_file_order() {
        let text: String = (0..2 * CHUNK).map(|i| format!("s{}\n", i % 7 + i / CHUNK)).collect();
        let parts = lines(text.as_bytes(), Vec::new, |seen: &mut Vec<&str>, line| {
            if !seen.contains(&line) {
                seen.push(line);
            }
            Ok(None::<()>)
        })
        .unwrap();
        let mut order = Vec::new();
        for (seen, _) in parts {
            for name in seen {
                if !order.contains(&name) {
                    order.push(name);
                }
            }
        }
        assert_eq!(order, ["s0", "s1", "s2", "s3", "s4", "s5", "s6", "s7"]);
    }

    #[test]
    fn sets_words_and_maps_match_their_sequential_definitions() {
        let rows: Vec<(u64, u64)> = (0..3 * ROWS as u64).map(|i| (i % 11, i / 5)).rev().collect();
        let mut sorted = rows.clone();
        sorted.sort_unstable();
        sorted.dedup();
        assert_eq!(set([rows[..7].to_vec(), rows[7..].to_vec(), rows.clone()]), sorted);
        let mut all: Vec<u64> = rows.iter().flat_map(|r| [r.0, r.1]).collect();
        all.sort_unstable();
        all.dedup();
        assert_eq!(words(&rows, |r, out| out.extend([r.0, r.1])), all);
        assert_eq!(map(rows.clone(), |r| r.0 + r.1), rows.iter().map(|r| r.0 + r.1).collect::<Vec<_>>());
    }
}
