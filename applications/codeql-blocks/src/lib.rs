//! Shared CodeQL export formats and full relation checks for CPU and GPU.
use std::{fs, path::Path};

pub type Result<T, E = Box<dyn std::error::Error>> = std::result::Result<T, E>;
#[derive(Clone)]
pub struct Graph {
    pub nodes: Vec<(u32,)>,
    pub extended: Vec<(u32, u32)>,
    pub adapted: Vec<(u32, u32)>,
    pub roots: Vec<(u32,)>,
    pub bodies: Vec<(u32,)>,
    pub handlers: Vec<(u32, u32)>,
}

pub struct Blocks {
    pub primitive_members: Vec<[u32; 3]>,
    pub primitive_edges: Vec<[u32; 2]>,
    pub members: Vec<[u32; 3]>,
    pub edges: Vec<[u32; 2]>,
    pub lengths: Vec<[u32; 2]>,
    pub reachable_blocks: Vec<[u32; 1]>,
    pub loop_blocks: Vec<[u32; 1]>,
    pub reachable_nodes: Vec<[u32; 1]>,
    pub unreachable_nodes: Vec<[u32; 1]>,
}

fn rows<const N: usize>(dir: &Path, name: &str) -> Result<Vec<[u32; N]>> {
    let bytes = fs::read(dir.join(format!("{name}.u32")))?;
    if bytes.len() % (4 * N) != 0 {
        return Err(format!("truncated relation: {name}").into());
    }
    Ok(bytes
        .chunks_exact(4 * N)
        .map(|row| {
            std::array::from_fn(|i| u32::from_le_bytes(row[4 * i..4 * i + 4].try_into().unwrap()))
        })
        .collect())
}

pub fn load(dir: &Path) -> Result<Graph> {
    let unary = |name| {
        Ok::<_, Box<dyn std::error::Error>>(rows(dir, name)?.into_iter().map(|[n]| (n,)).collect())
    };
    let binary = |name| {
        Ok::<_, Box<dyn std::error::Error>>(
            rows(dir, name)?.into_iter().map(|[x, y]| (x, y)).collect(),
        )
    };
    Ok(Graph {
        nodes: unary("nodes")?,
        extended: binary("extended")?,
        adapted: binary("adapted")?,
        roots: unary("roots")?,
        bodies: unary("bodies")?,
        handlers: binary("handlers")?,
    })
}

fn compare<const N: usize>(dir: &Path, name: &str, mut actual: Vec<[u32; N]>) -> Result<()> {
    let expected = rows::<N>(dir, name)?;
    actual.sort_unstable();
    if actual != expected {
        let i = actual
            .iter()
            .zip(&expected)
            .take_while(|(a, b)| a == b)
            .count();
        return Err(format!(
            "{name}: actual {} CodeQL {}, first mismatch at {i}: {:?} vs {:?}",
            actual.len(),
            expected.len(),
            actual.get(i),
            expected.get(i)
        )
        .into());
    }
    eprintln!("exact\t{name}\t{}", actual.len());
    Ok(())
}

pub fn verify(dir: &Path, out: Blocks) -> Result<()> {
    compare(dir, "primitiveMembers", out.primitive_members)?;
    compare(dir, "primitiveEdges", out.primitive_edges)?;
    compare(dir, "members", out.members)?;
    compare(dir, "edges", out.edges)?;
    compare(dir, "lengths", out.lengths)?;
    compare(dir, "reachableBlocks", out.reachable_blocks)?;
    compare(dir, "loopBlocks", out.loop_blocks)?;
    compare(dir, "reachableNodes", out.reachable_nodes)?;
    compare(dir, "unreachableNodes", out.unreachable_nodes)
}

pub mod dominance {
    use super::{Path, Result, fs};
    pub type Edge = (u32, u32);
    use std::ops::Range;

    /// All ancestors remain visible in every window. The file stores exclusive
    /// ends in dense source-id order; a missing file means one whole relation.
    pub fn windows(path: &Path, edges: &[Edge]) -> Result<Vec<Range<usize>>> {
        let nodes = edges
            .iter()
            .map(|&(a, b)| a.max(b) as usize + 1)
            .max()
            .unwrap_or(0);
        let cuts = path.with_extension("cuts");
        if !cuts.try_exists()? {
            return Ok(vec![0..nodes]);
        }
        let mut ranges = Vec::new();
        let mut start = 0;
        for line in fs::read_to_string(cuts)?.lines() {
            let end = line.parse::<usize>()?;
            if end <= start || end > nodes {
                return Err("invalid source window".into());
            }
            ranges.push(start..end);
            start = end;
        }
        if start != nodes {
            return Err("incomplete source windows".into());
        }
        Ok(ranges)
    }

    /// Whether `pairs` lists, by increasing source, each source's whole path:
    /// every run starts at the immediate parent, follows real edges and
    /// finishes at a root. Checking each adjacent pair independently streams
    /// at memory speed. It proves a single-parent answer exact; any other
    /// answer or order is left to the oracle below.
    fn ordered_paths(edges: &[Edge], pairs: &[Edge], sources: &Range<usize>) -> bool {
        let count = edges
            .iter()
            .map(|&(a, b)| a.max(b) as usize + 1)
            .max()
            .unwrap_or(0);
        let mut parent = vec![u32::MAX; count];
        let mut expected = 0;
        for &(n, d) in edges {
            if std::mem::replace(&mut parent[n as usize], d) != u32::MAX {
                return false;
            }
            expected += usize::from(sources.contains(&(n as usize)));
        }
        let workers = std::thread::available_parallelism().map_or(1, usize::from);
        let chunk = pairs.len().div_ceil(workers).max(1);
        let runs = std::thread::scope(|scope| {
            let mut tasks = Vec::new();
            for (index, slice) in pairs.chunks(chunk).enumerate() {
                let mut prev = (index * chunk).checked_sub(1).map(|i| pairs[i]);
                let parent = &parent;
                tasks.push(scope.spawn(move || {
                    let mut starts = 0;
                    for &(n, d) in slice {
                        let from = match prev {
                            Some((p, ancestor)) if p == n => ancestor,
                            _ => {
                                if !sources.contains(&(n as usize))
                                    || prev.is_some_and(|(p, a)| {
                                        p >= n || parent.get(a as usize) != Some(&u32::MAX)
                                    })
                                {
                                    return None;
                                }
                                starts += 1;
                                n
                            }
                        };
                        if d as usize >= count || parent.get(from as usize) != Some(&d) {
                            return None;
                        }
                        prev = Some((n, d));
                    }
                    Some(starts)
                }));
            }
            tasks
                .into_iter()
                .map(|task| task.join().unwrap())
                .sum::<Option<usize>>()
        });
        runs == Some(expected)
            && pairs
                .last()
                .is_none_or(|&(_, a)| parent[a as usize] == u32::MAX)
    }

    /// `verify`, at memory speed when the rows come as ordered paths.
    pub fn verify_paths(edges: &[Edge], result: Vec<Edge>, sources: Range<usize>) -> Result<()> {
        if ordered_paths(edges, &result, &sources) {
            return Ok(());
        }
        verify(edges, result, sources)
    }

    // Independent positive reachability oracle: bucket the candidate output by node,
    // then consume exactly one slot per distinct ancestor visited in a DFS.
    // This detects both missing pairs and spurious/duplicate pairs without
    // sorting or retaining a second copy of the full transitive closure.
    fn bucket(rows: &[Edge], count: usize) -> (Vec<usize>, Vec<u32>) {
        let mut offsets = vec![0usize; count + 1];
        for &(n, _) in rows {
            offsets[n as usize] += 1;
        }
        let mut end = 0;
        for x in &mut offsets {
            end += *x;
            *x = end;
        }
        let mut data = vec![0; rows.len()];
        for &(n, d) in rows {
            offsets[n as usize] -= 1;
            data[offsets[n as usize]] = d;
        }
        (offsets, data)
    }

    pub fn verify(edges: &[Edge], result: Vec<Edge>, sources: Range<usize>) -> Result<()> {
        let count = edges
            .iter()
            .map(|&(a, b)| a.max(b) as usize + 1)
            .max()
            .unwrap_or(0);
        let (off, parent) = bucket(edges, count);
        let (pos, pairs) = bucket(&result, count);
        drop(result);
        let mut pending = vec![false; count];
        let mut visited = vec![usize::MAX; count];
        let mut stack = Vec::new();
        if pos[sources.start] != 0 || pos[sources.end] != pairs.len() {
            return Err("answer outside source window".into());
        }
        for n in sources {
            let mut remaining = pos[n + 1] - pos[n];
            for &d in &pairs[pos[n]..pos[n + 1]] {
                if std::mem::replace(&mut pending[d as usize], true) {
                    return Err(format!("duplicate ({n},{d})").into());
                }
            }
            stack.extend_from_slice(&parent[off[n]..off[n + 1]]);
            while let Some(d) = stack.pop() {
                let d = d as usize;
                if visited[d] == n {
                    continue;
                }
                visited[d] = n;
                if !std::mem::take(&mut pending[d]) {
                    return Err(format!("missing ({n},{d})").into());
                }
                remaining -= 1;
                stack.extend_from_slice(&parent[off[d]..off[d + 1]]);
            }
            if remaining != 0 {
                return Err(format!("{remaining} extra ancestors for {n}").into());
            }
        }
        Ok(())
    }

    pub fn load(path: &Path) -> Result<Vec<Edge>> {
        let bytes = fs::read(path)?;
        if bytes.len() % 8 != 0 {
            return Err("truncated parent file".into());
        }
        Ok(bytes
            .chunks_exact(8)
            .map(|r| {
                (
                    u32::from_le_bytes(r[..4].try_into().unwrap()),
                    u32::from_le_bytes(r[4..].try_into().unwrap()),
                )
            })
            .collect())
    }
}
