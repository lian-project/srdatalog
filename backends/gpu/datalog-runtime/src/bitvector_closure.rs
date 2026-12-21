//! Per-key bit-vector closure: the evaluation strategy chosen, by program shape, for
//! a stratum whose only member `R` has one recursive rule of the linear form
//!
//! `R(k̄, x) :- R(k̄, y), E(y, x) | E(x, y), G1(k̄, x), …, !N1(k̄, x), …`
//!
//! with `E`, every `Gi` and `Ni` in earlier strata. The least fixpoint is, per
//! key `k̄`, everything reachable from the seed points of `k̄` along the
//! propagation graph `y → x`, entering a point `x` only where every positive
//! guard holds and no negated guard does. Instead of one semi-naive round per
//! graph step (one host round trip, sort, subtract and merge each), it is
//! computed by chaotic iteration in reverse postorder of the propagation graph:
//! one device thread owns up to 32 keys within an edge-disjoint point range
//! and sweeps that range until a pass changes nothing. Keys confined to
//! different ranges can reuse the same bit. Columns and ranges converge
//! independently, so the propagation takes one launch.
//!
//! Unpinned guarded plans begin with sparse rounds and can switch to
//! partitioned closure. For controlled comparisons GPU_DATALOG_SWEEP selects
//! `0` (rounds), `1` (immediate whole graph), `partition` (immediate, split
//! at edge-free cuts) or `adaptive`. These never change the sharing policy.
//!
//! The fresh rows (closure minus seeds) are emitted once, sorted in the
//! relation's canonical packing, for the ordinary publication path.
use gpu_relational_runtime::{
    capture::RowSource, Buffer, RadixDirectoryRun, PackedField, Pool, RadixLayout, Result, SortedBatch,
    Word,
};
use cuda_core::LaunchConfig1D;
use std::sync::Arc;

mod partition;

/// The propagation edges: a row `(…, from, …, to, …)` of `rows` lets a key
/// that holds at point `from` reach point `to`. Field indices are in the
/// layout's packed field order.
pub struct Edges<'a> {
    pub rows: &'a dyn RowSource,
    pub from: usize,
    pub to: usize,
}

/// A guard on the entered point: `keys[m]` is the field of `rows` holding the
/// closed relation's `m`-th key field, `point` the field holding the point.
pub struct Guard<'a> {
    pub rows: &'a dyn RowSource,
    pub keys: Vec<usize>,
    pub point: usize,
    pub positive: bool,
}

/// Matrices larger than this fall back to semi-naive rounds.
const MAX_MATRIX_BYTES: usize = 6 << 30;

fn rows_u32(rows: &dyn RowSource) -> Result<(Vec<u32>, usize)> {
    let columns = rows.columns();
    let mut bytes = Vec::with_capacity(rows.len() * columns * 4);
    rows.write_u32_le(&mut bytes)?;
    let values = bytes
        .chunks_exact(4)
        .map(|chunk| u32::from_le_bytes(chunk.try_into().expect("4-byte chunk")))
        .collect();
    Ok((values, columns))
}

pub(crate) fn trace() -> bool {
    gpu_relational_runtime::trace_kernels() || std::env::var_os("GPU_DATALOG_TRACE_ROUNDS").is_some()
}

static DECLINES: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);

/// Closures declined so far in this process (the caller then ran its rounds).
pub fn declines() -> usize {
    DECLINES.load(std::sync::atomic::Ordering::Relaxed)
}

/// Every decline is counted and, under tracing, reported with what the
/// check cost before the caller falls back to its rounds.
pub(crate) fn decline<T>(reason: &str, started: std::time::Instant) -> Result<Option<T>> {
    DECLINES.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    if trace() {
        eprintln!("gpu_datalog_sweep_decline\treason={reason}\tms={:.3}", started.elapsed().as_secs_f64() * 1e3);
    }
    Ok(None)
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Strategy {
    Rounds,
    Whole,
    Partition,
    Adaptive,
}

impl Strategy {
    pub fn select(automatic: bool) -> Self {
        match std::env::var_os("GPU_DATALOG_SWEEP").as_deref().and_then(|s| s.to_str()) {
            Some("0") => Self::Rounds,
            Some("1") => Self::Whole,
            Some("partition") => Self::Partition,
            Some("adaptive") => Self::Adaptive,
            _ if automatic => Self::Adaptive,
            _ => Self::Whole,
        }
    }

    /// Seed publication increments the round counter to one. Budget a
    /// sparse step per 256 edges, capped at 32 launches or an estimated
    /// MiB of additional committed rows at the initial frontier width.
    pub fn attempt(self, edges: usize, seeds: usize, guarded_input: bool, observed: bool) -> Option<usize> {
        match self {
            Self::Rounds => None,
            Self::Adaptive if !guarded_input || edges == 0 => None,
            Self::Adaptive if !observed => {
                let rows = (1 << 20) / size_of::<u64>();
                Some(1 + (edges / 256).min(32).min(rows / seeds.max(1)))
            }
            _ => Some(1),
        }
    }

    /// A closure whose conditions cost a few launches to observe is tried
    /// once, straight after the seed publication.
    pub fn immediate(self) -> Option<usize> {
        (self != Self::Rounds).then_some(1)
    }
}

/// Fresh rows of the closure of `relation` (including any sparse prefix),
/// sorted in `relation`'s packing, or `None` when this shape or
/// size is not supported and the caller must run its rounds instead.
///
/// `keys` and `point` are field indices of `relation`'s packing.
pub fn closure<K: 'static, W: Word + 'static>(
    state: &RadixDirectoryRun<W, u64, ()>,
    relation: &RadixLayout<K, (), W, u64, ()>,
    keys: &[usize],
    point: usize,
    edges: Edges<'_>,
    guards: &[Guard<'_>],
    strategy: Strategy,
) -> Result<Option<SortedBatch<W>>> {
    let started = std::time::Instant::now();
    let adaptive = strategy == Strategy::Adaptive;
    let partitioned = adaptive || strategy == Strategy::Partition;
    let packing = relation.packing();
    let fields: Vec<PackedField> = packing.packed_fields().collect();
    if W::BITS != 64
        || fields.iter().any(|field| field.signed != 0 || field.bits > 32)
        || keys.len() + 1 != fields.len()
        || guards.iter().filter(|guard| guard.positive).count() > 1
    {
        return decline("packing or guard shape", started);
    }
    if edges.rows.len() == 0 {
        // No propagation edge: the closure is the seeds and nothing is fresh.
        if trace() {
            eprintln!("gpu_datalog_sweep\tnodes=0\tedges=0\tkeys=0\tseeds={}\tpasses=0\tfresh=0\tsorted=true\tms={:.3}",
                relation.len(), started.elapsed().as_secs_f64() * 1e3);
        }
        // SAFETY: an empty batch reads no row of its one-word buffer.
        let output = unsafe { Buffer::<W>::uninitialized(state.pool().clone(), 1)? };
        return Ok(Some(unsafe { SortedBatch::from_sorted(output, 0)? }));
    }
    if relation.len() == 0 {
        return decline("no seeds", started);
    }
    // Avoid copying a dominant guard back to the host for a very sparse
    // frontier. Sparse rounds can probe it directly in the existing layout.
    if adaptive && relation.len().saturating_mul(32) < edges.rows.len()
        && guards.iter().any(|g| g.positive && g.rows.len() > edges.rows.len())
    {
        return decline("sparse guarded frontier", started);
    }
    // Emission walks keys in key-word order, then points in code order: that is
    // the packed order exactly when the point is the least significant field.
    let sorted = fields[point].shift == 0;
    let key_word = |row: &[u32], at: &[usize]| -> u64 {
        keys.iter()
            .zip(at)
            .map(|(&field, &column)| (row[column] as u64) << fields[field].shift)
            .fold(0, |word, part| word | part)
    };

    let (seed_rows, arity) = rows_u32(relation)?;
    let seeds: Vec<(u64, u32)> = seed_rows
        .chunks_exact(arity)
        .map(|row| (key_word(row, keys), row[point]))
        .collect();
    let mut key_words: Vec<u64> = seeds.iter().map(|&(key, _)| key).collect();
    key_words.sort_unstable();
    key_words.dedup();
    let (edge_rows, edge_arity) = rows_u32(edges.rows)?;
    let pairs: Vec<(u32, u32)> = edge_rows
        .chunks_exact(edge_arity)
        .map(|row| (row[edges.from], row[edges.to]))
        .collect();
    let mut points: Vec<u32> = pairs
        .iter()
        .flat_map(|&(from, to)| [from, to])
        .chain(seeds.iter().map(|&(_, point)| point))
        .collect();
    points.sort_unstable();
    points.dedup();
    let nodes = points.len();
    let dense_words = key_words.len().div_ceil(32);
    if nodes > u32::MAX as usize / 2 || key_words.len() > u32::MAX as usize
        || (!partitioned && nodes.saturating_mul(dense_words).saturating_mul(12) > MAX_MATRIX_BYTES)
    {
        return decline("matrix budget", started);
    }
    // A declined bit-vector closure also pays to build the graph. On a contiguous domain
    // the rank is arithmetic, including for guards outside the graph.
    let base = points[0];
    let contiguous = (points[nodes - 1] - base) as usize == nodes - 1;
    let node = |code: u32| {
        if contiguous {
            let index = code.wrapping_sub(base);
            (index < nodes as u32).then_some(index)
        } else {
            points.binary_search(&code).ok().map(|index| index as u32)
        }
    };
    let key = |word: u64| key_words.binary_search(&word).ok().map(|index| index as u32);

    // Reverse postorder of the propagation graph: roots first, then the rest.
    let mut successor_offsets = vec![0u32; nodes + 1];
    let mut indegree = vec![0u32; nodes];
    let edge_nodes: Vec<(u32, u32)> = pairs
        .into_iter()
        .map(|(from, to)| (node(from).expect("edge point"), node(to).expect("edge point")))
        .collect();
    for &(from, to) in &edge_nodes {
        successor_offsets[from as usize + 1] += 1;
        indegree[to as usize] += 1;
    }
    for index in 0..nodes {
        successor_offsets[index + 1] += successor_offsets[index];
    }
    let mut successors = vec![0u32; edge_nodes.len()];
    let mut cursor = successor_offsets.clone();
    for &(from, to) in &edge_nodes {
        successors[cursor[from as usize] as usize] = to;
        cursor[from as usize] += 1;
    }
    let cuts = if partitioned { partition::cuts(&edge_nodes, &mut cursor[..nodes]) } else { Vec::new() };
    let whole = [0, nodes as u32];
    let ranges = if cuts.is_empty() { &whole[..] } else { &cuts[..] };
    let mut postorder = Vec::with_capacity(nodes);
    if partitioned {
        let span = ranges.windows(2).map(|p| p[1] - p[0]).max().unwrap() as usize;
        let fallback = adaptive && partition::shallow(
            span, &successor_offsets, &successors, &indegree, &mut cursor[..nodes], &mut postorder,
        );
        if trace() {
            eprintln!("gpu_datalog_sweep_plan\tnodes={nodes}\twords={dense_words}\tranges={}\tspan={span}\tfallback={fallback}", ranges.len() - 1);
        }
        if fallback {
            return decline("shallow propagation", started);
        }
        postorder.clear();
    }
    let mut visited = vec![false; nodes];
    let mut stack: Vec<(u32, u32)> = Vec::new();
    // Postorder is reversed below. Visit ranges in reverse so their original
    // boundaries are also the boundaries in RPO, including isolated seeds.
    let roots = ranges.windows(2).rev().flat_map(|pair| {
        let range = pair[0]..pair[1];
        range.clone().filter(|&index| indegree[index as usize] == 0).chain(range)
    });
    for root in roots {
        if visited[root as usize] {
            continue;
        }
        visited[root as usize] = true;
        stack.push((root, successor_offsets[root as usize]));
        while let Some(top) = stack.last_mut() {
            let (current, next) = *top;
            if next < successor_offsets[current as usize + 1] {
                top.1 += 1;
                let child = successors[next as usize];
                if !visited[child as usize] {
                    visited[child as usize] = true;
                    stack.push((child, successor_offsets[child as usize]));
                }
            } else {
                postorder.push(current);
                stack.pop();
            }
        }
    }
    let mut rpo = vec![0u32; nodes];
    for (position, &index) in postorder.iter().rev().enumerate() {
        rpo[index as usize] = position as u32;
    }
    // Predecessors in RPO numbering, CSR.
    let mut predecessor_offsets = vec![0u32; nodes + 1];
    for &(_, to) in &edge_nodes {
        predecessor_offsets[rpo[to as usize] as usize + 1] += 1;
    }
    for index in 0..nodes {
        predecessor_offsets[index + 1] += predecessor_offsets[index];
    }
    let mut predecessors = vec![0u32; edge_nodes.len()];
    let mut cursor = predecessor_offsets.clone();
    for &(from, to) in &edge_nodes {
        let slot = &mut cursor[rpo[to as usize] as usize];
        predecessors[*slot as usize] = rpo[from as usize];
        *slot += 1;
    }

    let mut seed_pairs: (Vec<u32>, Vec<u32>) = seeds.iter().map(|&(word, code)| {
        (key(word).expect("seed key"), rpo[node(code).expect("seed point") as usize])
    }).unzip();
    let columns = partition::Columns::assign(
        &cuts, key_words.len(), &seed_pairs.0, &seed_pairs.1, &mut cursor[..nodes],
    );
    let words = columns.width.div_ceil(32);
    let cells = nodes.checked_mul(words).ok_or("bit-vector closure matrix overflow")?;
    if cells.saturating_mul(12) > MAX_MATRIX_BYTES {
        return decline("matrix budget", started);
    }
    for (k, &rank) in seed_pairs.0.iter_mut().zip(&seed_pairs.1) {
        *k = columns.bit(*k, rank).expect("key owns every seed");
    }

    // Restrict each guard to its logical key's domain before remapping.
    let collect = |rows: &[u32], arity: usize, at: &[usize], point: usize| -> (Vec<u32>, Vec<u32>) {
        let (mut key_list, mut node_list) = (Vec::new(), Vec::new());
        for row in rows.chunks_exact(arity) {
            if let (Some(k), Some(n)) = (key(key_word(row, at)), node(row[point])) {
                let rank = rpo[n as usize];
                if let Some(bit) = columns.bit(k, rank) {
                    key_list.push(bit);
                    node_list.push(rank);
                }
            }
        }
        (key_list, node_list)
    };
    let mut kill = (Vec::new(), Vec::new());
    let mut positive = None;
    for guard in guards {
        let (rows, guard_arity) = rows_u32(guard.rows)?;
        let pairs = collect(&rows, guard_arity, &guard.keys, guard.point);
        if guard.positive {
            positive = Some(pairs);
        } else {
            kill.0.extend(pairs.0);
            kill.1.extend(pairs.1);
        }
    }

    let pool = state.pool().clone();
    let module = module(&pool)?;
    let stream = pool.stream();
    let launch = |items: usize| LaunchConfig1D::new(items.div_ceil(256).clamp(1, 142 * 32) as u32, 256, 0);
    let scatter = |pairs: &(Vec<u32>, Vec<u32>), matrix: &Buffer<u32>| -> Result<()> {
        if pairs.0.is_empty() {
            return Ok(());
        }
        let key_list = Buffer::from_host_async(pool.clone(), &pairs.0)?;
        let node_list = Buffer::from_host_async(pool.clone(), &pairs.1)?;
        module.scatter_bits(
            stream, &module.prepare_scatter_bits(launch(pairs.0.len()))?,
            key_list.ptr(), node_list.ptr(), pairs.0.len() as u32, words as u32, matrix.ptr(),
        )?;
        Ok(())
    };
    let allowed = match &positive {
        Some(pairs) => {
            let allowed = Buffer::<u32>::zeroed(pool.clone(), cells)?;
            scatter(pairs, &allowed)?;
            allowed
        }
        None => {
            // SAFETY: the memset below initializes every word.
            let allowed = unsafe { Buffer::<u32>::uninitialized(pool.clone(), cells)? };
            unsafe {
                cuda_core::simt::memory::memset_d8_async(allowed.cu_deviceptr(), 0xff, cells * 4, stream.cu_stream())?;
            }
            allowed
        }
    };
    let seed_matrix = Buffer::<u32>::zeroed(pool.clone(), cells)?;
    if !kill.0.is_empty() {
        scatter(&kill, &seed_matrix)?;
        module.clear_killed(stream, &module.prepare_clear_killed(launch(cells))?, allowed.ptr(), seed_matrix.ptr(), cells as u64)?;
        unsafe {
            cuda_core::simt::memory::memset_d8_async(seed_matrix.cu_deviceptr(), 0, cells * 4, stream.cu_stream())?;
        }
    }
    scatter(&seed_pairs, &seed_matrix)?;
    let reached = Buffer::<u32>::zeroed(pool.clone(), cells)?;
    unsafe {
        cuda_core::simt::memory::memcpy_dtod_async(reached.cu_deviceptr(), seed_matrix.cu_deviceptr(), cells * 4, stream.cu_stream())?;
    }
    let offsets = Buffer::from_host_async(pool.clone(), &predecessor_offsets)?;
    let preds = Buffer::from_host_async(pool.clone(), &predecessors)?;
    let passes = Buffer::<u32>::zeroed(pool.clone(), 1)?;
    let warps = words.div_ceil(32);
    if cuts.is_empty() {
        module.sweep(
            stream, &module.prepare_sweep(LaunchConfig1D::new(warps as u32, 32, 0))?,
            allowed.ptr(), reached.ptr(), offsets.ptr(), preds.ptr(), nodes as u32, words as u32, passes.ptr(),
        )?;
    } else {
        // At most one block per matrix cell; the matrix budget bounds grid.x.
        let grid = (cuts.len() - 1) * warps;
        let bounds = Buffer::from_host_async(pool.clone(), &cuts)?;
        module.sweep_partitioned(
            stream, &module.prepare_sweep_partitioned(LaunchConfig1D::new(grid as u32, 32, 0))?,
            allowed.ptr(), reached.ptr(), offsets.ptr(), preds.ptr(), bounds.ptr(), warps as u32,
            words as u32, passes.ptr(),
        )?;
    }
    drop(allowed);

    // Emission: one block per (key, 1024-point chunk) in key-major order.
    let chunks = nodes.div_ceil(1024);
    let jobs = columns.jobs();
    let blocks = if jobs.is_empty() { key_words.len() * chunks } else { jobs.len() / 4 };
    let job_ids = (!jobs.is_empty()).then(|| Buffer::from_host_async(pool.clone(), &jobs)).transpose()?;
    let ids = job_ids.as_ref().map_or(std::ptr::null(), |ids| ids.ptr() as *const u32);
    if trace() {
        eprintln!("gpu_datalog_sweep_emission\tblocks={blocks}\tdense={}\twords={words}\tdense_words={dense_words}", key_words.len() * chunks);
    }
    let order = Buffer::from_host_async(pool.clone(), &rpo)?;
    let point_words: Vec<u64> = points.iter().map(|&code| (code as u64) << fields[point].shift).collect();
    let point_words = Buffer::from_host_async(pool.clone(), &point_words)?;
    let key_list = Buffer::from_host_async(pool.clone(), &key_words)?;
    let counts = Buffer::<u32>::zeroed(pool.clone(), blocks)?;
    let grid = blocks.clamp(1, 142 * 64) as u32;
    module.emit_count(
        stream, &module.prepare_emit_count(LaunchConfig1D::new(grid, 256, 4))?,
        reached.ptr(), seed_matrix.ptr(), order.ptr(), nodes as u32, ids, blocks as u64,
        words as u32, chunks as u32, counts.ptr(),
    )?;
    let (starts, total) = gpu_relational_runtime::interval::exclusive_scan(&counts)?;
    let mut readback = [0u64; 1];
    let mut swept = [0u32; 1];
    unsafe {
        cuda_core::simt::memory::memcpy_dtoh_async(readback.as_mut_ptr(), total.cu_deviceptr(), 8, stream.cu_stream())?;
        cuda_core::simt::memory::memcpy_dtoh_async(swept.as_mut_ptr(), passes.cu_deviceptr(), 4, stream.cu_stream())?;
    }
    gpu_relational_runtime::record_readback();
    stream.synchronize()?;
    let fresh = usize::try_from(readback[0])?;
    // SAFETY: emit_write initializes exactly `fresh` rows.
    let output = unsafe { Buffer::<W>::uninitialized(pool.clone(), fresh.max(1))? };
    if fresh != 0 {
        module.emit_write(
            stream, &module.prepare_emit_write(LaunchConfig1D::new(grid, 256, 64))?,
            reached.ptr(), seed_matrix.ptr(), order.ptr(), nodes as u32, ids, blocks as u64,
            words as u32, chunks as u32, counts.ptr(), starts.ptr(), key_list.ptr(), point_words.ptr(),
            output.ptr().cast::<u64>(),
        )?;
    }
    drop((reached, seed_matrix, counts, starts));
    let batch = if sorted || fresh == 0 {
        // SAFETY: key-major, point-minor emission of distinct cells is the
        // packed order when the point is the least significant field.
        unsafe { SortedBatch::from_sorted(output, fresh)? }
    } else {
        // SAFETY: distinct (key, point) cells pack to distinct words.
        unsafe { state.sort_known_unique(&output, fresh)? }
    };
    if trace() {
        stream.synchronize()?;
        eprintln!(
            "gpu_datalog_sweep\tnodes={nodes}\tedges={}\tkeys={}\tseeds={}\tpasses={}\tfresh={fresh}\tsorted={sorted}\tms={:.3}",
            edge_nodes.len(), key_words.len(), seeds.len(), swept[0], started.elapsed().as_secs_f64() * 1e3,
        );
    }
    Ok(Some(batch))
}

/// Immediate bit-vector closure plans load at program entry. Automatic plans load lazily
/// so a short fixpoint pays neither module load, even in a mixed binary.
pub fn preload(pool: &Pool) -> Result<()> {
    let started = std::time::Instant::now();
    module(pool)?;
    gpu_relational_runtime::interval::preload(pool)?;
    if trace() {
        eprintln!("gpu_datalog_sweep_preload\tms={:.3}", started.elapsed().as_secs_f64() * 1e3);
    }
    Ok(())
}

thread_local! {
    static MODULE: std::cell::RefCell<Option<(Arc<cuda_core::CudaContext>, std::rc::Rc<sweep_kernels::LoadedModule>)>> =
        const { std::cell::RefCell::new(None) };
}

fn module(pool: &Pool) -> Result<std::rc::Rc<sweep_kernels::LoadedModule>> {
    MODULE.with(|cache| {
        if let Some((context, module)) = cache.borrow().as_ref() {
            if Arc::ptr_eq(context, pool.context()) {
                return Ok(module.clone());
            }
        }
        let module = std::rc::Rc::new(unsafe { sweep_kernels::load(pool.context())? });
        *cache.borrow_mut() = Some((pool.context().clone(), module.clone()));
        Ok(module)
    })
}

#[cuda_host::cuda_module]
mod sweep_kernels {
    use cuda_device::{
        atomic::{AtomicOrdering::Relaxed, DeviceAtomicU32},
        device, kernel, launch_bounds, launch_contract, thread, warp, DynamicSharedArray,
    };

    /// OR bit `key % 32` into `matrix[node][key / 32]` for every pair.
    #[kernel]
    #[launch_bounds(256)]
    #[launch_contract(domain = 1, block = (256, 1, 1))]
    pub fn scatter_bits(keys: *const u32, nodes: *const u32, n: u32, words: u32, matrix: *mut u32) {
        let mut i = thread::index_1d().get() as usize;
        let stride = thread::gridDim_x() as usize * 256;
        while i < n as usize {
            unsafe {
                let key = *keys.add(i);
                let node = *nodes.add(i) as usize;
                let cell = matrix.add(node * words as usize + (key / 32) as usize);
                DeviceAtomicU32::from_ptr(cell).fetch_or(1u32 << (key % 32), Relaxed);
            }
            i += stride;
        }
    }

    /// `allowed &= !killed`, elementwise.
    #[kernel]
    #[launch_bounds(256)]
    #[launch_contract(domain = 1, block = (256, 1, 1))]
    pub fn clear_killed(allowed: *mut u32, killed: *const u32, cells: u64) {
        let mut i = thread::index_1d().get() as u64;
        let stride = thread::gridDim_x() as u64 * 256;
        while i < cells {
            unsafe {
                *allowed.add(i as usize) &= !*killed.add(i as usize);
            }
            i += stride;
        }
    }

    /// One thread per 32-key column: Gauss-Seidel passes over the points in
    /// reverse postorder until a pass changes nothing. The previous point's
    /// value stays in a register, so straight chains read no predecessor.
    #[kernel]
    #[launch_bounds(32)]
    #[launch_contract(domain = 1, block = (32, 1, 1))]
    pub fn sweep(
        allowed: *const u32,
        reached: *mut u32,
        offsets: *const u32,
        preds: *const u32,
        nodes: u32,
        words: u32,
        passes: *mut u32,
    ) {
        let column = thread::index_1d().get() as usize;
        sweep_range(allowed, reached, offsets, preds, 0, nodes as usize, column, words as usize, passes);
    }

    #[kernel]
    #[launch_bounds(32)]
    #[launch_contract(domain = 1, block = (32, 1, 1))]
    pub fn sweep_partitioned(
        allowed: *const u32, reached: *mut u32, offsets: *const u32, preds: *const u32,
        bounds: *const u32, warps: u32, words: u32, passes: *mut u32,
    ) {
        let block = thread::blockIdx_x();
        let range = (block / warps) as usize;
        let column = ((block % warps) * 32 + thread::threadIdx_x()) as usize;
        let (first, end) = unsafe { (*bounds.add(range), *bounds.add(range + 1)) };
        sweep_range(allowed, reached, offsets, preds, first as usize, end as usize, column, words as usize, passes);
    }

    // No predecessor can be in another range. Each thread is the only
    // writer of its column in [first, count), including across repeated passes.
    #[device]
    fn sweep_range(
        allowed: *const u32, reached: *mut u32, offsets: *const u32, preds: *const u32,
        first: usize, count: usize, column: usize, width: usize, passes: *mut u32,
    ) {
        if column >= width {
            return;
        }
        let mut pass = 0u32;
        loop {
            let mut changed = false;
            let mut carry = 0u32;
            unsafe {
                let mut begin = *offsets.add(first);
                // Every range is nonempty. Pipeline loads within this range.
                let mut next_end = *offsets.add(first + 1);
                let mut next_allowed = *allowed.add(first * width + column);
                let mut next_reached = *reached.add(first * width + column);
                let mut y = first;
                while y < count {
                    let end = next_end;
                    let gate = next_allowed;
                    let held = next_reached;
                    if y + 1 < count {
                        next_end = *offsets.add(y + 2);
                        next_allowed = *allowed.add((y + 1) * width + column);
                        next_reached = *reached.add((y + 1) * width + column);
                    }
                    let mut incoming = 0u32;
                    let mut edge = begin;
                    while edge < end {
                        let p = *preds.add(edge as usize) as usize;
                        incoming |= if p + 1 == y { carry } else { *reached.add(p * width + column) };
                        edge += 1;
                    }
                    let value = held | (incoming & gate);
                    if value != held {
                        *reached.add(y * width + column) = value;
                        changed = true;
                        // A later point's prefetched value may be stale only
                        // if it is this point; it is not (y + 1 != y).
                    }
                    carry = value;
                    begin = end;
                    y += 1;
                }
            }
            pass += 1;
            if !changed {
                break;
            }
        }
        unsafe { DeviceAtomicU32::from_ptr(passes) }.fetch_max(pass, Relaxed);
    }

    #[device]
    fn emission_job(ids: *const u32, block: u64, chunks: u32, points: u32) -> (u32, u32, u32, u32) {
        if ids.is_null() {
            let key = (block / chunks as u64) as u32;
            return (key, key, (block % chunks as u64) as u32 * 1024, points);
        }
        unsafe {
            let job = ids.add(4 * block as usize);
            (*job, *job.add(1), *job.add(2), *job.add(3))
        }
    }

    #[device]
    fn fresh_bit(
        reached: *const u32, seeds: *const u32, order: *const u32, j: u32, points: u32,
        words: u32, word: usize, bit: u32,
    ) -> bool {
        if j >= points {
            return false;
        }
        unsafe {
            let cell = *order.add(j as usize) as usize * words as usize + word;
            (*reached.add(cell) & !*seeds.add(cell)) & bit != 0
        }
    }

    /// Fresh cells per (key, 1024-point chunk), points in code order.
    #[kernel]
    #[launch_bounds(256)]
    #[launch_contract(domain = 1, block = (256, 1, 1), dynamic_shared_range = (4, 4))]
    pub fn emit_count(
        reached: *const u32, seeds: *const u32, order: *const u32, points: u32, ids: *const u32, total: u64,
        words: u32, chunks: u32, counts: *mut u32,
    ) {
        let shared = DynamicSharedArray::<u32>::get();
        let tid = thread::threadIdx_x();
        let mut block = thread::blockIdx_x() as u64;
        while block < total {
            let (_, slot, start, end) = emission_job(ids, block, chunks, points);
            if tid == 0 {
                unsafe { *shared = 0 };
            }
            thread::sync_threads();
            let (word, bit) = ((slot / 32) as usize, 1u32 << (slot % 32));
            let mut local = 0u32;
            let mut round = 0u32;
            while round < 4 {
                let j = start + round * 256 + tid;
                local += fresh_bit(reached, seeds, order, j, end, words, word, bit) as u32;
                round += 1;
            }
            if local != 0 {
                unsafe { DeviceAtomicU32::from_ptr(shared) }.fetch_add(local, Relaxed);
            }
            thread::sync_threads();
            if tid == 0 {
                unsafe { *counts.add(block as usize) = *shared };
            }
            thread::sync_threads();
            block += thread::gridDim_x() as u64;
        }
    }

    /// Write each fresh cell's packed word at its ordered position.
    #[kernel]
    #[launch_bounds(256)]
    #[launch_contract(domain = 1, block = (256, 1, 1), dynamic_shared_range = (64, 64))]
    pub fn emit_write(
        reached: *const u32, seeds: *const u32, order: *const u32, points: u32, ids: *const u32, total: u64,
        words: u32, chunks: u32, counts: *const u32, starts: *const u64, key_words: *const u64,
        point_words: *const u64, output: *mut u64,
    ) {
        let warp_counts = DynamicSharedArray::<u32>::get();
        let tid = thread::threadIdx_x();
        let (warp_id, lane) = (tid / 32, warp::lane_id());
        let mut block = thread::blockIdx_x() as u64;
        while block < total {
            // Block-uniform skip: no lane bypasses a sibling's barrier.
            if unsafe { *counts.add(block as usize) } == 0 {
                block += thread::gridDim_x() as u64;
                continue;
            }
            let (key, slot, start, end) = emission_job(ids, block, chunks, points);
            let (word, bit) = ((slot / 32) as usize, 1u32 << (slot % 32));
            let base = unsafe { *key_words.add(key as usize) };
            let mut position = unsafe { *starts.add(block as usize) };
            let mut round = 0u32;
            while round < 4 {
                let j = start + round * 256 + tid;
                let fresh = fresh_bit(reached, seeds, order, j, end, words, word, bit);
                let ballot = warp::ballot_sync(u32::MAX, fresh);
                if lane == 0 {
                    unsafe { *warp_counts.add(warp_id as usize) = ballot.count_ones() };
                }
                thread::sync_threads();
                let mut before = 0u32;
                let mut all = 0u32;
                let mut w = 0u32;
                while w < 8 {
                    let c = unsafe { *warp_counts.add(w as usize) };
                    if w < warp_id {
                        before += c;
                    }
                    all += c;
                    w += 1;
                }
                if fresh {
                    let at = position + (before + (ballot & warp::lanemask_lt()).count_ones()) as u64;
                    unsafe { *output.add(at as usize) = base | *point_words.add(j as usize) };
                }
                position += all as u64;
                thread::sync_threads();
                round += 1;
            }
            block += thread::gridDim_x() as u64;
        }
    }

}
