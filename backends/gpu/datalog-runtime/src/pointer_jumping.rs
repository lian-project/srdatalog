//! DL-PointerJumping: the closure of a propagation step whose entered points
//! have one successor,
//!
//! `R(k̄, x) :- R(k̄, y), E(y, x)`.
//!
//! A committed row `(k̄, x0)` then derives exactly the rows `(k̄, E^i(x0))`,
//! `i ≥ 1`: the path from `x0` to its root. Pointer jumping gives every point
//! its path length and root in `⌈log2 n⌉` launches. One scan sizes each
//! committed row's slice and one launch writes it, 32 lanes per row, each
//! lane walking every 32nd point of the path.
//!
//! Four conditions are observed on the device before a row is written, and the
//! caller runs its rounds when one fails. Source evidence only proposes this
//! realization; it is never trusted.
//!
//! - dense: the point codes span at most twice the rows read, so a point is
//!   an array index;
//! - function: no point with two outgoing edges is a committed point or an
//!   edge target, so no path passes through one;
//! - acyclic: every committed point's path is shorter than the point count;
//! - disjoint: `(k̄, x0) ↦ (k̄, root(x0))` is injective. Two paths of one forest
//!   meet exactly when they end at the same root, so no row is written twice
//!   and none equals a committed row. Keys with one committed row each
//!   satisfy it without a comparison.
//!
//! The result is therefore a duplicate-free bag disjoint from `R`: no sort,
//! membership test or merge is needed to make it a set.
use crate::bitvector_closure::{decline, trace};
use cuda_core::LaunchConfig1D;
use gpu_relational_runtime::{
    interval::read_u64, Buffer, OutputStaging, PackedField, RadixDirectoryRun, RadixLayout, Result, ScalarTuple,
    SortedBatch, Word,
};
use std::{any::Any, marker::PhantomData, sync::Arc};

thread_local! {
    static MODULE: std::cell::RefCell<Option<(Arc<cuda_core::CudaContext>, std::rc::Rc<kernels::LoadedModule>)>> =
        const { std::cell::RefCell::new(None) };
}

fn module(pool: &gpu_relational_runtime::Pool) -> Result<std::rc::Rc<kernels::LoadedModule>> {
    MODULE.with(|cache| {
        if let Some((context, module)) = cache.borrow().as_ref() {
            if Arc::ptr_eq(context, pool.context()) {
                return Ok(module.clone());
            }
        }
        let module = std::rc::Rc::new(unsafe { kernels::load(pool.context())? });
        *cache.borrow_mut() = Some((pool.context().clone(), module.clone()));
        Ok(module)
    })
}

/// The rows the step adds to `relation`'s committed rows, in no particular
/// order, or `None` when a condition above fails or the layouts are not
/// single-word unsigned keys. With `whole`, each committed row precedes the
/// rows it derives, so the result is the whole relation. `point`, `from` and
/// `to` are field indices of the respective packings.
pub fn closure<K: ScalarTuple, W: Word + 'static, EK: 'static, EW: Word + 'static>(
    state: &RadixDirectoryRun<W, u64, ()>,
    relation: &RadixLayout<K, (), W, u64, ()>,
    point: usize,
    edges: &RadixLayout<EK, (), EW, u64, ()>,
    from: usize,
    to: usize,
    whole: bool,
) -> Result<Option<Buffer<W>>> {
    let started = std::time::Instant::now();
    let pool = state.pool().clone();
    let (Some(seeds), Some(graph)) = (
        (relation as &dyn Any).downcast_ref::<RadixLayout<K, (), u64, u64, ()>>(),
        (edges as &dyn Any).downcast_ref::<RadixLayout<EK, (), u64, u64, ()>>(),
    ) else {
        return decline("word width", started);
    };
    let fields: Vec<PackedField> = seeds.packing().packed_fields().collect();
    let ends: Vec<PackedField> = graph.packing().packed_fields().collect();
    let narrow = |field: &PackedField| field.signed == 0 && field.bits <= 32;
    if !Row::<K>::inverts(&fields) || ![from, to].iter().all(|&end| narrow(&ends[end])) {
        return decline("packing", started);
    }
    let (rows, arcs) = (seeds.len(), graph.len());
    if rows == 0 {
        return decline("no seeds", started);
    }
    if arcs == 0 && !whole {
        // No edge: nothing is derived.
        // SAFETY: an empty buffer has no row to initialize.
        return Ok(Some(unsafe { Buffer::<W>::uninitialized(pool, 0)? }));
    }
    let stream = pool.stream();
    let m = module(&pool)?;
    let config = |items: usize| LaunchConfig1D::new(items.div_ceil(256).clamp(1, 65535) as u32, 256, 0);
    let (seed_view, edge_view) = (seeds.view_on(&pool)?, graph.view_on(&pool)?);
    let (point, from, to) = (point as u32, from as u32, to as u32);

    // Dense: the smallest and largest code among edge ends and committed points.
    let extent = Buffer::<u32>::zeroed(pool.clone(), 2)?;
    m.pj_extent(stream, &m.prepare_pj_extent(config(arcs))?, edge_view, arcs, from, to, extent.ptr())?;
    m.pj_extent(stream, &m.prepare_pj_extent(config(rows))?, seed_view, rows, point, point, extent.ptr())?;
    let [inverted, high] = extent.to_host()?[..] else { unreachable!("two extent words") };
    let base = !inverted;
    let nodes = (high - base) as usize + 1;
    if nodes > 2 * (arcs + rows) || nodes >= 1 << 31 {
        return decline("sparse point domain", started);
    }

    // Function: link every point to its successor; a root links to itself.
    // SAFETY: `pj_identity` writes every link before a later launch reads one.
    let links = unsafe { Buffer::<u64>::uninitialized(pool.clone(), nodes)? };
    let degree = Buffer::<u32>::zeroed(pool.clone(), nodes)?;
    let failed = Buffer::<u32>::zeroed(pool.clone(), 1)?;
    m.pj_identity(stream, &m.prepare_pj_identity(config(nodes))?, links.ptr(), nodes)?;
    m.pj_link(stream, &m.prepare_pj_link(config(arcs))?, edge_view, arcs, from, to, base, links.ptr(), degree.ptr())?;
    m.pj_entered(stream, &m.prepare_pj_entered(config(arcs))?, edge_view, arcs, to, base, degree.ptr(), failed.ptr())?;
    m.pj_entered(stream, &m.prepare_pj_entered(config(rows))?, seed_view, rows, point, base, degree.ptr(), failed.ptr())?;
    if failed.to_host()?[0] != 0 {
        return decline("an entered point has two successors", started);
    }
    drop(degree);

    // Keep the links of length 1, 2, …, 32 for the writers. Longer ones only
    // establish path lengths and roots, so two buffers alternate.
    let double = m.prepare_pj_double(config(nodes))?;
    let mut jumps = vec![links];
    let mut level = 0;
    while level < 5 || (1usize << level) < nodes {
        // SAFETY: `pj_double` writes one link for every point.
        let next = unsafe { Buffer::<u64>::uninitialized(pool.clone(), nodes)? };
        m.pj_double(stream, &double, jumps.last().expect("the unit links").ptr(), next.ptr(), nodes)?;
        if level > 5 {
            jumps.pop();
        }
        jumps.push(next);
        level += 1;
    }

    // Acyclic and disjoint: each committed row's path length, start and (k̄, root).
    // SAFETY: `pj_measure` writes every length, start and word below `rows`.
    let lengths = unsafe { Buffer::<u32>::uninitialized(pool.clone(), rows)? };
    let starts = unsafe { Buffer::<u32>::uninitialized(pool.clone(), rows)? };
    let roots = unsafe { Buffer::<W>::uninitialized(pool.clone(), rows)? };
    let observed = Buffer::<u32>::zeroed(pool.clone(), 2)?;
    m.pj_measure(
        stream, &m.prepare_pj_measure(config(rows))?, seed_view, rows, point, base,
        jumps.last().expect("the longest links").ptr(), nodes, whole as u32, lengths.ptr(), starts.ptr(),
        roots.ptr().cast::<u64>(), observed.ptr(),
    )?;
    let (offsets, total) = gpu_relational_runtime::interval::exclusive_scan(&lengths)?;
    let fresh = usize::try_from(read_u64(&total)?)?;
    let [cyclic, shared] = observed.to_host()?[..] else { unreachable!("two observed words") };
    if cyclic != 0 {
        return decline("a path does not end", started);
    }
    // Rows that are not the whole relation are sorted into one run by the caller.
    if !whole && fresh > u32::MAX as usize {
        return decline("more rows than one sorted run", started);
    }
    // A key with one committed row has one path. One run lists its rows in
    // key order when the point is the least significant field, so there two
    // rows of one key are adjacent; in every other case the roots decide.
    let end = fields[point as usize];
    let keyed = seeds.run_count() == 1 && end.shift == 0 && shared == 0;
    // SAFETY: `pj_measure` wrote `rows` words of this packing's fields only.
    if !keyed && unsafe { state.sort_unique(&roots, rows)? }.len() != rows {
        return decline("two paths of one key share a root", started);
    }

    // SAFETY: each lane writes its share of its row's scanned slice, and the
    // slices partition the buffer.
    let output = unsafe { Buffer::<W>::uninitialized(pool.clone(), fresh)? };
    if fresh != 0 {
        let lanes = LaunchConfig1D::new((rows * 32).div_ceil(256).clamp(1, 65535) as u32, 256, 0);
        let keys = !((u64::MAX >> (64 - end.bits)) << end.shift);
        m.pj_expand(
            stream, &m.prepare_pj_expand(lanes)?, rows, base, whole as u32, end.shift, keys, offsets.ptr(),
            lengths.ptr(), starts.ptr(), roots.ptr().cast::<u64>(),
            jumps[0].ptr(), jumps[1].ptr(), jumps[2].ptr(), jumps[3].ptr(), jumps[4].ptr(), jumps[5].ptr(),
            output.ptr().cast::<u64>(),
        )?;
    }
    if trace() {
        stream.synchronize()?;
        eprintln!(
            "gpu_datalog_pointer_jumping\tnodes={nodes}\tedges={arcs}\tseeds={rows}\tlevels={level}\tfresh={fresh}\tms={:.3}",
            started.elapsed().as_secs_f64() * 1e3,
        );
    }
    Ok(Some(output))
}

/// The closure's rows in `state`'s canonical order, for a relation that is
/// read again and therefore publishes them as an ordinary sorted run.
pub fn sorted<W: Word>(state: &RadixDirectoryRun<W, u64, ()>, rows: &Buffer<W>) -> Result<SortedBatch<W>> {
    // SAFETY: `closure` returned pairwise distinct rows built from the
    // packing's fields alone, and nothing writes them afterwards.
    unsafe { state.sort_known_unique(rows, rows.len()) }
}

/// A single word holds at most this many columns: a column has eight bits or more.
const COLUMNS: usize = 8;

/// Each field's shift and mask in the packing of `K`'s columns
/// (DL-DevicePacking: native widths, most significant first), when that is
/// one word of unsigned fields of at most 32 bits. Any other schema has no
/// closure row, and every mask is zero.
const fn schema<K: ScalarTuple>() -> [(u32, u64); COLUMNS] {
    let columns = K::COLUMNS;
    let mut fields = [(0, 0); COLUMNS];
    let (mut bits, mut column) = (0, 0);
    while column < columns.len() {
        if columns[column].is_signed() || columns[column].bits() > 32 {
            return fields;
        }
        bits += columns[column].bits();
        column += 1;
    }
    if bits > 64 {
        return fields;
    }
    column = 0;
    while column < columns.len() {
        bits -= columns[column].bits();
        fields[column] = (bits, u64::MAX >> (64 - columns[column].bits()));
        column += 1;
    }
    fields
}

/// One of the closure's rows at the output boundary. `closure` only returns
/// rows in the packing of the relation's schema `K`, so a field's shift and
/// mask are constants of the program: the inversion costs what it costs in
/// a loop written for that one schema.
pub struct Row<K> {
    word: u64,
    schema: PhantomData<fn() -> K>,
}

impl<K: ScalarTuple> Row<K> {
    const FIELDS: [(u32, u64); COLUMNS] = schema::<K>();

    /// Whether `fields` are this schema's, so that `field` inverts them.
    fn inverts(fields: &[PackedField]) -> bool {
        fields.len() == K::COLUMNS.len() && fields.len() <= COLUMNS && fields.iter().zip(Self::FIELDS).all(|(field, (shift, mask))| {
            field.signed == 0 && field.bits <= 32 && field.shift == shift && u64::MAX >> (64 - field.bits) == mask
        })
    }

    // DECODE P: inverts one field of a downloaded closure row for final host answer rows.
    #[inline(always)]
    pub fn field(&self, index: usize) -> u64 {
        let (shift, mask) = Self::FIELDS[index];
        (self.word >> shift) & mask
    }
}

/// The closure's rows as host answers, in device order: for a relation that
/// is only returned, so that no reader needs them in a sorted run.
pub fn download<K: ScalarTuple, W: Word, T: Copy + Send>(
    staging: &mut OutputStaging,
    relation: &RadixLayout<K, (), W, u64, ()>,
    rows: &Buffer<W>,
    row: impl Fn(Row<K>) -> T + Sync,
) -> Result<Vec<T>> {
    if W::BITS != 64 || !Row::<K>::inverts(&relation.packing().packed_fields().collect::<Vec<_>>()) {
        return Err("closure rows are single words in their schema's packing".into());
    }
    staging.download_mapped(rows, |word| row(Row { word: word.lane(0), schema: PhantomData }))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The constant fields are the ones `derive_packing` gives the layout,
    /// and they invert `pack_row`; a schema `closure` cannot write has none.
    #[test]
    fn schema_fields_are_the_derived_packing() -> Result<()> {
        fn fields<K: ScalarTuple>() -> Result<Vec<PackedField>> {
            Ok(RadixLayout::<K, (), u64, u64, ()>::derive_packing()?.packed_fields().collect())
        }
        assert!(Row::<(u32, u32)>::inverts(&fields::<(u32, u32)>()?));
        assert!(Row::<(u32,)>::inverts(&fields::<(u32,)>()?));
        assert!(Row::<(u8, u16, u32)>::inverts(&fields::<(u8, u16, u32)>()?));
        assert!(Row::<(u16, u16, u16, u16)>::inverts(&fields::<(u16, u16, u16, u16)>()?));
        assert!(!Row::<(i32, u32)>::inverts(&fields::<(i32, u32)>()?));
        assert!(!Row::<(u64,)>::inverts(&fields::<(u64,)>()?));
        // Another schema's fields are not this one's.
        assert!(!Row::<(u32, u32)>::inverts(&fields::<(u16, u32)>()?));
        assert!(!Row::<(u16, u32)>::inverts(&fields::<(u32, u32)>()?));

        let row = |word| Row::<(u8, u16, u32)> { word, schema: PhantomData };
        let word = <(u8, u16, u32)>::pack_row::<u64>((&0xa5, &0xbeef, &0xdead_c0de));
        assert_eq!([row(word).field(0), row(word).field(1), row(word).field(2)], [0xa5, 0xbeef, 0xdead_c0de]);
        let word = <(u32, u32)>::pack_row::<u64>((&u32::MAX, &7));
        let row = Row::<(u32, u32)> { word, schema: PhantomData };
        assert_eq!([row.field(0), row.field(1)], [u32::MAX as u64, 7]);
        Ok(())
    }
}

#[cuda_host::cuda_module]
mod kernels {
    use cuda_device::{
        atomic::{AtomicOrdering::Relaxed, DeviceAtomicU32},
        device, kernel, launch_bounds, launch_contract, thread,
    };
    use gpu_relational_runtime::{radix_directory_run::device::{decode_key, locate_key}, RadixLayoutView};

    #[device]
    fn pj_workers() -> (usize, usize) {
        (thread::index_1d().get() as usize, thread::gridDim_x() as usize * 256)
    }

    /// Field `field` of row `i`, and the row with that field cleared.
    #[device]
    unsafe fn pj_row(view: RadixLayoutView<u64, u64>, i: usize, field: u32) -> (u64, u32) {
        unsafe {
            let (run, at) = locate_key(view.keys, i as u64);
            let mut rest = 0u64;
            let mut column = 0;
            while column < view.field_count {
                if column != field {
                    rest |= (decode_key(view, run, at, column) as u64) << (*view.fields.add(column as usize)).shift;
                }
                column += 1;
            }
            (rest, decode_key(view, run, at, field) as u32)
        }
    }

    /// `extent[0]` holds the complement of the least code, `extent[1]` the greatest.
    #[kernel]
    #[launch_bounds(256)]
    #[launch_contract(domain = 1, block = (256, 1, 1))]
    pub fn pj_extent(view: RadixLayoutView<u64, u64>, n: usize, first: u32, second: u32, extent: *mut u32) {
        let (mut i, stride) = pj_workers();
        let (mut low, mut high) = (u32::MAX, 0u32);
        let mut any = false;
        while i < n {
            unsafe {
                let (run, at) = locate_key(view.keys, i as u64);
                let a = decode_key(view, run, at, first) as u32;
                let b = decode_key(view, run, at, second) as u32;
                low = low.min(a).min(b);
                high = high.max(a).max(b);
            }
            any = true;
            i += stride;
        }
        if any {
            unsafe {
                DeviceAtomicU32::from_ptr(extent).fetch_max(!low, Relaxed);
                DeviceAtomicU32::from_ptr(extent.add(1)).fetch_max(high, Relaxed);
            }
        }
    }

    /// A link packs (length, target). The identity is a root's link of length zero.
    #[kernel]
    #[launch_bounds(256)]
    #[launch_contract(domain = 1, block = (256, 1, 1))]
    pub fn pj_identity(links: *mut u64, nodes: usize) {
        let (mut i, stride) = pj_workers();
        while i < nodes {
            unsafe { *links.add(i) = i as u64; }
            i += stride;
        }
    }

    /// Writers of one point race only when its degree exceeds one, and such
    /// a point's link is never followed.
    #[kernel]
    #[launch_bounds(256)]
    #[launch_contract(domain = 1, block = (256, 1, 1))]
    pub fn pj_link(
        view: RadixLayoutView<u64, u64>, n: usize, from: u32, to: u32, base: u32, links: *mut u64, degree: *mut u32,
    ) {
        let (mut i, stride) = pj_workers();
        while i < n {
            unsafe {
                let (run, at) = locate_key(view.keys, i as u64);
                let source = (decode_key(view, run, at, from) as u32 - base) as usize;
                let target = decode_key(view, run, at, to) as u32 - base;
                *links.add(source) = (1u64 << 32) | target as u64;
                DeviceAtomicU32::from_ptr(degree.add(source)).fetch_add(1, Relaxed);
            }
            i += stride;
        }
    }

    #[kernel]
    #[launch_bounds(256)]
    #[launch_contract(domain = 1, block = (256, 1, 1))]
    pub fn pj_entered(
        view: RadixLayoutView<u64, u64>, n: usize, field: u32, base: u32, degree: *const u32, failed: *mut u32,
    ) {
        let (mut i, stride) = pj_workers();
        let mut branching = false;
        while i < n {
            unsafe {
                let (run, at) = locate_key(view.keys, i as u64);
                branching |= *degree.add((decode_key(view, run, at, field) as u32 - base) as usize) > 1;
            }
            i += stride;
        }
        if branching {
            unsafe { DeviceAtomicU32::from_ptr(failed).store(1, Relaxed); }
        }
    }

    #[kernel]
    #[launch_bounds(256)]
    #[launch_contract(domain = 1, block = (256, 1, 1))]
    pub fn pj_double(src: *const u64, dst: *mut u64, nodes: usize) {
        let (mut i, stride) = pj_workers();
        while i < nodes {
            unsafe {
                let link = *src.add(i);
                *dst.add(i) = (link & 0xffff_ffff_0000_0000) + *src.add(link as u32 as usize);
            }
            i += stride;
        }
    }

    /// A path of at least `nodes` edges repeats a point (`observed[0]`).
    /// `observed[1]` records a row whose predecessor has the same key.
    #[kernel]
    #[launch_bounds(256)]
    #[launch_contract(domain = 1, block = (256, 1, 1))]
    pub fn pj_measure(
        view: RadixLayoutView<u64, u64>, n: usize, point: u32, base: u32, last: *const u64, nodes: usize,
        own: u32, lengths: *mut u32, starts: *mut u32, roots: *mut u64, observed: *mut u32,
    ) {
        let (mut i, stride) = pj_workers();
        let (mut cyclic, mut shared) = (false, false);
        while i < n {
            unsafe {
                let (rest, start) = pj_row(view, i, point);
                if i != 0 {
                    shared |= pj_row(view, i - 1, point).0 == rest;
                }
                let link = *last.add((start - base) as usize);
                let length = (link >> 32) as usize;
                cyclic |= length >= nodes;
                *lengths.add(i) = if length < nodes { length as u32 + own } else { 0 };
                *starts.add(i) = start - base;
                *roots.add(i) = rest | ((link as u32 + base) as u64) << (*view.fields.add(point as usize)).shift;
            }
            i += stride;
        }
        unsafe {
            if cyclic { DeviceAtomicU32::from_ptr(observed).store(1, Relaxed); }
            if shared { DeviceAtomicU32::from_ptr(observed.add(1)).store(1, Relaxed); }
        }
    }

    /// Lane `l` of row `i` writes the points at distances `l + 1 + 32 j`,
    /// after the row itself when it owns a slot (`own`). `keys` masks the
    /// key fields of the measured `(k̄, root)` word.
    #[kernel]
    #[launch_bounds(256)]
    #[launch_contract(domain = 1, block = (256, 1, 1))]
    pub fn pj_expand(
        n: usize, base: u32, own: u32, shift: u32, keys: u64, offsets: *const u64, lengths: *const u32,
        starts: *const u32, roots: *const u64,
        one: *const u64, two: *const u64, four: *const u64, eight: *const u64, sixteen: *const u64,
        stride: *const u64, out: *mut u64,
    ) {
        let tid = thread::index_1d().get() as usize;
        let lane = tid % 32;
        let mut i = tid / 32;
        while i < n {
            unsafe {
                let first = *offsets.add(i) as usize;
                let mut at = first + own as usize + lane;
                let end = first + *lengths.add(i) as usize;
                if at < end || (lane == 0 && first < end) {
                    let rest = *roots.add(i) & keys;
                    let start = *starts.add(i);
                    if own != 0 && lane == 0 {
                        *out.add(first) = rest | ((start + base) as u64) << shift;
                    }
                    let mut d = *one.add(start as usize) as u32;
                    if lane & 1 != 0 { d = *one.add(d as usize) as u32; }
                    if lane & 2 != 0 { d = *two.add(d as usize) as u32; }
                    if lane & 4 != 0 { d = *four.add(d as usize) as u32; }
                    if lane & 8 != 0 { d = *eight.add(d as usize) as u32; }
                    if lane & 16 != 0 { d = *sixteen.add(d as usize) as u32; }
                    while at < end {
                        *out.add(at) = rest | ((d + base) as u64) << shift;
                        d = *stride.add(d as usize) as u32;
                        at += 32;
                    }
                }
            }
            i += thread::gridDim_x() as usize * 8;
        }
    }
}
