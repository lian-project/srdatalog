//! Positive-length diagonal of a private binary closure. The graph, colors
//! and answer stay on the device. Only convergence and counts return to the host.
//!
//! Give each vertex a distinct priority. Propagate maxima along edges in both
//! directions: F(x) is the greatest priority reaching x, B(x) the greatest
//! reachable from x (both include x). For an edge x -> y, F(x) = B(y) = p
//! witnesses a nonempty cycle p ->* x -> y ->* p. Conversely F and B are
//! constant on each SCC. Thus every cyclic SCC with F = B is fully emitted,
//! and every other cycle survives intact when we discard edges crossing
//! (F,B) classes. In particular a singleton needs a real self-edge. The
//! greatest remaining vertex loses all its incident edges in every peel.
use gpu_relational_runtime::{interval::read_u64, Buffer, Column, RadixDirectoryRun, RadixLayout, Result, SortedBatch};
use cuda_core::LaunchConfig1D;
use std::sync::Arc;

thread_local! {
    static MODULE: std::cell::RefCell<Option<(Arc<cuda_core::CudaContext>, cycle_kernels::LoadedModule)>> =
        const { std::cell::RefCell::new(None) };
}

/// Return sorted, distinct (v,v) words for the initial publication. Both
/// canonical columns are unsigned 32-bit keys, most significant first.
pub fn diagonal(
    state: &RadixDirectoryRun<u64, u64, ()>,
    edges: &RadixLayout<(u32, u32), (), u64, u64, ()>,
) -> Result<SortedBatch<u64>> {
    edges.validate(&[Column::U32, Column::U32])?;
    if state.active_bits() != 64 {
        return Err("cycle output needs two complete u32 fields".into());
    }
    let pool = state.pool();
    let stream = pool.stream();
    let n = edges.len();
    if n == 0 {
        // SAFETY: the empty prefix reads no words.
        return unsafe { SortedBatch::from_sorted(Buffer::uninitialized(pool.clone(), 0)?, 0) };
    }
    let trace = gpu_relational_runtime::trace_kernels() || std::env::var_os("GPU_DATALOG_TRACE_ROUNDS").is_some();
    let started = trace.then(std::time::Instant::now);
    MODULE.with(|slot| {
        let mut slot = slot.borrow_mut();
        if slot.as_ref().is_none_or(|(ctx, _)| !Arc::ptr_eq(ctx, pool.context())) {
            *slot = Some((pool.context().clone(), unsafe { cycle_kernels::load(pool.context())? }));
        }
        let m = &slot.as_ref().expect("module loaded above").1;
        let cfg = |items: usize| LaunchConfig1D::new(items.div_ceil(256).clamp(1, 142 * 32) as u32, 256, 0);
        // Initially two columns of diagonal words. After indexing, reuse them
        // as disjoint current and next edge lists, one packed rank pair each.
        let slots = n.checked_mul(2).ok_or("cycle edge buffer overflow")?;
        // SAFETY: endpoints writes both columns in full before the sort.
        let work = unsafe { Buffer::<u64>::uninitialized(pool.clone(), slots)? };
        let mut current = work.ptr();
        let mut next = unsafe { current.add(n) };
        m.endpoints(stream, &m.prepare_endpoints(cfg(n))?, edges.view_on(pool)?, n, current, next)?;
        // SAFETY: both initialized columns contain full 64-bit words. The
        // sort copies its input before this stream reuses the edge storage.
        let vertices = unsafe { state.sort_unique(&work, slots)? };
        let keys = vertices.buffer().ptr();
        let nodes = vertices.len();
        m.index_edges(stream, &m.prepare_index_edges(cfg(n))?, current, next, n, keys, nodes)?;

        // SAFETY: initialize writes every color before the first propagation.
        let f = unsafe { Buffer::<u32>::uninitialized(pool.clone(), nodes)? };
        let b = unsafe { Buffer::<u32>::uninitialized(pool.clone(), nodes)? };
        let member = Buffer::<u32>::zeroed(pool.clone(), nodes)?;
        let control = Buffer::<u64>::zeroed(pool.clone(), 1)?;
        let init = m.prepare_initialize(cfg(nodes))?;
        let (mut peels, mut passes, mut probes) = (0usize, 0usize, 0usize);
        let mut active = n;
        while active != 0 {
            peels += 1;
            if nodes <= 2048 && active <= 1024 {
                // At most four arcs per thread and 16 KiB of labels. One CTA
                // can test quiescence locally, without a host fence per hop.
                let bytes = (2 * nodes + 1) as u32 * 4;
                let local = m.prepare_close_tile(LaunchConfig1D::new(1, 256, bytes))?;
                m.close_tile(stream, &local, current, active, nodes, f.ptr(), b.ptr(), control.ptr())?;
                if trace { passes += read_u64(&control)? as usize; }
            } else {
                m.initialize(stream, &init, nodes, f.ptr(), b.ptr())?;
                let propagate = m.prepare_propagate(cfg(active))?;
                // A quiet pass is absorbing: all later identical launches
                // must also be quiet. Only the final stamp in a batch matters.
                // Start short for shallow graphs; amortize readback on deep ones.
                let mut batch = 2;
                loop {
                    for _ in 0..batch {
                        passes += 1;
                        let stamp = n as u64 + passes as u64;
                        m.propagate(stream, &propagate, current, active, f.ptr(), b.ptr(), control.ptr(), stamp)?;
                    }
                    probes += 1;
                    if read_u64(&control)? != n as u64 + passes as u64 { break; }
                    batch = (batch * 2).min(8);
                }
            }
            unsafe {
                cuda_core::simt::memory::memset_d8_async(control.cu_deviceptr(), 0, 8, stream.cu_stream())?;
            }
            m.peel(stream, &m.prepare_peel(cfg(active))?, current, active, f.ptr(), b.ptr(),
                member.ptr(), next, control.ptr())?;
            active = read_u64(&control)? as usize;
            std::mem::swap(&mut current, &mut next);
        }
        drop((work, f, b));
        let (offsets, total) = gpu_relational_runtime::interval::exclusive_scan(&member)?;
        let count = read_u64(&total)? as usize;
        // SAFETY: emit initializes the entire compacted prefix, preserving
        // the strict order of the unique vertex dictionary.
        let output = unsafe { Buffer::<u64>::uninitialized(pool.clone(), count)? };
        if count != 0 {
            m.emit(stream, &m.prepare_emit(cfg(nodes))?, nodes, keys, member.ptr(), offsets.ptr(), output.ptr())?;
        }
        if let Some(started) = started {
            stream.synchronize()?;
            eprintln!("gpu_datalog_cycle\tnodes={nodes}\tedges={n}\tpeels={peels}\tpasses={passes}\tprobes={probes}\tmembers={count}\tms={:.3}",
                started.elapsed().as_secs_f64() * 1e3);
        }
        unsafe { SortedBatch::from_sorted(output, count) }
    })
}

#[cuda_host::cuda_module]
mod cycle_kernels {
    use gpu_relational_runtime::{radix_directory_run::device::{decode_key, locate_key}, RadixLayoutView};
    use cuda_device::{
        atomic::{AtomicOrdering::Relaxed, DeviceAtomicU32, DeviceAtomicU64},
        device, kernel, launch_bounds, launch_contract, thread, warp, DynamicSharedArray,
    };

    #[device]
    fn workers() -> (usize, usize) {
        (thread::index_1d().get() as usize, thread::gridDim_x() as usize * 256)
    }

    #[kernel]
    #[launch_bounds(256)]
    #[launch_contract(domain = 1, block = (256, 1, 1))]
    pub fn endpoints(view: RadixLayoutView<u64, u64>, n: usize, x: *mut u64, y: *mut u64) {
        let (mut i, stride) = workers();
        while i < n {
            unsafe {
                let (run, pos) = locate_key(view.keys, i as u64);
                let a = decode_key(view, run, pos, 0) as u64;
                let b = decode_key(view, run, pos, 1) as u64;
                *x.add(i) = (a << 32) | a;
                *y.add(i) = (b << 32) | b;
            }
            i += stride;
        }
    }

    // Every key occurs in the dictionary. Its zero-based rank fits in 32
    // bits even for the complete u32 domain; no value is a sentinel.
    #[device]
    unsafe fn rank(keys: *const u64, mut end: usize, key: u64) -> u32 {
        let mut start = 0;
        while start < end {
            let mid = start + (end - start) / 2;
            if unsafe { *keys.add(mid) } < key { start = mid + 1; } else { end = mid; }
        }
        start as u32
    }

    #[kernel]
    #[launch_bounds(256)]
    #[launch_contract(domain = 1, block = (256, 1, 1))]
    pub fn index_edges(x: *mut u64, y: *const u64, n: usize, keys: *const u64, nodes: usize) {
        let (mut i, stride) = workers();
        while i < n {
            unsafe {
                let a = rank(keys, nodes, *x.add(i));
                let b = rank(keys, nodes, *y.add(i));
                *x.add(i) = ((a as u64) << 32) | b as u64;
            }
            i += stride;
        }
    }

    // An odd multiplier permutes ranks modulo 2^32. Contiguous chains do
    // not systematically peel one endpoint at a time in identifier order.
    #[kernel]
    #[launch_bounds(256)]
    #[launch_contract(domain = 1, block = (256, 1, 1))]
    pub fn initialize(nodes: usize, f: *mut u32, b: *mut u32) {
        let (mut i, stride) = workers();
        while i < nodes {
            let color = (i as u32).wrapping_mul(0x9e3779b9);
            unsafe { *f.add(i) = color; *b.add(i) = color; }
            i += stride;
        }
    }

    #[device]
    unsafe fn relax(labels: *mut u32, x: usize, y: usize) -> bool {
        unsafe {
            let from = DeviceAtomicU32::from_ptr(labels.add(x)).load(Relaxed);
            let target = DeviceAtomicU32::from_ptr(labels.add(y));
            if target.load(Relaxed) >= from { return false; }
            // Inverse multiplier: a label identifies its witness. The
            // witness's own label can jump a chain of already proved paths.
            let witness = from.wrapping_mul(0x144cbc89) as usize;
            let value = DeviceAtomicU32::from_ptr(labels.add(witness)).load(Relaxed);
            target.fetch_max(value, Relaxed) < value
        }
    }

    // Same monotone update as propagate. The vote and both label arrays
    // belong to a single block. The second barrier prevents fast warps from
    // overwriting this pass's vote before every lane has observed it.
    #[kernel]
    #[launch_bounds(256)]
    #[launch_contract(domain = 1, block = (256, 1, 1), dynamic_shared_range = (12, 16388))]
    pub fn close_tile(edges: *const u64, n: usize, nodes: usize, out_f: *mut u32, out_b: *mut u32, passes: *mut u64) {
        let tid = thread::threadIdx_x() as usize;
        let f = DynamicSharedArray::<u32>::get();
        unsafe {
            let b = f.add(nodes);
            let vote = DeviceAtomicU32::from_ptr(b.add(nodes));
            if tid == 0 { vote.store(0, Relaxed); }
            let mut v = tid;
            while v < nodes {
                let color = (v as u32).wrapping_mul(0x9e3779b9);
                *f.add(v) = color;
                *b.add(v) = color;
                v += 256;
            }
            thread::sync_threads();
            let mut pass = 0u32;
            loop {
                pass += 1;
                let mut dirty = false;
                let mut i = tid;
                while i < n {
                    let e = *edges.add(i);
                    let (x, y) = ((e >> 32) as usize, e as u32 as usize);
                    dirty |= relax(f, x, y);
                    dirty |= relax(b, y, x);
                    i += 256;
                }
                if warp::ballot_sync(u32::MAX, dirty) != 0 && warp::lane_id() == 0 {
                    vote.store(pass, Relaxed);
                }
                thread::sync_threads();
                let stable = vote.load(Relaxed) != pass;
                thread::sync_threads();
                if stable { break; }
            }
            if tid == 0 { *passes = pass as u64; }
            let mut v = tid;
            while v < nodes {
                *out_f.add(v) = *f.add(v);
                *out_b.add(v) = *b.add(v);
                v += 256;
            }
        }
    }

    #[kernel]
    #[launch_bounds(256)]
    #[launch_contract(domain = 1, block = (256, 1, 1))]
    pub fn propagate(edges: *const u64, n: usize, f: *mut u32, b: *mut u32, changed: *mut u64, stamp: u64) {
        let (mut i, stride) = workers();
        let mut dirty = false;
        while i < n {
            unsafe {
                let e = *edges.add(i);
                let (x, y) = ((e >> 32) as usize, e as u32 as usize);
                dirty |= relax(f, x, y);
                dirty |= relax(b, y, x);
            }
            i += stride;
        }
        if warp::ballot_sync(u32::MAX, dirty) != 0 && warp::lane_id() == 0 {
            unsafe { DeviceAtomicU64::from_ptr(changed).store(stamp, Relaxed); }
        }
    }

    #[kernel]
    #[launch_bounds(256)]
    #[launch_contract(domain = 1, block = (256, 1, 1))]
    pub fn peel(edges: *const u64, n: usize, f: *const u32, b: *const u32,
        member: *mut u32, next: *mut u64, count: *mut u64) {
        let (mut i, stride) = workers();
        while i < n {
            unsafe {
                let e = *edges.add(i);
                let (x, y) = ((e >> 32) as usize, e as u32 as usize);
                let (fx, by) = (*f.add(x), *b.add(y));
                if fx == by {
                    DeviceAtomicU32::from_ptr(member.add(x)).store(1, Relaxed);
                    DeviceAtomicU32::from_ptr(member.add(y)).store(1, Relaxed);
                } else if fx == *f.add(y) && by == *b.add(x) {
                    let slot = DeviceAtomicU64::from_ptr(count).fetch_add(1, Relaxed);
                    *next.add(slot as usize) = e;
                }
            }
            i += stride;
        }
    }

    #[kernel]
    #[launch_bounds(256)]
    #[launch_contract(domain = 1, block = (256, 1, 1))]
    pub fn emit(nodes: usize, keys: *const u64, member: *const u32, offsets: *const u64, output: *mut u64) {
        let (mut i, stride) = workers();
        while i < nodes {
            unsafe {
                if *member.add(i) != 0 { *output.add(*offsets.add(i) as usize) = *keys.add(i); }
            }
            i += stride;
        }
    }
}
