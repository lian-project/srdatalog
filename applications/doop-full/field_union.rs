// Set composition (destination, field, base) x (field, base, value).
// The translator proves the unsigned column widths and both physical orders.
// A driver key ends in the 64-bit witness; a lookup key starts with it.
use cuda_device::{
    atomic::{AtomicOrdering::Relaxed, DeviceAtomicU64},
    device, thread, warp,
};
use gpu_relational_runtime::radix_directory_run::device::{interval, run};
use gpu_relational_runtime::{
    Buffer, CandidateArena, CandidateBatch, Packing, RadixLayout, RadixLayoutView, Word,
};

const ALL: u32 = u32::MAX;

// Convert (cx, cy, var) or (heap, object) to the reversed VPT column order.
#[device]
fn reverse(key: u64, dest: bool) -> u64 {
    if dest {
        (key << 32) | ((key >> 16) & 0xffff0000) | (key >> 48)
    } else {
        (key as u32).rotate_left(16) as u64
    }
}

#[device]
unsafe fn emit(out: *mut u64, pos: u64, g: u64, member: u64, dest: bool) {
    let m = reverse(member, !dest);
    let (d, v) = if dest { (g, m) } else { (m, g) };
    unsafe {
        let p = out.add(2 * pos as usize);
        *p = (d << 32) | v;
        *p.add(1) = d >> 32;
    }
}

#[cuda_device::cuda_module]
mod kernels {
    use super::*;
    use cuda_device::{kernel, launch_bounds, launch_contract};

    // One lane per probe. Compact nonempty ranges, not their Cartesian output.
    // The first claimant of a cache slot is immutable until the attempt ends.
    #[kernel]
    #[launch_bounds(128)]
    #[launch_contract(domain=1,block=(128,1,1))]
    pub fn probe<D: Copy + Word, R: Copy + Word>(
        delta: RadixLayoutView<D, u64>,
        rhs: RadixLayoutView<R, u64>,
        dest: bool,
        slots: *mut u64,
        width: usize,
        count: *mut u64,
        spans: *mut u64,
    ) {
        unsafe {
            // A block probes one run. Lanes read consecutive driver keys and
            // traverse the same radix directory instead of alternating runs.
            let r = thread::blockIdx_x() % rhs.keys.run_count;
            let tid = (thread::blockIdx_x() / rhs.keys.run_count) * 128 + thread::threadIdx_x();
            let stride = (thread::gridDim_x() / rhs.keys.run_count) * 128;
            let desc = run(rhs.keys, r);
            let mut dr = 0;
            while dr < delta.keys.run_count {
                let drivers = run(delta.keys, dr);
                let mut i = tid as u64;
                while i < drivers.keys_len {
                    let driver = *drivers.keys.add(i as usize);
                    let g = reverse(driver.lane(1), dest);
                    let witness = driver.lane(0);
                    let mut lo = R::zero();
                    lo.set_lane(0, if dest { witness << 32 } else { 0 });
                    lo.set_lane(1, if dest { witness >> 32 } else { witness });
                    let mut hi = lo;
                    hi.set_lane(
                        0,
                        lo.lane(0) | if dest { u32::MAX as u64 } else { u64::MAX },
                    );
                    let (a, b) = interval(desc, lo, hi);
                    let n = b - a;
                    if n != 0 {
                        let mut first = 0;
                        if width != 0 && n >= 4 {
                            let hash = (g ^ (g >> 32) ^ n.rotate_left(17))
                                .wrapping_mul(0x9e3779b97f4a7c15);
                            let slot = slots
                                .add(r as usize * width + ((hash >> 32) as usize & (width - 1)));
                            if let Err(old) = DeviceAtomicU64::from_ptr(slot).compare_exchange(
                                0,
                                (i << 32) | (a + 1),
                                Relaxed,
                                Relaxed,
                            ) {
                                let owner = *drivers.keys.add((old >> 32) as usize);
                                let start = (old as u32 - 1) as u64;
                                // Hashes are hints. The winner must emit this endpoint and
                                // cover n positions, even if a shorter span won a collision.
                                if owner.lane(1) == driver.lane(1) && start + n <= desc.keys_len {
                                    let last = *desc.keys.add((start + n - 1) as usize);
                                    let key = if dest {
                                        (last.lane(1) << 32) | (last.lane(0) >> 32)
                                    } else {
                                        last.lane(1)
                                    };
                                    if key == owner.lane(0) {
                                        first = start + 1;
                                    }
                                }
                            }
                        }
                        let idx = DeviceAtomicU64::from_ptr(count).fetch_add(1, Relaxed);
                        let p = spans.add(4 * idx as usize);
                        *p = g;
                        *p.add(1) = (r as u64) << 32 | a;
                        *p.add(2) = n;
                        *p.add(3) = first;
                    }
                    i += stride as u64;
                }
                dr += 1;
            }
        }
    }

    // Stripe each range across independent warps in different blocks. At low
    // fanout the same grid handles many spans per warp. Each tile compares
    // and packs in one pass: a late mismatch never forces a second traversal.
    #[kernel]
    #[launch_bounds(128)]
    #[launch_contract(domain=1,block=(128,1,1))]
    pub fn expand<R: Copy + Word>(
        rhs: RadixLayoutView<R, u64>,
        dest: bool,
        count: *const u64,
        spans: *const u64,
        total: *mut u64,
        out: *mut u64,
        capacity: u64,
    ) {
        unsafe {
            let size = *count;
            if size == 0 {
                return;
            }
            let id = (thread::blockIdx_x() * 4 + thread::threadIdx_x() / 32) as u64;
            let warps = thread::gridDim_x() as u64 * 4;
            let stripes = (warps / size).max(1);
            if id >= stripes * size {
                return;
            }
            let lane = warp::lane_id();
            let mut s = id % size;
            while s < size {
                let p = spans.add(4 * s as usize);
                let g = *p;
                let range = *p.add(1);
                let n = *p.add(2);
                let first = *p.add(3);
                let keys = run(rhs.keys, (range >> 32) as u32).keys;
                let mut tile = (id / size) * 32;
                while tile < n {
                    let j = tile + lane as u64;
                    let mut m = 0;
                    let mut keep = j < n;
                    if keep {
                        m = (*keys.add((range as u32 as u64 + j) as usize)).lane(0);
                        if first != 0 {
                            let other = (*keys.add((first - 1 + j) as usize)).lane(0);
                            keep = if dest {
                                m as u32 != other as u32
                            } else {
                                m != other
                            };
                        }
                    }
                    let mask = warp::ballot_sync(ALL, keep);
                    if mask != 0 {
                        let mut offset = 0;
                        if lane == 0 {
                            offset = DeviceAtomicU64::from_ptr(total)
                                .fetch_add(mask.count_ones() as u64, Relaxed);
                        }
                        let pos = warp::shuffle_u64_sync(ALL, offset, 0)
                            + (mask & warp::lanemask_lt()).count_ones() as u64;
                        if keep && pos < capacity {
                            emit(out, pos, g, m, dest);
                        }
                    }
                    tile += stripes * 32;
                }
                s += warps;
            }
        }
    }
}

thread_local! {
    static MODULE: std::cell::RefCell<Option<(std::sync::Arc<cuda_core::CudaContext>, kernels::LoadedModule)>> =
        const { std::cell::RefCell::new(None) };
}

pub fn compose<KD, D: Word + 'static, KR, R: Word + 'static>(
    arena: &mut CandidateArena,
    reads: &[&str],
    delta: &RadixLayout<KD, (), D, u64, ()>,
    rhs: &RadixLayout<KR, (), R, u64, ()>,
) -> CandidateBatch {
    use cuda_core::LaunchConfig1D;
    let dest = match reads {
        [
            "delta r_mainAnalysis__LoadHeapInstanceField",
            "r_mainAnalysis__InstanceFieldPointsTo[2, 3, 4, 0, 1]",
        ] => true,
        [
            "delta r_mainAnalysis__InstanceFieldPointsTo",
            "r_mainAnalysis__LoadHeapInstanceField[3, 4, 5, 0, 1, 2]",
        ] => false,
        _ => panic!("unrecognized field lookup order: {reads:?}"),
    };
    MODULE
        .with(|cache| -> gpu_relational_runtime::Result<CandidateBatch> {
            let pool = arena.pool().clone();
            let mut cache = cache.borrow_mut();
            if cache
                .as_ref()
                .is_none_or(|(ctx, _)| !std::sync::Arc::ptr_eq(ctx, pool.context()))
            {
                *cache = Some((pool.context().clone(), unsafe {
                    kernels::load(pool.context())?
                }));
            }
            let module = &cache.as_ref().unwrap().1;
            let packing = Packing::new(&[32, 16, 16, 16, 16])?;
            let n = delta.len();
            let runs = rhs.run_count();
            if n == 0 || runs == 0 {
                arena.record_count(0);
                return unsafe { arena.reserve(packing, 0)?.finish(0, vec![]) };
            }
            let probes = n.checked_mul(runs).ok_or("field probe count overflow")?;
            if n > u32::MAX as usize || rhs.len() > u32::MAX as usize {
                return Err("field index exceeds 32-bit span offsets".into());
            }
            let width = if delta.run_count() == 1 && n >= 32 {
                n.min(65536).next_power_of_two() * 2
            } else {
                0
            };
            // Multiple of runs: every thread advances by a whole number of drivers.
            let blocks = n.div_ceil(128).clamp(1, 1024) * runs;
            let probe = module.prepare_probe::<D, R>(LaunchConfig1D::new(blocks as u32, 128, 0))?;
            // One warp per span, or per 32 emitted rows when expansion
            // dominates. The hint sizes the grid only, never the result.
            let tiles = probes.max(arena.previous_count().div_ceil(32));
            let shape = module.prepare_expand::<R>(LaunchConfig1D::new(1, 128, 0))?;
            let blocks = cq_gpu_runtime::launch_grid_for_kernel(
                shape.function(),
                tiles.div_ceil(4),
                128,
                0,
            )?;
            let expand = module.prepare_expand::<R>(LaunchConfig1D::new(blocks, 128, 0))?;
            let (dv, rv) = (delta.view_on(&pool)?, rhs.view_on(&pool)?);
            let scratch = Buffer::<u64>::zeroed(pool.clone(), 2 + width * runs)?;
            let count = scratch.ptr().wrapping_add(1);
            let spans = unsafe { Buffer::<u64>::uninitialized(pool.clone(), 4 * probes)? };
            module.probe(
                pool.stream(),
                &probe,
                dv,
                rv,
                dest,
                scratch.ptr().wrapping_add(2),
                width,
                count,
                spans.ptr(),
            )?;
            let total = scratch.ptr();
            let mut capacity = arena.capacity_hint(&packing).max(n.min(65536));
            loop {
                let lease = arena.reserve(packing.clone(), capacity)?;
                module.expand(
                    pool.stream(),
                    &expand,
                    rv,
                    dest,
                    count,
                    spans.ptr(),
                    total,
                    lease.buffer().ptr(),
                    lease.capacity() as u64,
                )?;
                let rows = usize::try_from(scratch.to_host_prefix(1)?[0])?;
                gpu_relational_runtime::record_readback();
                if rows > u32::MAX as usize {
                    return Err("field union exceeds candidate capacity".into());
                }
                if rows <= lease.capacity() {
                    arena.record_count(rows);
                    return unsafe { lease.finish(rows, vec![delta.owner(), rhs.owner()]) };
                }
                // The descriptors are immutable across immediate retries.
                capacity = rows;
                unsafe {
                    cuda_core::simt::memory::memset_d8_async(
                        total as u64,
                        0,
                        8,
                        pool.stream().cu_stream(),
                    )?;
                }
            }
        })
        .expect("field union failed")
}
