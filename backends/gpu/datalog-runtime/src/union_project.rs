//! Support-preserving binary composition for a checked set terminal. A raw
//! expansion and a grouped union read the same two immutable snapshots.
//! Each grouped witness is looked up in every run; compact word fragments
//! are shared by its driver edges. Output groups can intern identical source
//! sets by comparing all membership words, or OR fragments in bounded stripes.
use cuda_device::{
    atomic::{AtomicOrdering::Relaxed, DeviceAtomicU32, DeviceAtomicU64},
    device, thread, warp,
};
use gpu_relational_runtime::radix_directory_run::device::{decode_key, encode_prefix, interval, run};
use gpu_relational_runtime::{
    Buffer, CandidateArena, CandidateBatch, Packing, RadixLayout, RadixLayoutView, ScalarTuple, Word,
};

/// The two orientations are independent: physical driver column of the
/// witness, and canonical head column of the driver endpoint.
#[derive(Clone, Copy)]
#[repr(C)]
struct Projection {
    witness: u32,
    group_first: bool,
    group_signed: bool,
    member_signed: bool,
    low_width: u32,
    output_mask: u64,
    sign_bias: u64,
}
// SAFETY: plain fixed-width scalars, no references or ownership.
unsafe impl cuda_core::DeviceCopy for Projection {}

#[device]
fn up_pack(p: Projection, group: u32, member: u32) -> u64 {
    let (hi, lo) = if p.group_first { (group, member) } else { (member, group) };
    (((u64::from(hi) << p.low_width) | (u64::from(lo) & ((1u64 << p.low_width) - 1))) & p.output_mask) ^ p.sign_bias
}

// Zigzag is a bijection, not a hash. It keeps small signed coordinates dense.
#[device]
fn up_id(x: i64, signed: bool) -> u32 {
    if signed { ((x as u32) << 1) ^ ((x as i32 >> 31) as u32) } else { x as u32 }
}
#[device]
fn up_value(x: u32, signed: bool) -> u32 {
    if signed { (x >> 1) ^ 0u32.wrapping_sub(x & 1) } else { x }
}

const MASK: u32 = u32::MAX;
const FRAGMENT_WARPS: usize = 16;
const MAX_SCATTER_STRIPES: usize = 64;

#[device]
fn up_thread() -> (usize, usize) {
    (
        (thread::blockIdx_x() * 256 + thread::threadIdx_x()) as usize,
        (thread::gridDim_x() * 256) as usize,
    )
}

#[device]
unsafe fn up_warp_max(v: u32, dst: *mut u32) {
    let mut value = v;
    let mut step = 16;
    while step != 0 {
        value = value.max(warp::shuffle_xor_u64(value as u64, step) as u32);
        step /= 2;
    }
    if warp::lane_id() == 0 {
        unsafe { DeviceAtomicU32::from_ptr(dst) }.fetch_max(value, Relaxed);
    }
}

/// OR one source's `(word, bits)` fragments into the bitmap row that starts
/// at word `row`, 32 fragments per warp step. Every lane MUST run the same
/// trip count: ptxas puts a YIELD in any loop holding an atomic, and a YIELD
/// releases the lanes parked at the enclosing convergence barrier. With
/// per-lane trip counts the warp splits for the rest of the kernel, and each
/// lane then repeats the row scan its warp was meant to share.
/// With `marks`, the OR that finds a word empty marks its 32-word tile: once
/// per word, and nothing for the ORs that follow. Marks only gain bits here,
/// so a stale cached read of one costs a repeated OR and no more.
#[device]
#[inline(always)]
unsafe fn up_or_fragments(
    list: *const u64, len: usize, bits: *mut u32, row: usize, marks: *mut u32, first: usize, step: usize,
) {
    unsafe {
        let mut base = first;
        while base < len {
            let j = base + warp::lane_id() as usize;
            if j < len {
                let v = *list.add(j);
                let word = row + (v >> 32) as usize;
                let held = DeviceAtomicU32::from_ptr(bits.add(word)).fetch_or(v as u32, Relaxed);
                if held == 0 && !marks.is_null() {
                    let mark = DeviceAtomicU32::from_ptr(marks.add(word >> 10));
                    let tile = 1u32 << ((word >> 5) & 31);
                    if mark.cached_snapshot() & tile == 0 { mark.fetch_or(tile, Relaxed); }
                }
            }
            base += step;
        }
    }
}

/// One reservation for all active lanes. All lanes of the warp participate.
#[device]
unsafe fn up_reserve(active: bool, total: *mut u32) -> u32 {
    let mask = warp::ballot_sync(MASK, active);
    let mut first = 0;
    if warp::lane_id() == 0 && mask != 0 {
        first = unsafe { DeviceAtomicU32::from_ptr(total) }.fetch_add(mask.count_ones(), Relaxed);
    }
    warp::shuffle_u64_sync(MASK, first as u64, 0) as u32 + (mask & warp::lanemask_lt()).count_ones()
}

/// One slot per active lane at the cursor of its own key. Lanes sharing a key
/// share one reservation, so a warp inside one key costs a single atomic. The
/// trip count is the warp's number of distinct keys, the same in every lane.
#[device]
unsafe fn up_reserve_keyed(active: bool, key: u32, cursors: *mut u32) -> u32 {
    let lane = warp::lane_id();
    let mut todo = warp::ballot_sync(MASK, active);
    let mut slot = 0;
    while todo != 0 {
        let owner = todo.trailing_zeros();
        let k = warp::shuffle_u64_sync(MASK, u64::from(key), owner) as u32;
        let same = warp::ballot_sync(MASK, active && key == k);
        let mut first = 0;
        if lane == owner {
            first = unsafe { DeviceAtomicU32::from_ptr(cursors.add(k as usize)) }.fetch_add(same.count_ones(), Relaxed);
        }
        first = warp::shuffle_u64_sync(MASK, u64::from(first), owner) as u32;
        if active && key == k {
            slot = first + (same & warp::lanemask_lt()).count_ones();
        }
        todo &= !same;
    }
    slot
}

/// An edge's rewritten source (zero when its lookup failed) and, for a live
/// edge, its compact head group.
#[device]
unsafe fn up_live_group(edge: *const u64, n: usize, gmap: *const u32, i: usize) -> (u32, usize) {
    unsafe {
        let e = if i < n { *edge.add(i) } else { 0 };
        let source = e as u32;
        (source, if source != 0 { (*gmap.add((e >> 32) as usize) - 1) as usize } else { 0 })
    }
}

/// Inclusive warp prefix and total, for enumerating the children of 32 words.
#[device]
fn up_prefix32(value: u32) -> (u32, u32) {
    let lane = warp::lane_id();
    let mut sum = value;
    let mut step = 1;
    while step < 32 {
        let prior = warp::shuffle_u64_sync(MASK, sum as u64, lane.wrapping_sub(step) & 31) as u32;
        if lane >= step { sum += prior; }
        step *= 2;
    }
    (sum - value, warp::shuffle_u64_sync(MASK, sum as u64, 31) as u32)
}

/// Consume compact `(destination group, zero-based source)` pairs. All four
/// representative workers share a source but own disjoint fragment windows.
#[device]
unsafe fn up_take_jobs(
    jobs: *const u64, count: usize, offset: *const u64, length: *const u32,
    frag: *const u64, words: usize, bits: *mut u32, marks: *mut u32, warps_per_ref: usize,
) {
    unsafe {
        let warps_per_block = thread::blockDim_x() as usize / 32;
        let warp = thread::blockIdx_x() as usize * warps_per_block + thread::threadIdx_x() as usize / 32;
        let stride = thread::gridDim_x() as usize * warps_per_block;
        let end = count * warps_per_ref;
        let mut worker = warp;
        while worker < end {
            let job = *jobs.add(worker / warps_per_ref);
            let source = job as u32 as usize;
            let list = frag.add(*offset.add(source) as usize);
            let n = *length.add(source) as usize;
            up_or_fragments(list, n, bits, (job >> 32) as usize * words, marks,
                            (worker % warps_per_ref) * 32, warps_per_ref * 32);
            worker += stride;
        }
    }
}

/// Decode one 32-word tile, a word per lane, to canonical candidates under a
/// single warp reservation, respecting the arena capacity. Word `i` belongs
/// to group `i / words`.
#[device]
#[inline(always)]
unsafe fn up_emit_tile(
    word: u32, i: usize, words: usize, gdecode: *const u32, wdecode: *const u32, p: Projection,
    count: *mut u64, out: *mut u64, capacity: u64,
) {
    unsafe {
        let mut v = word;
        let cnt = v.count_ones();
        let (prefix, rows) = up_prefix32(cnt);
        let mut base = 0;
        if warp::lane_id() == 0 && rows != 0 {
            base = DeviceAtomicU64::from_ptr(count).fetch_add(u64::from(rows), Relaxed);
        }
        let mut dest = warp::shuffle_u64_sync(MASK, base, 0) + u64::from(prefix);
        if v != 0 && dest < capacity {
            // Both the speculative matrix and each stripe fit in MAX_WORDS.
            let group = i as u32 / words as u32;
            let g = up_value(*gdecode.add(group as usize), p.group_signed);
            let page = *wdecode.add((i as u32 - group * words as u32) as usize);
            while v != 0 && dest < capacity {
                let c = up_value((page << 5) | v.trailing_zeros(), p.member_signed);
                *out.add(dest as usize) = up_pack(p, g, c);
                v &= v - 1;
                dest += 1;
            }
        }
    }
}

#[cuda_device::cuda_module]
mod union_project_kernels {
    use super::*;
    use cuda_device::{kernel, launch_bounds, launch_contract};

    /// A bound, not a selectivity estimate. Any run-local equal-prefix
    /// interval of length > 2*pitch contains two consecutive sample anchors.
    /// Measure such intervals exactly; shorter intervals need no lookup.
    #[kernel]
    #[launch_bounds(256)]
    #[launch_contract(domain=1,block=(256,1,1))]
    pub fn up_fanout_bound<W: Copy + Word>(v: RadixLayoutView<W, u64>, pitch: usize, peak: *mut u32) {
        unsafe {
            let (id, stride) = up_thread();
            let mut bound = 0;
            let mut r = 0;
            while r < v.keys.run_count {
                let desc = run(v.keys, r);
                let n = desc.keys_len as usize;
                let mut i = id * pitch;
                while i + pitch < n {
                    let f = decode_key(v, r, i as u64, 0);
                    if f == decode_key(v, r, (i + pitch) as u64, 0) {
                        let (low, high, _) = encode_prefix(v, [f].as_ptr(), 1);
                        let (a, b) = interval(desc, low, high);
                        bound = bound.max((b - a) as u32);
                    }
                    i += stride * pitch;
                }
                r += 1;
            }
            up_warp_max(bound, peak);
        }
    }

    /// Bound the dense lookup directory by the actual first-column code range.
    #[kernel]
    #[launch_bounds(256)]
    #[launch_contract(domain=1,block=(256,1,1))]
    pub fn up_limits<W: Copy + Word>(v: RadixLayoutView<W, u64>, limits: *mut u64) {
        unsafe {
            if up_thread().0 == 0 {
                let (mut low, mut high) = (u32::MAX, 0u32);
                let mut r = 0;
                while r < v.keys.run_count {
                    let len = run(v.keys, r).keys_len;
                    if len != 0 {
                        let bias = (*v.fields).signed << 31;
                        low = low.min((decode_key(v, r, 0u64, 0) as u32) ^ bias);
                        high = high.max((decode_key(v, r, len - 1, 0) as u32) ^ bias);
                    }
                    r += 1;
                }
                *limits = (u64::from(high) << 32) | u64::from(low);
            }
        }
    }

    /// Record sorted run boundaries by raw source symbol, twice per distinct
    /// prefix and not per candidate. Each half-word has exactly one writer.
    #[kernel]
    #[launch_bounds(256)]
    #[launch_contract(domain=1,block=(256,1,1))]
    pub fn up_directory<W: Copy + Word>(
        v: RadixLayoutView<W, u64>,
        low: u32,
        width: usize,
        dir: *mut u32,
    ) {
        unsafe {
            let (id, stride) = up_thread();
            let mut r = 0;
            while r < v.keys.run_count {
                let n = run(v.keys, r).keys_len as usize;
                let base = dir.add(2 * r as usize * width);
                let mut i = id;
                while i < n {
                    let f = decode_key(v, r, i as u64, 0) as u32;
                    let span = base.add(2 * f.wrapping_sub(low) as usize);
                    if i == 0 || decode_key(v, r, (i - 1) as u64, 0) as u32 != f {
                        *span = i as u32;
                    }
                    if i + 1 == n || decode_key(v, r, (i + 1) as u64, 0) as u32 != f {
                        *span.add(1) = (i + 1) as u32;
                    }
                    i += stride;
                }
                r += 1;
            }
        }
    }

    /// Give each high-fanout edge a warp, including when the delta has too
    /// few rows for one thread per edge to fill the device.
    #[kernel]
    #[launch_bounds(256)]
    #[launch_contract(domain=1,block=(256,1,1))]
    pub fn up_scatter<WD: Copy + Word, WR: Copy + Word>(
        delta: RadixLayoutView<WD, u64>,
        rhs: RadixLayoutView<WR, u64>,
        p: Projection,
        stripe_shift: u32,
        count: *mut u64,
        out: *mut u64,
        capacity: u64,
    ) {
        unsafe {
            let (id, stride) = up_thread();
            let lane = warp::lane_id();
            let mut dr = 0;
            while dr < delta.keys.run_count {
                let n = run(delta.keys, dr).keys_len as usize;
                let mut i = id / 32;
                while i < n << stripe_shift {
                    let root = i >> stripe_shift;
                    let stripe = i - (root << stripe_shift);
                    let f = [decode_key(delta, dr, root as u64, p.witness)];
                    let g = decode_key(delta, dr, root as u64, 1 - p.witness) as u32;
                    let (lo, hi, ok) = encode_prefix(rhs, f.as_ptr(), 1);
                    let mut r = 0;
                    while ok && r < rhs.keys.run_count {
                        let (a, b) = interval(run(rhs.keys, r), lo, hi);
                        // Disjoint half-open subranges. The sum of the
                        // reservations is exactly b-a, even on overflow.
                        let width = (b - a + (1u64 << stripe_shift) - 1) >> stripe_shift;
                        let a = (a + stripe as u64 * width).min(b);
                        let len = (b - a).min(width);
                        if len != 0 {
                            let mut dst = 0;
                            if lane == 0 {
                                dst = DeviceAtomicU64::from_ptr(count).fetch_add(len, Relaxed);
                            }
                            let base = warp::shuffle_u64_sync(MASK, dst, 0);
                            let mut j = u64::from(lane);
                            while j < len && base + j < capacity {
                                let c = decode_key(rhs, r, a + j, 1) as u32;
                                *out.add((base + j) as usize) = up_pack(p, g, c);
                                j += 32;
                            }
                        }
                        r += 1;
                    }
                    i += stride / 32;
                }
                dr += 1;
            }
        }
    }

    /// Direct bag expansion, also used for a count-only systematic sample.
    /// Lanes probe adjacent roots independently, share one reservation, and
    /// cooperate on the long child spans so their writes remain coalesced.
    #[kernel]
    #[launch_bounds(256)]
    #[launch_contract(domain = 1, block = (256, 1, 1))]
    pub fn up_direct<WD: Copy + Word, WR: Copy + Word>(
        delta: RadixLayoutView<WD, u64>,
        rhs: RadixLayoutView<WR, u64>,
        p: Projection,
        n: usize,
        draws: usize,
        count: *mut u64,
        out: *mut u64,
        capacity: u64,
        dir: *const u64,
        low: u32,
        width: usize,
    ) {
        unsafe {
            let (id, stride) = up_thread();
            let lane = warp::lane_id();
            let mut window = id - lane as usize;
            while window < draws {
                let i = window + lane as usize;
                let mut fits = false;
                let mut g = 0u32;
                let mut prefix = [0i64];
                if i < draws {
                    let mut pos = if draws == n {
                        i
                    } else {
                        (i * n + n / 2) / draws
                    };
                    let mut r = 0;
                    while pos >= run(delta.keys, r).keys_len as usize {
                        pos -= run(delta.keys, r).keys_len as usize;
                        r += 1;
                    }
                    prefix[0] = decode_key(delta, r, pos as u64, p.witness);
                    g = decode_key(delta, r, pos as u64, 1 - p.witness) as u32;
                    fits = true;
                }
                let (lo, hi, enc) = encode_prefix(rhs, prefix.as_ptr(), 1);
                let mut r = 0;
                while r < rhs.keys.run_count {
                    let (a, b) = if !dir.is_null() {
                        let index = (prefix[0] as u32).wrapping_sub(low) as usize;
                        let span = if fits && index < width {
                            *dir.add(r as usize * width + index)
                        } else {
                            0
                        };
                        (u64::from(span as u32), span >> 32)
                    } else if fits && enc {
                        interval(run(rhs.keys, r), lo, hi)
                    } else {
                        (0, 0)
                    };
                    if warp::ballot_sync(MASK, a != b) == 0 {
                        r += 1;
                        continue;
                    }
                    let len = b - a;
                    let mut sum = len;
                    let mut step = 1;
                    while step < 32 {
                        let prev = warp::shuffle_u64_sync(MASK, sum, lane.wrapping_sub(step) & 31);
                        if lane >= step {
                            sum += prev;
                        }
                        step *= 2;
                    }
                    let total = warp::shuffle_u64_sync(MASK, sum, 31);
                    let mut start = 0;
                    if lane == 0 && total != 0 {
                        start = DeviceAtomicU64::from_ptr(count).fetch_add(total, Relaxed);
                    }
                    let base = warp::shuffle_u64_sync(MASK, start, 0) + sum - len;
                    if capacity != 0 {
                        if len <= 8 {
                            let mut j = 0;
                            while j < len && base + j < capacity {
                                let c = decode_key(rhs, r, a + j, 1) as u32;
                                *out.add((base + j) as usize) = up_pack(p, g, c);
                                j += 1;
                            }
                        }
                        let mut todo = warp::ballot_sync(MASK, len > 8 && base < capacity);
                        while todo != 0 {
                            let owner = todo.trailing_zeros();
                            let first = warp::shuffle_u64_sync(MASK, a, owner);
                            let begin = warp::shuffle_u64_sync(MASK, base, owner);
                            let end =
                                warp::shuffle_u64_sync(MASK, len, owner).min(capacity - begin);
                            let head = warp::shuffle_u64_sync(MASK, u64::from(g), owner);
                            let mut j = u64::from(lane);
                            while j < end {
                                let c = decode_key(rhs, r, first + j, 1) as u32;
                                *out.add((begin + j) as usize) = up_pack(p, head as u32, c);
                                j += 32;
                            }
                            todo &= todo - 1;
                        }
                    }
                    r += 1;
                }
                window += stride;
            }
        }
    }

    /// Concatenate delta runs without assuming one run or a physical u64 key.
    #[kernel]
    #[launch_bounds(256)]
    #[launch_contract(domain = 1, block = (256, 1, 1))]
    pub fn up_delta<W: Copy + Word>(
        v: RadixLayoutView<W, u64>,
        p: Projection,
        edge: *mut u64,
        maxima: *mut u32,
        pilot: *const u64,
        threshold: u64,
    ) {
        unsafe {
            if !pilot.is_null() && *pilot < threshold { return; }
            let (id, stride) = up_thread();
            let (mut first, mut mg, mut mf) = (0usize, 0u32, 0u32);
            let mut r = 0;
            while r < v.keys.run_count {
                let len = run(v.keys, r).keys_len as usize;
                let mut i = id;
                while i < len {
                    let f = up_id(decode_key(v, r, i as u64, p.witness), (*v.fields.add(p.witness as usize)).signed != 0);
                    let g = up_id(decode_key(v, r, i as u64, 1 - p.witness), p.group_signed);
                    *edge.add(first + i) = (g as u64) << 32 | f as u64;
                    mg = mg.max(g);
                    mf = mf.max(f);
                    i += stride;
                }
                first += len;
                r += 1;
            }
            up_warp_max(mf, maxima);
            up_warp_max(mg, maxima.add(1));
        }
    }

    /// Compact the distinct witness symbols that need a lookup.
    #[kernel]
    #[launch_bounds(256)]
    #[launch_contract(domain = 1, block = (256, 1, 1))]
    pub fn up_sources(edge: *const u64, n: usize, map: *mut u32, list: *mut u32, count: *mut u32) {
        unsafe {
            let (id, stride) = up_thread();
            let lane = warp::lane_id() as usize;
            let mut w = id - lane;
            while w < n {
                let i = w + lane;
                let mut fresh = false;
                let mut f = 0;
                if i < n {
                    f = *edge.add(i) as u32;
                    fresh =
                        DeviceAtomicU32::from_ptr(map.add(f as usize)).fetch_or(1, Relaxed) == 0;
                }
                let pos = up_reserve(fresh, count);
                if fresh {
                    *list.add(pos as usize) = f;
                }
                w += stride;
            }
        }
    }

    /// Locate every queried prefix in every run, reserving child storage per witness.
    #[kernel]
    #[launch_bounds(256)]
    #[launch_contract(domain = 1, block = (256, 1, 1))]
    pub fn up_ranges<W: Copy + Word>(
        v: RadixLayoutView<W, u64>,
        sources: *const u32,
        n: usize,
        actual: *const u32,
        map: *mut u32,
        spans: *mut u64,
        offset: *mut u64,
        total: *mut u64,
        maxword: *mut u32,
    ) {
        unsafe {
            let n = if actual.is_null() { n } else { (*actual as usize).min(n) };
            let (mut i, stride) = up_thread();
            let mut peak = 0;
            while i < n {
                let f = *sources.add(i);
                let signed = (*v.fields).signed != 0;
                let prefix = [if signed { i64::from(up_value(f, true) as i32) } else { i64::from(f) }];
                let (lo, hi, ok) = encode_prefix(v, prefix.as_ptr(), 1);
                let mut sum = 0;
                let mut r = 0;
                while r < v.keys.run_count {
                    let (a, b) = if ok {
                        interval(run(v.keys, r), lo, hi)
                    } else {
                        (0, 0)
                    };
                    let p = spans.add(2 * (i * v.keys.run_count as usize + r as usize));
                    *p = a;
                    *p.add(1) = b;
                    if b > a {
                        let signed = (*v.fields.add(1)).signed != 0;
                        let last = up_id(decode_key(v, r, b - 1, 1), signed);
                        // Zigzag's maximum over a sorted interval is at an endpoint.
                        let high = if signed { last.max(up_id(decode_key(v, r, a, 1), true)) } else { last };
                        peak = peak.max(high >> 5);
                        sum += b - a;
                    }
                    r += 1;
                }
                *map.add(f as usize) = if sum == 0 { 0 } else { i as u32 + 1 };
                *offset.add(i) = DeviceAtomicU64::from_ptr(total).fetch_add(sum, Relaxed);
                i += stride;
            }
            up_warp_max(peak, maxword);
        }
    }

    /// Rewrite source IDs and mark the head groups with a nonempty range.
    #[kernel]
    #[launch_bounds(256)]
    #[launch_contract(domain = 1, block = (256, 1, 1))]
    pub fn up_live_edges(edge: *mut u64, n: usize, fmap: *const u32, gmap: *mut u32) {
        unsafe {
            let (mut i, stride) = up_thread();
            while i < n {
                let e = *edge.add(i);
                let f = *fmap.add(e as u32 as usize);
                let g = (e >> 32) as u32;
                *edge.add(i) = (u64::from(g) << 32) | u64::from(f);
                if f != 0 {
                    DeviceAtomicU32::from_ptr(gmap.add(g as usize)).store(1, Relaxed);
                }
                i += stride;
            }
        }
    }

    /// Encode windows of sorted children into sparse `(word, bits)` fragments.
    #[kernel]
    #[launch_bounds(128)]
    #[launch_contract(domain = 1, block = (128, 1, 1))]
    pub fn up_fragments<W: Copy + Word>(
        v: RadixLayoutView<W, u64>,
        spans: *const u64,
        n: usize,
        offset: *const u64,
        length: *mut u32,
        frag: *mut u64,
        wmap: *mut u32,
    ) {
        unsafe {
            // Four 128-thread CTAs per span; warp j owns windows j, j+16, ...
            let warp = thread::blockIdx_x() as usize * 4 + thread::threadIdx_x() as usize / 32;
            let lane = warp::lane_id();
            let mut span = warp / FRAGMENT_WARPS;
            while span < n {
                let parent = span / v.keys.run_count as usize;
                let r = (span % v.keys.run_count as usize) as u32;
                let mut a = *spans.add(span * 2) + ((warp % FRAGMENT_WARPS) * 32) as u64;
                let b = *spans.add(span * 2 + 1);
                while a < b {
                    let valid = a + u64::from(lane) < b;
                    let c = if valid {
                        up_id(decode_key(v, r, a + u64::from(lane), 1), (*v.fields.add(1)).signed != 0)
                    } else {
                        0
                    };
                    let word = c >> 5;
                    let mut mask = 1u32 << (c & 31);
                    // Segmented inclusive OR; only the last lane of a raw word
                    // in this window appends. Other windows/runs need not be
                    // stitched: their masks are combined in the final union.
                    let mut step = 1;
                    while step < 32 {
                        let from = lane.wrapping_sub(step) & 31;
                        let prev = warp::shuffle_u64_sync(
                            MASK,
                            (u64::from(word) << 32) | u64::from(mask),
                            from,
                        );
                        if lane >= step && prev >> 32 == u64::from(word) {
                            mask |= prev as u32;
                        }
                        step *= 2;
                    }
                    let next = warp::shuffle_u64_sync(MASK, word as u64, (lane + 1) & 31) as u32;
                    let end = valid && (lane == 31 || a + u64::from(lane) + 1 == b || next != word);
                    let at = up_reserve(end, length.add(parent));
                    if end {
                        *frag.add((*offset.add(parent) + u64::from(at)) as usize) =
                            (u64::from(word) << 32) | u64::from(mask);
                        DeviceAtomicU32::from_ptr(wmap.add(word as usize)).store(1, Relaxed);
                    }
                    a += (32 * FRAGMENT_WARPS) as u64;
                }
                span += thread::gridDim_x() as usize * 4 / FRAGMENT_WARPS;
            }
        }
    }

    /// Mark → dense positive ID. Zero remains the absent sentinel in `map`.
    #[kernel]
    #[launch_bounds(256)]
    #[launch_contract(domain = 1, block = (256, 1, 1))]
    pub fn up_rank(map: *mut u32, n: usize, decode: *mut u32, count: *mut u32) {
        unsafe {
            let (id, stride) = up_thread();
            let lane = warp::lane_id() as usize;
            let mut w = id - lane;
            while w < n {
                let i = w + lane;
                let active = i < n && *map.add(i) != 0;
                let pos = up_reserve(active, count);
                if active {
                    *map.add(i) = pos + 1;
                    *decode.add(pos as usize) = i as u32;
                }
                w += stride;
            }
        }
    }

    /// Replace raw word numbers with the compact per-invocation word IDs.
    #[kernel]
    #[launch_bounds(256)]
    #[launch_contract(domain = 1, block = (256, 1, 1))]
    pub fn up_remap_fragments(
        offset: *const u64,
        length: *const u32,
        n: usize,
        frag: *mut u64,
        wmap: *const u32,
    ) {
        unsafe {
            let (id, stride) = up_thread();
            // Preserve the fragment builder's parallelism on a long list.
            // Each worker owns one congruence class of fragment positions.
            let mut worker = id / 32;
            while worker < n * FRAGMENT_WARPS {
                let f = worker / FRAGMENT_WARPS;
                let p = frag.add(*offset.add(f) as usize);
                let mut j = (worker % FRAGMENT_WARPS) * 32 + id % 32;
                let end = *length.add(f) as usize;
                while j < end {
                    let v = *p.add(j);
                    *p.add(j) =
                        (u64::from(*wmap.add((v >> 32) as usize) - 1) << 32) | u64::from(v as u32);
                    j += FRAGMENT_WARPS * 32;
                }
                worker += stride / 32;
            }
        }
    }

    /// Count the live edges of every stripe of `stripe` compact head groups.
    #[kernel] #[launch_bounds(256)] #[launch_contract(domain=1,block=(256,1,1))]
    pub fn up_stripe_sizes(edge: *const u64, n: usize, gmap: *const u32, stripe: usize, sizes: *mut u32) {
        unsafe {
            let (id, stride) = up_thread();
            let lane = warp::lane_id() as usize;
            let mut w = id - lane;
            while w < n {
                let (source, g) = up_live_group(edge, n, gmap, w + lane);
                up_reserve_keyed(source != 0, (g / stripe) as u32, sizes);
                w += stride;
            }
        }
    }

    /// Exclusive scan of the stripe sizes into each stripe's first job, and
    /// its write cursor. One thread: stripes are few.
    #[kernel] #[launch_bounds(256)] #[launch_contract(domain=1,block=(256,1,1))]
    pub fn up_stripe_starts(starts: *mut u32, ends: *mut u32, stripes: usize) {
        unsafe {
            if up_thread().0 == 0 {
                let (mut sum, mut k) = (0u32, 0);
                while k < stripes {
                    let size = *starts.add(k);
                    *starts.add(k) = sum;
                    *ends.add(k) = sum;
                    sum += size;
                    k += 1;
                }
            }
        }
    }

    /// Counting sort of the live edges by stripe. A job is `(group within its
    /// stripe, zero-based source)`; stripe `k` owns the jobs up to `ends[k]`.
    /// Every edge is read here and never again per stripe.
    #[kernel] #[launch_bounds(256)] #[launch_contract(domain=1,block=(256,1,1))]
    pub fn up_stripe_jobs(edge: *const u64, n: usize, gmap: *const u32, stripe: usize,
                          ends: *mut u32, jobs: *mut u64) {
        unsafe {
            let (id, stride) = up_thread();
            let lane = warp::lane_id() as usize;
            let mut w = id - lane;
            while w < n {
                let (source, g) = up_live_group(edge, n, gmap, w + lane);
                let k = g / stripe;
                let pos = up_reserve_keyed(source != 0, k as u32, ends);
                if source != 0 {
                    *jobs.add(pos as usize) = (((g - k * stripe) as u64) << 32) | u64::from(source - 1);
                }
                w += stride;
            }
        }
    }

    /// One lane per membership word: enumerate its set bits into a single
    /// warp-sized reservation, preserving representative (not catalog) IDs.
    #[kernel] #[launch_bounds(128)] #[launch_contract(domain=1,block=(128,1,1))]
    pub fn up_rep_jobs(members: *const u32, catalog: *const u32, reps: usize, width: usize,
                       jobs: *mut u64, count: *mut u32) {
        unsafe {
            let i = thread::blockIdx_x() as usize * 128 + thread::threadIdx_x() as usize;
            let rep = i / width;
            let col = i % width;
            let mut v = if rep < reps { *members.add(*catalog.add(rep) as usize * width + col) } else { 0 };
            let (prefix, total) = up_prefix32(v.count_ones());
            if total == 0 { return; }
            let base = if warp::lane_id() == 0 {
                DeviceAtomicU32::from_ptr(count).fetch_add(total, Relaxed)
            } else { 0 };
            let mut at = warp::shuffle_u64_sync(MASK, u64::from(base), 0) as usize + prefix as usize;
            while v != 0 {
                let source = col * 32 + v.trailing_zeros() as usize;
                *jobs.add(at) = ((rep as u64) << 32) | source as u64;
                at += 1;
                v &= v - 1;
            }
        }
    }

    /// OR one stripe's slice of the sorted jobs, marking the tiles it sets.
    #[kernel] #[launch_bounds(256)] #[launch_contract(domain=1,block=(256,1,1))]
    pub fn up_take_edge_jobs(jobs: *const u64, start: *const u32, end: *const u32, offset: *const u64,
                             length: *const u32, frag: *const u64, words: usize, bits: *mut u32,
                             marks: *mut u32) {
        unsafe {
            let first = *start as usize;
            // One warp per list, with or without marks. Four of them, as for a
            // representative's membership, only help a list of more than 32
            // fragments; on a shorter one three read the job and skip it.
            up_take_jobs(jobs.add(first), *end as usize - first, offset, length, frag, words, bits, marks, 1)
        }
    }

    #[kernel] #[launch_bounds(128)] #[launch_contract(domain=1,block=(128,1,1))]
    pub fn up_take_rep_jobs(jobs: *const u64, count: *const u32, offset: *const u64,
                            length: *const u32, frag: *const u64, words: usize, bits: *mut u32) {
        unsafe {
            up_take_jobs(jobs, *count as usize, offset, length, frag, words, bits, core::ptr::null_mut(), 4)
        }
    }

    /// Count the stripe before reserving output. Without marks the last
    /// tile is zero-padded; otherwise a warp visits only marked tiles.
    #[kernel] #[launch_bounds(256)] #[launch_contract(domain=1,block=(256,1,1))]
    pub fn up_stripe_rows(bits: *const u32, marks: *const u32, tiles: usize, total: *mut u64) {
        unsafe {
            let (id, stride) = up_thread();
            let lane = warp::lane_id() as usize;
            let mut rows = 0u64;
            if marks.is_null() {
                let mut i = id;
                while i < tiles * 32 {
                    rows += u64::from((*bits.add(i)).count_ones());
                    i += stride;
                }
            } else {
                let mut chunk = id / 32;
                while chunk < tiles.div_ceil(32) {
                    let mut marked = *marks.add(chunk);
                    while marked != 0 {
                        let tile = chunk * 32 + marked.trailing_zeros() as usize;
                        rows += u64::from((*bits.add(tile * 32 + lane)).count_ones());
                        marked &= marked - 1;
                    }
                    chunk += stride / 32;
                }
            }
            let mut step = 16;
            while step != 0 {
                rows += warp::shuffle_xor_u64(rows, step);
                step /= 2;
            }
            if lane == 0 && rows != 0 {
                DeviceAtomicU64::from_ptr(total).fetch_add(rows, Relaxed);
            }
        }
    }

    /// Publish the marked tiles and return them, and their marks, to zero:
    /// the next stripe starts from a clean bitmap without a clear of its own.
    /// One warp owns a mark word. Lane 0 takes it for the whole warp, so
    /// every lane runs the same tiles.
    #[kernel] #[launch_bounds(256)] #[launch_contract(domain=1,block=(256,1,1))]
    pub fn up_publish_marked(bits: *mut u32, marks: *mut u32, tiles: usize, words: usize,
                             gdecode: *const u32, wdecode: *const u32, p: Projection,
                             count: *mut u64, out: *mut u64, capacity: u64) {
        unsafe {
            let (id, stride) = up_thread();
            let lane = warp::lane_id();
            let mut chunk = id / 32;
            while chunk < tiles.div_ceil(32) {
                let mut taken = 0;
                if lane == 0 {
                    taken = *marks.add(chunk);
                    if taken != 0 { *marks.add(chunk) = 0; }
                }
                let mut marked = warp::shuffle_u64_sync(MASK, u64::from(taken), 0) as u32;
                while marked != 0 {
                    let i = (chunk * 32 + marked.trailing_zeros() as usize) * 32 + lane as usize;
                    let v = *bits.add(i);
                    if v != 0 { *bits.add(i) = 0; }
                    up_emit_tile(v, i, words, gdecode, wdecode, p, count, out, capacity);
                    marked &= marked - 1;
                }
                chunk += stride / 32;
            }
        }
    }

    /// Atomic bitwise union of source fragments into one stripe of groups.
    #[kernel]
    #[launch_bounds(256)]
    #[launch_contract(domain = 1, block = (256, 1, 1))]
    pub fn up_union(
        edge: *const u64,
        n: usize,
        gmap: *const u32,
        offset: *const u64,
        length: *const u32,
        frag: *const u64,
        first: usize,
        groups: usize,
        words: usize,
        bits: *mut u32,
        shape: *const u32,
    ) {
        unsafe {
            // Speculative whole matrix: both consumers reject the same shape
            // before touching the matrix or cursor. Ordinary stripes use null.
            let (groups, words) = if shape.is_null() { (groups, words) } else {
                let (g, w) = (*shape as usize, *shape.add(1) as usize);
                if g * w > groups * words { return; }
                (g, w)
            };
            let (id, stride) = up_thread();
            let mut i = id / 32;
            while i < n {
                let e = *edge.add(i);
                let source = e as u32;
                if source != 0 {
                    let g = (*gmap.add((e >> 32) as usize) - 1) as usize;
                    if g >= first && g - first < groups {
                        let f = (source - 1) as usize;
                        let p = frag.add(*offset.add(f) as usize);
                        up_or_fragments(p, *length.add(f) as usize, bits, (g - first) * words,
                                        core::ptr::null_mut(), 0, 32);
                    }
                }
                i += stride / 32;
            }
        }
    }

    // A row is the exact set of live source IDs of one compact head group.
    #[kernel] #[launch_bounds(256)] #[launch_contract(domain=1,block=(256,1,1))]
    pub fn up_members(edge: *const u64, n: usize, gmap: *const u32, width: usize, members: *mut u32) {
        unsafe {
            let (mut i, step) = up_thread();
            while i < n {
                let e = *edge.add(i);
                if e as u32 != 0 {
                    let f = (e as u32 - 1) as usize;
                    let g = (*gmap.add((e >> 32) as usize) - 1) as usize;
                    DeviceAtomicU32::from_ptr(members.add(g * width + f / 32)).fetch_or(1 << (f % 32), Relaxed);
                }
                i += step;
            }
        }
    }

    /// Hashes choose a probe sequence only. Every reuse compares all membership
    /// words; only the thread that wins a vacant slot allocates a union ID.
    #[kernel] #[launch_bounds(256)] #[launch_contract(domain=1,block=(256,1,1))]
    pub fn up_intern(members: *const u32, groups: usize, width: usize, table: *mut u32, mask: usize,
                     owner: *mut u32, rank: *mut u32, catalog: *mut u32, count: *mut u32) {
        unsafe {
            let (id, stride) = up_thread();
            let lane = warp::lane_id();
            let mut g = id / 32;
            while g < groups {
                let row = members.add(g * width);
                let mut h = 0x811c9dc5u32;
                let mut k = lane as usize;
                while k < width {
                    h = (h ^ *row.add(k)).wrapping_mul(0x01000193);
                    k += 32;
                }
                // Mix lane index before reducing so permuting words across lanes
                // does not produce identical probe sequences.
                h = h.wrapping_mul(0x85ebca6b).rotate_left(lane);
                let mut step = 16;
                while step != 0 {
                    h ^= warp::shuffle_xor_u64(h as u64, step) as u32;
                    step /= 2;
                }
                let mut slot = h as usize & mask;
                loop {
                    let mut other = 0;
                    if lane == 0 {
                        let cell = DeviceAtomicU32::from_ptr(table.add(slot));
                        other = cell.load(Relaxed);
                        if other == 0 {
                            if let Err(old) = cell.compare_exchange(0, g as u32 + 1, Relaxed, Relaxed) {
                                other = old;
                            }
                        }
                    }
                    other = warp::shuffle_u64_sync(MASK, other as u64, 0) as u32;
                    if other == 0 {
                        if lane == 0 {
                            let r = DeviceAtomicU32::from_ptr(count).fetch_add(1, Relaxed);
                            *rank.add(g) = r;
                            *catalog.add(r as usize) = g as u32;
                            *owner.add(g) = g as u32;
                        }
                        break;
                    }
                    let rep = (other - 1) as usize;
                    let proposed = members.add(rep * width);
                    let mut equal = true;
                    let mut k = lane as usize;
                    while k < width && equal {
                        equal = *row.add(k) == *proposed.add(k);
                        k += 32;
                    }
                    if warp::ballot_sync(MASK, !equal) == 0 {
                        if lane == 0 { *owner.add(g) = rep as u32; }
                        break;
                    }
                    slot = (slot + 1) & mask;
                }
                g += stride / 32;
            }
        }
    }

    /// Each warp handles 32 possible sources of one representative group.
    #[kernel] #[launch_bounds(256)] #[launch_contract(domain=1,block=(256,1,1))]
    pub fn up_union_reps(members: *const u32, catalog: *const u32, reps: usize, width: usize,
                         offset: *const u64, length: *const u32, frag: *const u64, words: usize, bits: *mut u32) {
        unsafe {
            let (id, stride) = up_thread();
            let mut task = id / 32;
            while task < reps * width {
                let r = task / width;
                let k = task % width;
                let g = *catalog.add(r) as usize;
                let mut present = *members.add(g * width + k);
                while present != 0 {
                    let f = k * 32 + present.trailing_zeros() as usize;
                    let list = frag.add(*offset.add(f) as usize);
                    up_or_fragments(list, *length.add(f) as usize, bits, r * words, core::ptr::null_mut(), 0, 32);
                    present &= present - 1;
                }
                task += stride / 32;
            }
        }
    }

    /// Two passes over only the representative rows. The first stores one
    /// local offset per 32-word tile; the second materializes compact children.
    #[kernel] #[launch_bounds(256)] #[launch_contract(domain=1,block=(256,1,1))]
    pub fn up_rep_children(bits: *const u32, reps: usize, words: usize, tiles: usize, counts: *mut u32,
                           tile_offset: *mut u32, bases: *const u64, wdecode: *const u32, children: *mut u32) {
        unsafe {
            let (id, stride) = up_thread();
            let lane = warp::lane_id();
            let mut i = id / 32;
            while i < reps * tiles {
                let r = i / tiles;
                let word = i % tiles * 32 + lane as usize;
                let mut v = if word < words { *bits.add(r * words + word) } else { 0 };
                if warp::ballot_sync(MASK, v != 0) != 0 {
                    let (prefix, total) = up_prefix32(v.count_ones());
                    if children.is_null() {
                        if lane == 0 {
                            *tile_offset.add(i) = DeviceAtomicU32::from_ptr(counts.add(r)).fetch_add(total, Relaxed);
                        }
                    } else if v != 0 {
                        let mut dest = *bases.add(r) as usize + *tile_offset.add(i) as usize + prefix as usize;
                        let page = *wdecode.add(word) << 5;
                        while v != 0 {
                            *children.add(dest) = page | v.trailing_zeros();
                            dest += 1;
                            v &= v - 1;
                        }
                    }
                }
                i += stride / 32;
            }
        }
    }

    #[kernel] #[launch_bounds(256)] #[launch_contract(domain=1,block=(256,1,1))]
    pub fn up_rep_layout(groups: usize, owner: *const u32, rank: *const u32, counts: *const u32,
                         bases: *mut u64, out_off: *mut u64, totals: *mut u64) {
        unsafe {
            let (mut g, stride) = up_thread();
            while g < groups {
                let o = *owner.add(g) as usize;
                let r = *rank.add(o) as usize;
                let n = u64::from(*counts.add(r));
                *out_off.add(g) = DeviceAtomicU64::from_ptr(totals).fetch_add(n, Relaxed);
                if g == o { *bases.add(r) = DeviceAtomicU64::from_ptr(totals.add(1)).fetch_add(n, Relaxed); }
                g += stride;
            }
        }
    }

    /// A group's children are already distinct. Replicate coalesced ranges
    /// rather than scanning another mostly-empty bitmap per output group.
    #[kernel] #[launch_bounds(256)] #[launch_contract(domain=1,block=(256,1,1))]
    pub fn up_copy_groups(groups: usize, owner: *const u32, rank: *const u32, counts: *const u32,
                          bases: *const u64, out_off: *const u64, children: *const u32,
                          gdecode: *const u32, p: Projection, out: *mut u64) {
        unsafe {
            let mut g = thread::blockIdx_x() as usize;
            while g < groups {
                let r = *rank.add(*owner.add(g) as usize) as usize;
                let head = up_value(*gdecode.add(g), p.group_signed);
                let src = children.add(*bases.add(r) as usize);
                let dst = out.add(*out_off.add(g) as usize);
                let mut i = thread::threadIdx_x() as usize;
                let len = *counts.add(r) as usize;
                while i < len {
                    let c = up_value(*src.add(i), p.member_signed);
                    *dst.add(i) = up_pack(p, head, c);
                    i += 256;
                }
                g += thread::gridDim_x() as usize;
            }
        }
    }

    /// Decode each set bit to a canonical candidate, respecting the arena capacity.
    #[kernel]
    #[launch_bounds(256)]
    #[launch_contract(domain = 1, block = (256, 1, 1))]
    pub fn up_publish(
        bits: *const u32,
        n: usize,
        words: usize,
        gdecode: *const u32,
        wdecode: *const u32,
        p: Projection,
        count: *mut u64,
        out: *mut u64,
        capacity: u64,
        shape: *const u32,
    ) {
        unsafe {
            let (n, words) = if shape.is_null() { (n, words) } else {
                let (g, w) = (*shape as usize, *shape.add(1) as usize);
                if g * w > n { return; }
                (g * w, w)
            };
            let (id, stride) = up_thread();
            let lane = warp::lane_id() as usize;
            let mut w = id - lane;
            while w < n {
                let i = w + lane;
                let v = if i < n { *bits.add(i) } else { 0 };
                up_emit_tile(v, i, words, gdecode, wdecode, p, count, out, capacity);
                w += stride;
            }
        }
    }
}

thread_local! {
    static MODULE: std::cell::RefCell<Option<(std::sync::Arc<cuda_core::CudaContext>, union_project_kernels::LoadedModule)>> =
        const { std::cell::RefCell::new(None) };
    static FANOUT: std::cell::RefCell<[(u64, u32, u64); 32]> =
        const { std::cell::RefCell::new([(0, 0, 0); 32]) };
}

pub enum Outcome { Fallback, Detached(CandidateBatch), Private }

// A u64 cursor may occupy the first two words of a private (8-word)
// EpochCut header only when a proven bound makes its high word zero.
// The failure word at +2 also belongs exclusively to this writer. A
// shared Sequence head is NEVER a private slot, even with one writer.
fn private_cursor(arena: &CandidateArena, bound: u64) -> gpu_relational_runtime::Result<Option<*mut u64>> {
    let Some(dst) = arena.private_result().filter(|_| bound <= u32::MAX as u64) else { return Ok(None) };
    if !(dst as usize).is_multiple_of(8) { return Err("unaligned private UnionProject cursor".into()); }
    unsafe {
        cuda_core::simt::memory::memset_d8_async(dst as u64, 0, 4*size_of::<u32>(), arena.pool().stream().cu_stream())?;
    }
    Ok(Some(dst.cast()))
}

/// Execute a checked UnionProject over two binary key-only layouts. Returns
/// Fallback before publication if the dense-ID scratch would exceed its budget;
/// the ordinary generated enumeration remains valid on the same snapshots.
/// Both layouts carry full rows, with the RHS witness in physical column zero.
#[allow(clippy::too_many_arguments)]
pub fn execute<KD: ScalarTuple, WD: Word + 'static, KR: ScalarTuple, WR: Word + 'static>(
    arena: &mut CandidateArena,
    delta: &RadixLayout<KD, (), WD, u64, ()>,
    rhs: &RadixLayout<KR, (), WR, u64, ()>,
    witness_second: bool,
    group_first: bool,
    head: Option<&mut crate::HeadAttempt>,
) -> gpu_relational_runtime::Result<Outcome> {
    use cuda_core::LaunchConfig1D;
    let pool = arena.pool().clone();
    let stream = pool.stream();
    delta.validate(KD::COLUMNS)?;
    rhs.validate(KR::COLUMNS)?;
    let ([d0, d1], [via, member]) = (KD::COLUMNS, KR::COLUMNS) else {
        return Err("UnionProject requires two binary layouts".into());
    };
    let (witness, group) = if witness_second { (d1, d0) } else { (d0, d1) };
    if [witness, group, member].iter().any(|col| col.bits() > 32) { return Ok(Outcome::Fallback); }
    if witness != via {
        return Err("UnionProject coordinate ABI differs from its plan".into());
    }
    let cols = if group_first { [*group, *member] } else { [*member, *group] };
    let pack = Packing::with_columns(&cols)?;
    let sign = |col: gpu_relational_runtime::Column| if col.is_signed() { 1u64 << (col.bits() - 1) } else { 0 };
    let p = Projection {
        witness: u32::from(witness_second), group_first,
        group_signed: group.is_signed(), member_signed: member.is_signed(),
        low_width: cols[1].bits(), output_mask: u64::MAX >> (64 - pack.bits()),
        sign_bias: (sign(cols[0]) << cols[1].bits()) | sign(cols[1]),
    };
    let owners = || vec![delta.owner(), rhs.owner()];
    let n = delta.len();
    if n > u32::MAX as usize || rhs.len() > u32::MAX as usize { return Ok(Outcome::Fallback); }
    let crossover = 2_000_000 + 4 * n as u64;
    let append_raw = arena.has_head_target();
    let id = rhs.snapshot_id();
    let fanout_slot = id as usize % 32;
    let shift = rhs.packing().widths().nth(1).unwrap();
    let fields = (rhs.packing().bits() << 6) | shift;
    let known = FANOUT.with(|cache| {
        let (seen, packing, bound) = cache.borrow()[fanout_slot];
        (seen == id && packing == fields && bound != 0).then_some(bound)
    });
    let mut raw_bound = n as u64 * known.unwrap_or(rhs.len() as u64);
    let group_bits = delta.packing().widths().nth(usize::from(!witness_second)).unwrap();
    let per_rhs = ((1u64 << shift) * rhs.run_count() as u64).min(rhs.len() as u64);
    let per_delta = ((1u64 << group_bits) * delta.run_count() as u64).min(n as u64);
    raw_bound = raw_bound.min(n as u64 * per_rhs).min(rhs.len() as u64 * per_delta);
    // A set of binary rows contributes at most one pair per input pair.
    // If even that bound cannot select union, leave the native append kernel
    // on its asynchronous cursor without a pilot or per-hole count readback.
    // Bound both forms of speculative driver traversal by the same 8 MiB
    // of packed edges. Above that budget sample first: a small lease says
    // nothing about the work lost if a full expansion has to be discarded.
    // The proven small-bag path needs neither a trial nor a pilot.
    const SPECULATIVE_EDGES: usize = (8 << 20) / size_of::<u64>();
    if append_raw && (raw_bound < crossover || (n <= SPECULATIVE_EDGES &&
        head.is_some_and(|h| h.try_append(arena.head_capacity(), raw_bound, crossover)))) {
        return Ok(Outcome::Fallback);
    }
    let empty = |arena: &mut CandidateArena| -> gpu_relational_runtime::Result<_> {
        let lease = arena.reserve(pack.clone(), 0)?;
        arena.record_count(0);
        unsafe { lease.finish(0, owners()).map(Outcome::Detached) }
    };
    if n == 0 || rhs.len() == 0 {
        return empty(arena);
    }
    let _range = cq_gpu_runtime::nvtx::range(c"union_project");
    MODULE.with(|slot| -> gpu_relational_runtime::Result<_> {
        let mut slot = slot.borrow_mut();
        if slot.as_ref().is_none_or(|(ctx, _)| !std::sync::Arc::ptr_eq(ctx, pool.context())) {
            *slot = Some((pool.context().clone(), unsafe { union_project_kernels::load(pool.context())? }));
        }
        let m = &slot.as_ref().expect("module initialized above").1;
        let resident = cq_gpu_runtime::launch_grid_for_kernel(
            m.prepare_up_union(LaunchConfig1D::new(1, 256, 0))?.function(), usize::MAX, 256, 0,
        )?;
        let cfg = |threads: usize| LaunchConfig1D::new(threads.div_ceil(256).clamp(1, resident as usize) as u32, 256, 0);
        let u32s = |n: usize| unsafe { Buffer::<u32>::uninitialized(pool.clone(), n.max(1)) };
        let u64s = |n: usize| unsafe { Buffer::<u64>::uninitialized(pool.clone(), n.max(1)) };
        let zero = |n: usize| Buffer::<u32>::zeroed(pool.clone(), n.max(1));
        let read = |b: &Buffer<u32>| -> gpu_relational_runtime::Result<Vec<u32>> {
            let h = b.to_host()?;
            gpu_relational_runtime::record_readback();
            Ok(h)
        };
        let read64 = |b: &Buffer<u64>| -> gpu_relational_runtime::Result<u64> {
            let h = b.to_host()?;
            gpu_relational_runtime::record_readback();
            Ok(h[0])
        };

        let dv = delta.view_on(&pool)?;
        let rv = rhs.view_on(&pool)?;
        // This is the weighted bag fanout, not up_ranges' sum over distinct
        // sources. Systematic sampling also skips construction of that index
        // on misses. The complete emitter always validates its count.
        let sample=n.min(1024);
        let need_directory = witness_second && n >= 65536 && rhs.len() <= n;
        let mut directory_extent = None;
        let mut staged_edges = None;
        let skip_pilot = raw_bound < crossover || (!append_raw && n <= sample);
        let estimate=if n<256 || skip_pilot {0} else {
            let count=Buffer::<u64>::zeroed(pool.clone(),4)?;
            m.up_direct(stream,&m.prepare_up_direct::<WD,WR>(cfg(sample))?,dv,rv,p,n,sample,count.ptr(),std::ptr::null_mut(),0,std::ptr::null(),0,0)?;
            let sum = {
                let pitch = rhs.len().div_ceil(2048);
                if known.is_none() {
                    m.up_fanout_bound(stream, &m.prepare_up_fanout_bound::<WR>(cfg(rhs.len().div_ceil(pitch)))?,
                        rv, pitch, unsafe { count.ptr().add(1).cast() })?;
                }
                if need_directory && !append_raw {
                    m.up_limits(stream, &m.prepare_up_limits::<WR>(cfg(1))?, rv, unsafe { count.ptr().add(2) })?;
                }
                // Materialize at most 8 MiB speculatively; a failed pilot
                // leaves edges unwritten and no consumer ever reads them.
                let edge = if n <= SPECULATIVE_EDGES {
                    let edge = u64s(n)?;
                    let threshold = (u128::from(crossover) * sample as u128).div_ceil(n as u128) as u64;
                    m.up_delta(stream, &m.prepare_up_delta::<WD>(cfg(n))?, dv, p, edge.ptr(),
                        unsafe { count.ptr().add(3).cast() }, count.ptr(), threshold)?;
                    Some(edge)
                } else { None };
                let _trace = cq_gpu_runtime::nvtx::range(c"host2/read/union-pilot-and-extents");
                let h = count.to_host()?;
                gpu_relational_runtime::record_readback();
                if known.is_none() {
                    let max_run = h[1].max(2 * pitch as u64);
                    let bound = (rhs.len() as u64).min(max_run * rhs.run_count() as u64);
                    FANOUT.with(|cache| cache.borrow_mut()[fanout_slot] = (id, fields, bound));
                }
                if need_directory && !append_raw { directory_extent = Some(h[2]); }
                if u128::from(h[0]) * n as u128 >= u128::from(crossover) * sample as u128 {
                    staged_edges = edge.map(|e| (e, h[3] as u32, (h[3] >> 32) as u32));
                }
                h[0]
            };
            (u128::from(sum)*n as u128/sample as u128) as u64
        };
        // Same rule for both orientations/datasets. The fixed cost buys the
        // word index; the linear term avoids it on large, mostly missing
        // deltas. See the paired per-round cost table in join-lab/DESIGN.md.
        if estimate < crossover {
            if append_raw {
                return Ok(Outcome::Fallback);
            }
            let mut cap=arena.capacity_hint(&pack).max(if n<256{n}else{0});
            // Amortize a run-local prefix directory when the driver is large
            // relative to the lookup and not ordered by the probe prefix.
            let mut directory=None;
            let(mut low, mut width)=(0,0);
            if need_directory {
                let value = if let Some(value) = directory_extent { value } else {
                    let extent=u64s(1)?;
                    m.up_limits(stream,&m.prepare_up_limits::<WR>(cfg(1))?,rv,extent.ptr())?;
                    read64(&extent)?
                };
                low=value as u32;
                width=(value>>32) as usize+1-low as usize;
                low ^= u32::from(via.is_signed()) << 31;
                let entries=width.saturating_mul(rhs.run_count());
                if entries<=1<<24 {
                    let dir=Buffer::<u64>::zeroed(pool.clone(),entries)?;
                    m.up_directory(stream,&m.prepare_up_directory::<WR>(cfg(rhs.len()))?,rv,low,width,dir.ptr().cast::<u32>())?;
                    directory=Some(dir);
                }
            }
            let mut validated = None;
            loop {
                let lease=arena.reserve(pack.clone(),cap)?;
                let deferred = private_cursor(arena, raw_bound)?;
                let count = if deferred.is_some() { None } else { Some(Buffer::<u64>::zeroed(pool.clone(),1)?) };
                let cursor = deferred.unwrap_or_else(|| count.as_ref().unwrap().ptr());
                let wave_warps = resident as usize * (256 / 32);
                let thin = witness_second && n < wave_warps;
                if thin || (!witness_second && (n<65536 || estimate>32*n as u64)) {
                    // Increase parallelism only until the grid fills a wave.
                    // Full-width probes keep using the direct kernel.
                    let stripes = if thin {
                        wave_warps.div_ceil(n).next_power_of_two().min(MAX_SCATTER_STRIPES)
                    } else { 1 };
                    m.up_scatter(stream,&m.prepare_up_scatter::<WD,WR>(cfg(n*32*stripes))?,dv,rv,p,stripes.trailing_zeros(),cursor,lease.buffer().ptr(),lease.capacity() as u64)?;
                } else {
                    m.up_direct(stream,&m.prepare_up_direct::<WD,WR>(cfg(n))?,dv,rv,p,n,n,cursor,lease.buffer().ptr(),lease.capacity() as u64,directory.as_ref().map_or(std::ptr::null(),|buf|buf.ptr()),low,width)?;
                }
                if deferred.is_some() {
                    unsafe { arena.park_private(lease, owners(), None)? };
                    return Ok(Outcome::Private);
                }
                let rows = if let Some(rows) = validated { rows } else { usize::try_from(read64(count.as_ref().unwrap())?)? };
                if skip_pilot && rows as u64 >= crossover { break; }
                if rows>u32::MAX as usize{break;}
                if rows<=lease.capacity(){
                    arena.record_count(rows);
                    if gpu_relational_runtime::trace_kernels() {
                        eprintln!("gpu_union_project\tmethod=raw\tdriver={n}\testimate={estimate}\tcandidates={rows}");
                    }
                    return unsafe{lease.finish(rows,owners()).map(Outcome::Detached)};
                }
                // With skewed input the sample can miss a hot range. Once
                // the exact count is available, don't grow a duplicate bag
                // just to throw it away at admission.
                if rows as u64>=crossover {break;}
                cap=rows;
                validated = Some(rows);
            }
        }
        let (edges, mf, mg) = if let Some(staged) = staged_edges { staged } else {
            let edges = u64s(n)?;
            let maxima = zero(2)?;
            m.up_delta(stream, &m.prepare_up_delta::<WD>(cfg(n))?, dv, p, edges.ptr(), maxima.ptr(), std::ptr::null(), 0)?;
            let max = read(&maxima)?;
            (edges, max[0], max[1])
        };
        let nf = mf as usize + 1;
        let ng = mg as usize + 1;
        const MAX_WORDS: usize = 1 << 26; // 256 MiB per dense scratch array
        const MAX_JOBS: usize = MAX_WORDS / 2; // one u64 per possible reference
        if nf > MAX_WORDS || ng > MAX_WORDS { return Ok(Outcome::Fallback); }
        let fmap = zero(nf)?;
        let src = u32s(n.min(nf))?;
        // Pack child count, actual sources and largest occupied word into
        // one record. Dense scratch still respects HEAD's existing budgets.
        let ctl = Buffer::<u64>::zeroed(pool.clone(), 2)?;
        let source_count = unsafe { ctl.ptr().add(1).cast::<u32>() };
        m.up_sources(stream, &m.prepare_up_sources(cfg(n))?, edges.ptr(), n, fmap.ptr(), src.ptr(), source_count)?;
        let max_sources = n.min(nf);
        let bounded = max_sources.saturating_mul(rhs.run_count()) <= 1 << 19;
        let source_cap = if bounded { max_sources } else {
            let _trace = cq_gpu_runtime::nvtx::range(c"host2/read/union-source-count");
            let h = ctl.to_host()?;
            gpu_relational_runtime::record_readback();
            h[1] as u32 as usize
        };
        let span_cap = source_cap.checked_mul(rhs.run_count()).and_then(|s| s.checked_mul(2))
            .ok_or("UnionProject span capacity overflow")?;
        let spans = u64s(span_cap)?;
        let off = u64s(source_cap)?;
        let (total_ptr, peak_ptr) = (ctl.ptr(), unsafe { source_count.add(1) });
        m.up_ranges(stream, &m.prepare_up_ranges::<WR>(cfg(source_cap))?, rv, src.ptr(), source_cap,
                    if bounded { source_count } else { std::ptr::null() },
                    fmap.ptr(), spans.ptr(), off.ptr(), total_ptr, peak_ptr)?;
        let gmap = zero(ng)?;
        m.up_live_edges(stream, &m.prepare_up_live_edges(cfg(n))?, edges.ptr(), n, fmap.ptr(), gmap.ptr())?;
        let (sources, children, peak) = {
            let _trace = cq_gpu_runtime::nvtx::range(c"host2/read/union-child-word-source-counts");
            let h = ctl.to_host()?;
            gpu_relational_runtime::record_readback();
            let sources = h[1] as u32 as usize;
            if sources > source_cap || h[0] > rhs.len() as u64 {
                return Err("UnionProject range count exceeded input bound".into());
            }
            (sources, h[0] as usize, (h[1] >> 32) as u32)
        };
        let segments = sources * rhs.run_count();
        if children == 0 {
            return empty(arena);
        }

        // A fragment covers at least one physical child; the range reservation
        // sized by physical children is therefore sufficient across all runs.
        let nw = peak as usize + 1;
        if nw > MAX_WORDS { return Ok(Outcome::Fallback); }
        let frag = u64s(children)?;
        let length = zero(sources)?;
        let wmap = zero(nw)?;
        // Four CTAs form a complete cohort. Only a span count beyond CUDA's
        // maximum grid-x needs the kernel's grid-stride continuation.
        let blocks_per_span = FRAGMENT_WARPS / 4;
        let span_blocks = segments.min(i32::MAX as usize / blocks_per_span) * blocks_per_span;
        let fragment_cfg = LaunchConfig1D::new(span_blocks as u32, 128, 0);
        m.up_fragments(stream, &m.prepare_up_fragments::<WR>(fragment_cfg)?, rv, spans.ptr(), segments,
                       off.ptr(), length.ptr(), frag.ptr(), wmap.ptr())?;
        let final_ctl = Buffer::<u64>::zeroed(pool.clone(), 2)?;
        let shape = unsafe { final_ctl.ptr().add(1).cast::<u32>() };
        let gdecode = u32s(n.min(ng))?;
        let wdecode = u32s(nw)?;
        m.up_rank(stream, &m.prepare_up_rank(cfg(ng))?, gmap.ptr(), ng, gdecode.ptr(), shape)?;
        m.up_rank(stream, &m.prepare_up_rank(cfg(nw))?, wmap.ptr(), nw, wdecode.ptr(), unsafe { shape.add(1) })?;
        m.up_remap_fragments(stream, &m.prepare_up_remap_fragments(cfg(sources * FRAGMENT_WARPS * 32))?, off.ptr(), length.ptr(),
                             sources, frag.ptr(), wmap.ptr())?;
        let (groups, words) = {
            let ctl = &final_ctl;
            let max_cells = n.min(ng).saturating_mul(children.min(nw));
            let cells = max_cells.min(arena.previous_count().max(n.min(children)).clamp(1024, 1 << 22));
            if estimate < 50_000_000 {
                let bits = zero(cells)?;
                let cap = arena.capacity_hint(&pack).min(32 * cells).min(1 << 20);
                let lease = arena.reserve(pack.clone(), cap)?;
                let upper = n.min(ng) as u64 * (children.min(32 * nw) as u64);
                let deferred = if cells == max_cells { private_cursor(arena, upper)? } else { None };
                let cursor = deferred.unwrap_or(ctl.ptr());
                m.up_union(stream, &m.prepare_up_union(cfg(n * 32))?, edges.ptr(), n, gmap.ptr(),
                    off.ptr(), length.ptr(), frag.ptr(), 0, 1, cells, bits.ptr(), shape)?;
                m.up_publish(stream, &m.prepare_up_publish(cfg(cells))?, bits.ptr(), cells, cells,
                    gdecode.ptr(), wdecode.ptr(), p, cursor, lease.buffer().ptr(), lease.capacity() as u64, shape)?;
                if deferred.is_some() {
                    unsafe { arena.park_private(lease, owners(), None)? };
                    return Ok(Outcome::Private);
                }
                let _trace = cq_gpu_runtime::nvtx::range(c"host2/read/union-stripe-status");
                let h = ctl.to_host()?;
                gpu_relational_runtime::record_readback();
                let (g, w) = (h[1] as u32 as usize, (h[1] >> 32) as usize);
                if g == 0 || w == 0 { return Err("UnionProject nonempty ranges have empty compact dimensions".into()); }
                if g * w <= cells {
                    let rows = usize::try_from(h[0])?;
                    if rows > u32::MAX as usize { return Err("UnionProject candidate count exceeds arena limit".into()); }
                    let lease = if rows <= lease.capacity() { lease } else {
                        drop(lease);
                        let lease = arena.reserve(pack.clone(), rows)?;
                        let cursor = Buffer::<u64>::zeroed(pool.clone(), 1)?;
                        m.up_publish(stream, &m.prepare_up_publish(cfg(g*w))?, bits.ptr(), g*w, w,
                            gdecode.ptr(), wdecode.ptr(), p, cursor.ptr(), lease.buffer().ptr(),
                            lease.capacity() as u64, std::ptr::null())?;
                        lease
                    };
                    arena.record_count(rows);
                    return unsafe { lease.finish(rows, owners()).map(Outcome::Detached) };
                }
                (g, w)
            } else {
                let _trace = cq_gpu_runtime::nvtx::range(c"host2/read/union-compact-dimensions");
                let h = ctl.to_host()?;
                gpu_relational_runtime::record_readback();
                (h[1] as u32 as usize, (h[1] >> 32) as usize)
            }
        };
        debug_assert!(groups > 0 && words > 0);

        // Interning pays for a second matrix (group × source) to eliminate
        // repeated fragment visits and publishes. Bound both matrices, as in
        // the ordinary striped route; fall back if lists turn out dissimilar.
        let width = sources.div_ceil(32);
        if estimate >= 50_000_000
            && groups.saturating_mul(width) <= MAX_WORDS
        {
            let members = zero(groups * width)?;
            m.up_members(stream, &m.prepare_up_members(cfg(n))?, edges.ptr(), n, gmap.ptr(), width, members.ptr())?;
            let slots = (groups * 2).next_power_of_two();
            let table = zero(slots)?;
            let owner = u32s(groups)?;
            let rank = u32s(groups)?;
            let catalog = u32s(groups)?;
            let count = zero(1)?;
            m.up_intern(stream, &m.prepare_up_intern(cfg(groups * 32))?, members.ptr(), groups, width,
                        table.ptr(), slots - 1, owner.ptr(), rank.ptr(), catalog.ptr(), count.ptr())?;
            let reps = read(&count)?[0] as usize;
            if reps * 2 <= groups && reps.saturating_mul(words) <= MAX_WORDS {
                let bits = zero(reps * words)?;
                let membership_words = reps * width;
                if membership_words <= MAX_JOBS / 32 {
                    let jobs = u64s(membership_words * 32)?;
                    let count = zero(1)?;
                    let gen_cfg = LaunchConfig1D::new(membership_words.div_ceil(128) as u32, 128, 0);
                    m.up_rep_jobs(stream, &m.prepare_up_rep_jobs(gen_cfg)?, members.ptr(), catalog.ptr(),
                                  reps, width, jobs.ptr(), count.ptr())?;
                    let take_cfg = LaunchConfig1D::new(resident, 128, 0);
                    m.up_take_rep_jobs(stream, &m.prepare_up_take_rep_jobs(take_cfg)?, jobs.ptr(), count.ptr(),
                                       off.ptr(), length.ptr(), frag.ptr(), words, bits.ptr())?;
                } else {
                    m.up_union_reps(stream, &m.prepare_up_union_reps(cfg(membership_words * 32))?, members.ptr(),
                                    catalog.ptr(), reps, width, off.ptr(), length.ptr(), frag.ptr(), words, bits.ptr())?;
                }
                let tiles = words.div_ceil(32);
                let tile_offset = u32s(reps * tiles)?;
                let counts = zero(reps)?;
                let bases = u64s(reps)?;
                let out_off = u64s(groups)?;
                let totals = Buffer::<u64>::zeroed(pool.clone(), 2)?;
                let child_kernel = m.prepare_up_rep_children(cfg(reps * tiles * 32))?;
                m.up_rep_children(stream, &child_kernel, bits.ptr(), reps, words, tiles, counts.ptr(),
                                  tile_offset.ptr(), bases.ptr(), wdecode.ptr(), std::ptr::null_mut())?;
                m.up_rep_layout(stream, &m.prepare_up_rep_layout(cfg(groups))?, groups, owner.ptr(), rank.ptr(),
                                counts.ptr(), bases.ptr(), out_off.ptr(), totals.ptr())?;
                let sizes = totals.to_host()?;
                gpu_relational_runtime::record_readback();
                let rows = usize::try_from(sizes[0])?;
                if rows > u32::MAX as usize {
                    return Err("UnionProject candidate count exceeds arena limit".into());
                }
                if sizes[1] <= MAX_WORDS as u64 {
                    let child = u32s(sizes[1] as usize)?;
                    m.up_rep_children(stream, &child_kernel, bits.ptr(), reps, words, tiles, counts.ptr(),
                                      tile_offset.ptr(), bases.ptr(), wdecode.ptr(), child.ptr())?;
                    let lease = arena.reserve(pack.clone(), rows)?;
                    m.up_copy_groups(stream, &m.prepare_up_copy_groups(cfg(groups * 256))?, groups, owner.ptr(),
                                     rank.ptr(), counts.ptr(), bases.ptr(), out_off.ptr(), child.ptr(),
                                     gdecode.ptr(), p, lease.buffer().ptr())?;
                    arena.record_count(rows);
                    if gpu_relational_runtime::trace_kernels() {
                        eprintln!("gpu_union_project\tmethod=interned\tdriver={n}\tsources={sources}\tgroups={groups}\trepresentatives={reps}\tcandidates={rows}");
                    }
                    return unsafe { lease.finish(rows, owners()).map(Outcome::Detached) };
                }
            }
        }

        // Stripe the group dimension at 256 MiB, with a minimum of one group.
        // The cost of a stripe is what it holds, not its area:
        // - a counting sort gives each stripe its own slice of the live
        //   edges, so a delta row is read once and not once per stripe;
        // - each OR marks the 32-word tile it sets, counting and publishing
        //   visit marked tiles only, and publishing returns them to zero, so
        //   the bitmap is cleared once here and never per stripe;
        // - rows are counted before they are published, so the lease always
        //   fits and nothing is replayed to learn a size.
        let stripe = ((1usize << 26) / words).max(1).min(groups);
        let stripes = groups.div_ceil(stripe);
        let tiles = (stripe * words).div_ceil(32);
        // One non-reused stripe needs no clearing after publication. Skip
        // marking when two full u32 scans (count + publish) cost no more
        // traffic than writing the estimated bag of u64 witnesses. The
        // estimate affects only traversal, never capacity or membership.
        let dense = stripes == 1 && (stripe * words) as u64 <= estimate;
        let scratch = zero(tiles * 32 + if dense { 0 } else { tiles.div_ceil(32) })?;
        let bits = scratch.ptr();
        let marks = if dense { std::ptr::null_mut() } else { unsafe { bits.add(tiles * 32) } };
        let slices = zero(2 * stripes)?;
        let (starts, ends) = (slices.ptr(), unsafe { slices.ptr().add(stripes) });
        let jobs = u64s(n)?;
        if stripes > 1 {
            m.up_stripe_sizes(stream, &m.prepare_up_stripe_sizes(cfg(n))?, edges.ptr(), n, gmap.ptr(), stripe, starts)?;
            m.up_stripe_starts(stream, &m.prepare_up_stripe_starts(cfg(1))?, starts, ends, stripes)?;
        }
        m.up_stripe_jobs(stream, &m.prepare_up_stripe_jobs(cfg(n))?, edges.ptr(), n, gmap.ptr(), stripe,
                         ends, jobs.ptr())?;
        drop(edges);
        // Keep all eight native warps per CTA (6,816 workers on Ada).
        let take_kernel = m.prepare_up_take_edge_jobs(LaunchConfig1D::new(resident, 256, 0))?;
        let scan = cfg(if dense { stripe * words } else { tiles });
        let count_kernel = m.prepare_up_stripe_rows(scan)?;
        let marked_kernel = (!dense).then(|| m.prepare_up_publish_marked(scan)).transpose()?;
        let take = |k: usize| unsafe {
            m.up_take_edge_jobs(stream, &take_kernel, jobs.ptr(), starts.add(k), ends.add(k),
                                off.ptr(), length.ptr(), frag.ptr(), words, bits, marks)
        };
        let publish = |k: usize, cursor: *mut u64, lease: &gpu_relational_runtime::CandidateLease| {
            if let Some(kernel) = &marked_kernel {
                m.up_publish_marked(stream, kernel, bits, marks, tiles, words,
                                    unsafe { gdecode.ptr().add(k * stripe) }, wdecode.ptr(), p, cursor,
                                    lease.buffer().ptr(), lease.capacity() as u64)
            } else {
                m.up_publish(stream, &m.prepare_up_publish(scan)?, bits, groups * words, words,
                             gdecode.ptr(), wdecode.ptr(), p, cursor, lease.buffer().ptr(),
                             lease.capacity() as u64, std::ptr::null())
            }
        };
        let bound = groups as u64 * children.min(32 * words) as u64;
        if let Some(cursor) = private_cursor(arena, bound)? {
            let lease = arena.reserve(pack.clone(), arena.capacity_hint(&pack))?;
            for k in 0..stripes {
                take(k)?;
                publish(k, cursor, &lease)?;
            }
            unsafe { arena.park_private(lease, owners(), None)? };
            return Ok(Outcome::Private);
        }
        // [0] is the publish cursor, [1] the rows counted so far.
        let ctl = Buffer::<u64>::zeroed(pool.clone(), 2)?;
        let mut lease: Option<gpu_relational_runtime::CandidateLease> = None;
        let mut found = 0;
        for k in 0..stripes {
            take(k)?;
            m.up_stripe_rows(stream, &count_kernel, bits, marks, tiles, unsafe { ctl.ptr().add(1) })?;
            let total = {
                let _trace = cq_gpu_runtime::nvtx::range(c"host2/read/union-stripe-rows");
                let h = ctl.to_host()?;
                gpu_relational_runtime::record_readback();
                usize::try_from(h[1])?
            };
            if total > u32::MAX as usize {
                return Err("UnionProject candidate count exceeds arena limit".into());
            }
            if total == found { continue; }
            if lease.as_ref().is_none_or(|lease| total > lease.capacity()) {
                // Expect the stripes to come to be as full as those counted,
                // but never hold more than twice what is known to be needed.
                let projected = (total as u128 * stripes as u128).div_ceil(k as u128 + 1);
                let rows = projected.min(2 * total as u128).min(u128::from(u32::MAX)) as usize;
                let grown = arena.reserve(pack.clone(), rows.max(arena.capacity_hint(&pack)))?;
                if let Some(full) = lease.take() {
                    unsafe {
                        cuda_core::simt::memory::memcpy_dtod_async(
                            grown.buffer().cu_deviceptr(), full.buffer().cu_deviceptr(),
                            found * (pack.word_bits() as usize / 8), stream.cu_stream())?;
                    }
                }
                lease = Some(grown);
            }
            publish(k, ctl.ptr(), lease.as_ref().expect("reserved above"))?;
            found = total;
        }
        let Some(lease) = lease else { return empty(arena) };
        arena.record_count(found);
        if gpu_relational_runtime::trace_kernels() {
            eprintln!("gpu_union_project\tmethod=striped\tdriver={n}\tsources={sources}\tgroups={groups}\tstripes={stripes}\tcandidates={found}");
        }
        unsafe { lease.finish(found, owners()).map(Outcome::Detached) }
    })
}

#[cfg(test)]
mod kernel_tests {
    use super::union_project_kernels;
    use gpu_relational_runtime::{Buffer, RadixDirectoryRun, Pool, RadixLayout, RadixDirectoryRunParams, Result, SortedBatch};
    use cuda_core::LaunchConfig1D;

    #[test]
    fn fragments_match_each_parents_window_multiset() -> Result<()> {
        type Layout = RadixLayout<(u16, u16), (), u64, u64, ()>;
        let pool = Pool::new(0, 0, 0)?;
        let pack = Layout::derive_packing()?;
        let params = RadixDirectoryRunParams {
            ratio: 2, radix_bits: 0, merge_tile_rows: 32, block_threads: 256,
        };
        let mut set = RadixDirectoryRun::new_set(pool.clone(), params, pack.bits())?;
        // Each parent has two disjoint runs. Odd children start at 3 so a
        // raw word straddles window boundaries, including the 16-warp wrap.
        let parents: [[Vec<u16>; 2]; 5] = [
            [(0..1091).map(|k| 3 + 2 * k).collect(), (0..65).map(|k| 2 * k).collect()],
            [vec![], vec![4096]],
            [vec![], vec![]],
            [(8000..8032).collect(), vec![]],
            [(200..233).collect(), (400..431).collect()],
        ];
        for r in 0..2 {
            let mut keys: Vec<u64> = Vec::new();
            for (parent, runs) in parents.iter().enumerate() {
                for &member in &runs[r] {
                    keys.push(pack.pack(&[parent as i128, i128::from(member)])?);
                }
            }
            let buf = Buffer::from_host(pool.clone(), &keys)?;
            // SAFETY: rows above are strictly increasing by (parent, member).
            unsafe { set.append_sorted(SortedBatch::from_sorted(buf, keys.len())?)?; }
        }
        let rhs = Layout::publish(&set, pack)?;
        assert_eq!(rhs.run_count(), 2);
        let view = rhs.view_on(&pool)?;
        let n = parents.len();
        let segments = n * rhs.run_count();
        let sources = Buffer::from_host(pool.clone(), &(0..n as u32).collect::<Vec<_>>())?;
        let offsets = Buffer::<u64>::zeroed(pool.clone(), n)?;
        let spans = Buffer::<u64>::zeroed(pool.clone(), 2 * segments)?;
        let fmap = Buffer::<u32>::zeroed(pool.clone(), n)?;
        let total = Buffer::<u64>::zeroed(pool.clone(), 1)?;
        let maxword = Buffer::<u32>::zeroed(pool.clone(), 1)?;
        let m = unsafe { union_project_kernels::load(pool.context())? };
        let stream = pool.stream();
        m.up_ranges(stream, &m.prepare_up_ranges::<u64>(LaunchConfig1D::new(1, 256, 0))?,
            view, sources.ptr(), n, std::ptr::null(), fmap.ptr(), spans.ptr(), offsets.ptr(), total.ptr(), maxword.ptr())?;
        let lengths = Buffer::<u32>::zeroed(pool.clone(), n)?;
        let fragments = Buffer::<u64>::zeroed(pool.clone(), rhs.len())?;
        let words = usize::from(*parents.iter().flatten().flatten().max().unwrap()) / 32 + 1;
        let marked = Buffer::<u32>::zeroed(pool.clone(), words)?;
        // Two spans in flight, then grid-stride across the remaining parents.
        m.up_fragments(stream, &m.prepare_up_fragments::<u64>(LaunchConfig1D::new(8, 128, 0))?,
            view, spans.ptr(), segments, offsets.ptr(), lengths.ptr(), fragments.ptr(), marked.ptr())?;
        let (lengths, offsets, fragments) = (lengths.to_host()?, offsets.to_host()?, fragments.to_host()?);
        let mut expected_marks = vec![0; words];
        for (parent, runs) in parents.iter().enumerate() {
            let mut expected = Vec::new();
            for window in runs.iter().flat_map(|run| run.chunks(32)) {
                for segment in window.chunk_by(|a, b| a / 32 == b / 32) {
                    let word = segment[0] / 32;
                    let mask = segment.iter().fold(0u32, |bits, member| bits | (1 << (member % 32)));
                    expected.push((u64::from(word) << 32) | u64::from(mask));
                    expected_marks[usize::from(word)] = 1;
                }
            }
            assert_eq!(lengths[parent] as usize, expected.len(), "length of parent {parent}");
            let start = offsets[parent] as usize;
            let mut actual = fragments[start..start + expected.len()].to_vec();
            // Reservations are unordered. Don't dedup or OR across windows.
            expected.sort_unstable();
            actual.sort_unstable();
            assert_eq!(actual, expected, "fragments of parent {parent}");
        }
        assert_eq!(marked.to_host()?, expected_marks);
        Ok(())
    }

    #[test]
    fn compact_and_fallback_unions_match_every_bitmap_word() -> Result<()> {
        const SOURCES: usize = 1057;
        const WIDTH: usize = SOURCES.div_ceil(32);
        const WORDS: usize = 2557;
        let pool = Pool::new(0, 0, 0)?;
        let stream = pool.stream();
        let m = unsafe { union_project_kernels::load(pool.context())? };
        let cfg = |n: usize, block: u32| LaunchConfig1D::new(n.div_ceil(block as usize) as u32, block, 0);
        let mut offsets = vec![0u64; SOURCES];
        let mut lengths = vec![0u32; SOURCES];
        let mut fragments = Vec::new();
        // A missing window cannot hide behind another source: each source
        // contributes a different bit, and no word repeats within its list.
        let lists = [(0, 523), (2, 127), (31, 128), (32, 129), (63, 1), (96, 32), (1024, 33), (1056, 31)];
        for (bit, (source, len)) in lists.into_iter().enumerate() {
            offsets[source] = fragments.len() as u64;
            lengths[source] = len as u32;
            for j in 0..len {
                let word = (73 * j + source) % WORDS;
                fragments.push(((word as u64) << 32) | (1 << bit));
            }
        }
        let rows: [&[usize]; 6] = [
            &[0, 31, 1056], &[2, 31, 32, 1024], &[32, 63],
            &[0, 31, 1056], &[63, 96, 1024], &[32, 63],
        ];
        let mut expected = vec![0u32; rows.len() * WORDS];
        for (g, sources) in rows.iter().enumerate() {
            for &f in *sources {
                let first = offsets[f] as usize;
                for &fragment in &fragments[first..first + lengths[f] as usize] {
                    expected[g * WORDS + (fragment >> 32) as usize] |= fragment as u32;
                }
            }
        }
        let offsets = Buffer::from_host(pool.clone(), &offsets)?;
        let lengths = Buffer::from_host(pool.clone(), &lengths)?;
        let fragments = Buffer::from_host(pool.clone(), &fragments)?;
        // Raw group IDs are not compact ranks. Group 6 has only failed lookups.
        let group_map = [4u32, 1, 2, 5, 3, 6, 0];
        let mut edges = Vec::new();
        for f in 0..SOURCES {
            if f % 8 == 0 { edges.push(6u64 << 32); }
            for (raw, &rank) in group_map[..6].iter().enumerate() {
                if rows[(rank - 1) as usize].contains(&f) {
                    edges.push(((raw as u64) << 32) | (f as u64 + 1));
                }
            }
        }
        let n = edges.len();
        let edges = Buffer::from_host(pool.clone(), &edges)?;
        let gmap = Buffer::from_host(pool.clone(), &group_map)?;
        let jobs = Buffer::<u64>::zeroed(pool.clone(), n)?;
        // Two stripes share one counting sort and one bitmap; the second is
        // short. Edges are ordered by source, so a warp holds both stripes
        // and failed lookups. Eight warps scan ten mark words: grid stride.
        const STRIPE: usize = 4;
        let stripes = rows.len().div_ceil(STRIPE);
        let tiles = (STRIPE * WORDS).div_ceil(32);
        let starts = Buffer::<u32>::zeroed(pool.clone(), stripes)?;
        let ends = Buffer::<u32>::zeroed(pool.clone(), stripes)?;
        m.up_stripe_sizes(stream, &m.prepare_up_stripe_sizes(cfg(n, 256))?,
            edges.ptr(), n, gmap.ptr(), STRIPE, starts.ptr())?;
        m.up_stripe_starts(stream, &m.prepare_up_stripe_starts(cfg(1, 256))?, starts.ptr(), ends.ptr(), stripes)?;
        m.up_stripe_jobs(stream, &m.prepare_up_stripe_jobs(cfg(n, 256))?,
            edges.ptr(), n, gmap.ptr(), STRIPE, ends.ptr(), jobs.ptr())?;
        let (first_job, last_job) = (starts.to_host()?, ends.to_host()?);
        let compact = Buffer::<u32>::zeroed(pool.clone(), tiles * 32)?;
        let marks = Buffer::<u32>::zeroed(pool.clone(), tiles.div_ceil(32))?;
        let ctl = Buffer::<u64>::zeroed(pool.clone(), 2)?;
        let gdecode = Buffer::from_host(pool.clone(), &(0..rows.len() as u32).collect::<Vec<_>>())?;
        let wdecode = Buffer::from_host(pool.clone(), &(0..WORDS as u32).collect::<Vec<_>>())?;
        let p = super::Projection {
            witness: 0, group_first: true, group_signed: false, member_signed: false,
            low_width: 32, output_mask: u64::MAX, sign_bias: 0,
        };
        let capacity = expected.iter().map(|word| word.count_ones() as usize).sum::<usize>();
        let out = Buffer::<u64>::zeroed(pool.clone(), capacity)?;
        let mut published = 0;
        for k in 0..stripes {
            let first = k * STRIPE;
            let gs = STRIPE.min(rows.len() - first);
            let refs: usize = rows[first..first + gs].iter().map(|row| row.len()).sum();
            assert_eq!((last_job[k] - first_job[k]) as usize, refs, "jobs of stripe {first}");
            let fallback = Buffer::<u32>::zeroed(pool.clone(), gs * WORDS)?;
            m.up_take_edge_jobs(stream, &m.prepare_up_take_edge_jobs(cfg(256, 256))?,
                jobs.ptr(), unsafe { starts.ptr().add(k) }, unsafe { ends.ptr().add(k) }, offsets.ptr(),
                lengths.ptr(), fragments.ptr(), WORDS, compact.ptr(), marks.ptr())?;
            m.up_union(stream, &m.prepare_up_union(cfg(256, 256))?,
                edges.ptr(), n, gmap.ptr(), offsets.ptr(), lengths.ptr(), fragments.ptr(),
                first, gs, WORDS, fallback.ptr(), std::ptr::null())?;
            let stripe = &expected[first * WORDS..(first + gs) * WORDS];
            let bitmap = compact.to_host()?;
            assert_eq!(&bitmap[..gs * WORDS], stripe, "compact stripe {first}");
            assert!(bitmap[gs * WORDS..].iter().all(|word| *word == 0), "rows beyond stripe {first}");
            assert_eq!(fallback.to_host()?.as_slice(), stripe, "fallback stripe {first}");
            let dense = Buffer::<u32>::zeroed(pool.clone(), tiles * 32)?;
            m.up_take_edge_jobs(stream, &m.prepare_up_take_edge_jobs(cfg(256, 256))?,
                jobs.ptr(), unsafe { starts.ptr().add(k) }, unsafe { ends.ptr().add(k) }, offsets.ptr(),
                lengths.ptr(), fragments.ptr(), WORDS, dense.ptr(), std::ptr::null_mut())?;
            assert_eq!(dense.to_host()?, bitmap, "dense stripe {first}");
            let marked = marks.to_host()?;
            for tile in 0..tiles {
                let set = bitmap[tile * 32..(tile + 1) * 32].iter().any(|word| *word != 0);
                assert_eq!(marked[tile / 32] >> (tile % 32) & 1 == 1, set, "mark of tile {tile}, stripe {first}");
            }
            let dense_count = Buffer::<u64>::zeroed(pool.clone(), 1)?;
            let count_kernel = m.prepare_up_stripe_rows(cfg(256, 256))?;
            m.up_stripe_rows(stream, &count_kernel, compact.ptr(), std::ptr::null(), tiles, dense_count.ptr())?;
            m.up_stripe_rows(stream, &count_kernel, compact.ptr(), marks.ptr(), tiles, unsafe { ctl.ptr().add(1) })?;
            m.up_publish_marked(stream, &m.prepare_up_publish_marked(cfg(256, 256))?,
                compact.ptr(), marks.ptr(), tiles, WORDS, unsafe { gdecode.ptr().add(first) }, wdecode.ptr(), p,
                ctl.ptr(), out.ptr(), capacity as u64)?;
            let mut want = Vec::new();
            for (g, row) in stripe.chunks(WORDS).enumerate() {
                for (word, bits) in row.iter().enumerate() {
                    for bit in (0..32).filter(|bit| bits >> bit & 1 == 1) {
                        want.push(((first + g) as u64) << 32 | (word * 32 + bit) as u64);
                    }
                }
            }
            assert_eq!(dense_count.to_host()?, [want.len() as u64], "all tiles of stripe {first}");
            let end = published + want.len();
            assert_eq!(ctl.to_host()?, [end as u64; 2], "cursor and count after stripe {first}");
            let mut actual = out.to_host()?[published..end].to_vec();
            actual.sort_unstable();
            assert_eq!(actual, want, "published stripe {first}");
            assert!(compact.to_host()?.iter().all(|word| *word == 0), "bitmap after stripe {first}");
            assert!(marks.to_host()?.iter().all(|word| *word == 0), "marks after stripe {first}");
            published = end;
        }
        assert_eq!(published, capacity);

        let members = Buffer::<u32>::zeroed(pool.clone(), rows.len() * WIDTH)?;
        m.up_members(stream, &m.prepare_up_members(cfg(n, 256))?, edges.ptr(), n, gmap.ptr(), WIDTH, members.ptr())?;
        // Each distinct row exactly once, in non-rank order. WIDTH=34 puts
        // sparse membership words on both sides of warp and CTA boundaries.
        let representatives = [4u32, 2, 1, 3];
        let reps = representatives.len();
        let catalog = Buffer::from_host(pool.clone(), &representatives)?;
        let count = Buffer::<u32>::zeroed(pool.clone(), 1)?;
        let compact = Buffer::<u32>::zeroed(pool.clone(), reps * WORDS)?;
        let fallback = Buffer::<u32>::zeroed(pool.clone(), reps * WORDS)?;
        m.up_rep_jobs(stream, &m.prepare_up_rep_jobs(cfg(reps * WIDTH, 128))?,
            members.ptr(), catalog.ptr(), reps, WIDTH, jobs.ptr(), count.ptr())?;
        let refs: usize = representatives.iter().map(|&g| rows[g as usize].len()).sum();
        assert_eq!(count.to_host()?[0] as usize, refs);
        m.up_take_rep_jobs(stream, &m.prepare_up_take_rep_jobs(cfg(128, 128))?,
            jobs.ptr(), count.ptr(), offsets.ptr(), lengths.ptr(), fragments.ptr(), WORDS, compact.ptr())?;
        m.up_union_reps(stream, &m.prepare_up_union_reps(cfg(256, 256))?,
            members.ptr(), catalog.ptr(), reps, WIDTH, offsets.ptr(), lengths.ptr(), fragments.ptr(), WORDS, fallback.ptr())?;
        let (compact, fallback) = (compact.to_host()?, fallback.to_host()?);
        for (r, g) in representatives.into_iter().enumerate() {
            let row = &expected[g as usize * WORDS..(g as usize + 1) * WORDS];
            assert_eq!(&compact[r * WORDS..(r + 1) * WORDS], row, "compact representative {r}");
            assert_eq!(&fallback[r * WORDS..(r + 1) * WORDS], row, "fallback representative {r}");
        }
        Ok(())
    }
}
