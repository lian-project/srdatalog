//! Optional extra consequences of R(x,k) :- R(y,k), E(y,x), guards(y,k).
//! Walk from this publication's ordinary fresh rows, not from the whole table.
//! Every intermediate is published. Taking just one branch, or stopping early,
//! is safe: ordinary seminaive pivots still process every fresh row and edge.
use crate::walk_policy::{Policy, MAX_ROWS};
use cuda_core::LaunchConfig1D;
use cuda_device::{
    atomic::{AtomicOrdering::Relaxed, DeviceAtomicU32, DeviceAtomicU64},
    device, thread,
};
use gpu_relational_runtime::{
    radix_directory_run::device::{contains, decode_key, encode_prefix, interval, run},
    Buffer, PackedField, Pool, RadixDirectoryRun, RadixLayout, RadixLayoutView, Result,
    SortedBatch, Word,
};
use std::{any::Any, marker::PhantomData, sync::Arc};

// Different guards on the same propagation can have different packed widths.
// Keep the actual view type; a narrow guard must never read a wide key or vice versa.
#[derive(Clone, Copy)]
#[repr(C)]
struct Probe {
    narrow: RadixLayoutView<u64, u64>,
    wide: RadixLayoutView<u128, u64>,
    columns: [u32; 4],
    positive: u32,
}
// SAFETY: two device views and plain scalars, borrowed until the launch completes.
unsafe impl cuda_core::DeviceCopy for Probe {}

impl Probe {
    fn empty() -> Self {
        // Both repr(C) views consist solely of raw pointers and integers. A
        // zero field count marks an absent guard; its pointers are never read.
        unsafe { std::mem::zeroed() }
    }
}

pub struct Guard<'a>(Probe, PhantomData<&'a ()>);

/// Columns in guard packing order, indexing the propagated relation's packing.
pub fn guard<'a, K: 'static, W: Word>(
    pool: &Arc<Pool>,
    layout: &'a RadixLayout<K, (), W, u64, ()>,
    columns: &[usize],
    positive: bool,
) -> Result<Option<Guard<'a>>> {
    let mut probe = Probe::empty();
    if columns.is_empty()
        || columns.len() > probe.columns.len()
        || columns.len() != layout.packing().len()
    {
        return Ok(None);
    }
    for (dest, &src) in probe.columns.iter_mut().zip(columns) {
        *dest = u32::try_from(src)?;
    }
    probe.positive = positive as u32;
    let any = layout as &dyn Any;
    if let Some(l) = any.downcast_ref::<RadixLayout<K, (), u64, u64, ()>>() {
        probe.narrow = l.view_on(pool)?;
    } else if let Some(l) = any.downcast_ref::<RadixLayout<K, (), u128, u64, ()>>() {
        probe.wide = l.view_on(pool)?;
    } else {
        return Ok(None);
    }
    Ok(Some(Guard(probe, PhantomData)))
}

#[device]
fn value<W: Word>(row: W, field: PackedField) -> i64 {
    let raw = row.extract(field.shift, field.bits);
    if field.signed != 0 {
        raw.wrapping_sub(1u64 << (field.bits - 1)) as i64
    } else {
        raw as i64
    }
}

#[device]
unsafe fn allowed<W: Word, G: Word>(
    row: W,
    fields: *const PackedField,
    guard: Probe,
    view: RadixLayoutView<G, u64>,
) -> bool {
    let mut values = [0i64; 4];
    let mut k = 0;
    unsafe {
        while k < view.field_count {
            let column = *guard.columns.as_ptr().add(k as usize);
            *values.as_mut_ptr().add(k as usize) = value(row, *fields.add(column as usize));
            k += 1;
        }
        let (key, _, fits) = encode_prefix(view, values.as_ptr(), k);
        (fits && contains(view.keys, key)) == (guard.positive != 0)
    }
}

#[device]
unsafe fn passes<W: Word>(row: W, fields: *const PackedField, guard: Probe) -> bool {
    unsafe {
        if guard.narrow.field_count != 0 {
            allowed(row, fields, guard, guard.narrow)
        } else if guard.wide.field_count != 0 {
            allowed(row, fields, guard, guard.wide)
        } else {
            true
        }
    }
}

#[device]
fn replace<W: Word>(mut row: W, field: PackedField, code: u32) -> W {
    let lane = field.shift / 64;
    let bit = field.shift % 64;
    let mask = u64::MAX >> (64 - field.bits);
    row.set_lane(lane, row.lane(lane) & !(mask << bit));
    if bit + field.bits > 64 {
        row.set_lane(lane + 1, row.lane(lane + 1) & !(mask >> (64 - bit)));
    }
    row.insert(field.shift, field.bits, code as u64);
    row
}

// A claim stores the index of an immutable input plus the new point. This
// gives exact comparisons even for 128-bit rows, without publishing a pointer
// to a racing writer or spinning on a lock. A full bucket stops only this walk.
#[device]
unsafe fn claim<W: Word>(
    row: W,
    field: PackedField,
    seed: usize,
    seeds: *const W,
    table: *mut u64,
    mask: usize,
) -> bool {
    let point = row.extract(field.shift, field.bits);
    let entry = ((seed as u64 + 1) << 32) | point;
    let mut hash = 0u64;
    let mut lane = 0;
    while lane < W::BITS / 64 {
        hash = (hash ^ row.lane(lane)).wrapping_mul(0x9e3779b97f4a7c15);
        hash ^= hash >> 31;
        lane += 1;
    }
    let mut probe = 0;
    while probe < 8 {
        let slot = (hash as usize).wrapping_add(probe) & mask;
        let cell = unsafe { DeviceAtomicU64::from_ptr(table.add(slot)) };
        match cell.compare_exchange(0, entry, Relaxed, Relaxed) {
            Ok(_) => return true,
            Err(old) => {
                let prior = unsafe { *seeds.add(((old >> 32) - 1) as usize) };
                if row.compare(&replace(prior, field, old as u32)).is_eq() {
                    return false;
                }
            }
        }
        probe += 1;
    }
    false
}

#[cuda_device::cuda_module]
mod walk_kernels {
    use super::*;
    use cuda_device::{kernel, launch_bounds, launch_contract};

    #[kernel]
    #[launch_bounds(256)]
    #[launch_contract(domain=1,block=(256,1,1))]
    pub fn walk_paths<W: Copy + Word, E: Copy + Word>(
        committed: RadixLayoutView<W, u64>,
        edge: RadixLayoutView<E, u64>,
        point: u32,
        to: u32,
        a: Probe,
        b: Probe,
        seeds: *const W,
        n: usize,
        budget: usize,
        table: *mut u64,
        mask: usize,
        output: *mut W,
        count: *mut u32,
    ) {
        let i = thread::index_1d().get() as usize;
        if i >= n {
            return;
        }
        unsafe {
            let field = *committed.fields.add(point as usize);
            let mut row = *seeds.add(i);
            *output.add(i) = row;
            let mut depth = 0;
            'path: while depth < budget {
                if !passes(row, committed.fields, a) || !passes(row, committed.fields, b) {
                    break;
                }
                let key = value(row, field);
                let (lo, hi, fits) = encode_prefix(edge, &key, 1);
                if !fits {
                    break;
                }
                let mut r = 0;
                // Leave wide fanout to the regular parallel join. Look at a
                // bounded prefix so a cycle or a hub cannot monopolize a lane.
                let mut tried = 0;
                while r < edge.keys.run_count && tried < 4 {
                    let (mut j, end) = interval(run(edge.keys, r), lo, hi);
                    while j < end && tried < 4 {
                        let x = decode_key(edge, r, j, to);
                        j += 1;
                        tried += 1;
                        let code = if field.signed != 0 {
                            x.wrapping_add(1i64 << (field.bits - 1))
                        } else {
                            x
                        };
                        if code < 0 || code as u64 >= (1u64 << field.bits) {
                            continue;
                        }
                        let next = replace(row, field, code as u32);
                        if contains(committed.keys, next)
                            || !claim(next, field, i, seeds, table, mask)
                        {
                            continue;
                        }
                        let pos = DeviceAtomicU32::from_ptr(count).fetch_add(1, Relaxed);
                        *output.add(n + pos as usize) = next;
                        row = next;
                        depth += 1;
                        continue 'path;
                    }
                    r += 1;
                }
                break;
            }
        }
    }
}

thread_local! {
    static MODULE: std::cell::RefCell<Option<(Arc<cuda_core::CudaContext>, walk_kernels::LoadedModule)>> =
        const { std::cell::RefCell::new(None) };
}

/// One instance per relation per evaluation. Never retain a device snapshot
/// across publications: edges and the committed set can both change.
pub struct Walk {
    policy: Policy,
    enabled: bool,
}
impl Default for Walk {
    fn default() -> Self {
        let enabled = std::env::var_os("GPU_DATALOG_WALK").as_deref()
            != Some(std::ffi::OsStr::new("0"))
            && crate::bitvector_closure::Strategy::select(true)
                == crate::bitvector_closure::Strategy::Adaptive;
        Self {
            policy: Policy::default(),
            enabled,
        }
    }
}

impl Walk {
    pub fn budget(&mut self, round: usize, fresh: usize, candidates: usize, edges: usize) -> usize {
        if !self.enabled || fresh == 0 || edges == 0 {
            return 0;
        }
        self.policy
            .budget(round, fresh, candidates, edges)
            .min((MAX_ROWS / fresh).saturating_sub(1))
    }

    /// # Safety
    /// `fresh` is the ordinary admission of `state` in `relation`'s packing,
    /// on this stream. The first edge column is the source point and `to` the
    /// destination. All views are immutable until the ordinary publication.
    pub unsafe fn expand<K: 'static, W: Word, EK: 'static, E: Word>(
        &mut self,
        state: &RadixDirectoryRun<W, u64, ()>,
        relation: &RadixLayout<K, (), W, u64, ()>,
        fresh: SortedBatch<W>,
        point: usize,
        edges: &RadixLayout<EK, (), E, u64, ()>,
        to: usize,
        guards: &[Option<Guard<'_>>],
        budget: usize,
        name: &str,
        round: usize,
    ) -> Result<SortedBatch<W>> {
        let n = fresh.len();
        let mut probes = [Probe::empty(); 2];
        if guards.len() > probes.len()
            || guards.iter().any(Option::is_none)
            || relation
                .packing()
                .packed_fields()
                .nth(point)
                .is_none_or(|f| f.bits > 32 || f.bits == 0)
            || to >= edges.packing().len()
            || guards.iter().flatten().any(|g| {
                g.0.columns
                    .iter()
                    .any(|&c| c as usize >= relation.packing().len())
            })
        {
            self.enabled = false;
            return Ok(fresh);
        }
        for (dst, src) in probes.iter_mut().zip(guards.iter().flatten()) {
            *dst = src.0;
        }
        if n == 0 || budget == 0 || budget >= MAX_ROWS || n > MAX_ROWS / (budget + 1) {
            return Ok(fresh);
        }
        let capacity = n * (budget + 1);
        let slots = (2 * n * budget).next_power_of_two();
        let pool = state.pool();
        let table = Buffer::<u64>::zeroed(pool.clone(), slots)?;
        let count = Buffer::<u32>::zeroed(pool.clone(), 1)?;
        // Each thread copies one seed, then appends at most `budget` rows.
        let output = unsafe { Buffer::<W>::uninitialized(pool.clone(), capacity)? };
        MODULE.with(|cache| -> Result<()> {
            let mut slot = cache.borrow_mut();
            if slot
                .as_ref()
                .is_none_or(|(ctx, _)| !Arc::ptr_eq(ctx, pool.context()))
            {
                *slot = Some((pool.context().clone(), unsafe {
                    walk_kernels::load(pool.context())?
                }));
            }
            let m = &slot.as_ref().unwrap().1;
            let grid = LaunchConfig1D::new(n.div_ceil(256) as u32, 256, 0);
            m.walk_paths(
                pool.stream(),
                &m.prepare_walk_paths::<W, E>(grid)?,
                relation.view_on(pool)?,
                edges.view_on(pool)?,
                point as u32,
                to as u32,
                probes[0],
                probes[1],
                fresh.buffer().ptr(),
                n,
                budget,
                table.ptr(),
                slots - 1,
                output.ptr(),
                count.ptr(),
            )?;
            Ok(())
        })?;
        let added = count.to_host()?[0] as usize;
        gpu_relational_runtime::record_readback();
        let result = if added == 0 {
            fresh
        } else {
            // Canonicalize the union, including overlap with the starting frontier.
            unsafe { state.fresh(&output, n + added)? }
        };
        let extra = result.len() - n;
        self.policy.feedback(n, extra);
        if crate::bitvector_closure::trace() {
            eprintln!("gpu_datalog_walk\trelation={name}\tround={round}\tbudget={budget}\tseeds={n}\textra={extra}");
        }
        Ok(result)
    }
}
