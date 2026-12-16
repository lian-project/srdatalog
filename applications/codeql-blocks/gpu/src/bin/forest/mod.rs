//! Strict closure without recursive set admission. Each node owns a disjoint
//! output slice, and each lane in its warp emits every 32nd ancestor.
use super::{Edge, Result};
use cq_gpu_sequence_runtime::{Geometry, offsets};
use cuda_core::LaunchConfig1D;
use gpu_relational_runtime::{Buffer, OutputStaging, Pool};
use std::{collections::HashSet, sync::Arc, time::Instant};

// A link packs (distance, ancestor). Roots have a zero-distance self link.
// Multi-parent leaves can be split into independent paths iff their ancestor
// sets are disjoint. Extra paths use synthetic start indices, never as targets.
fn links(edges: &[Edge]) -> Option<(Vec<u64>, Vec<u32>)> {
    let nodes = edges.iter().map(|&(a, b)| a.max(b) as usize + 1).max()?;
    // The encoder assigns dense ids. Don't allocate a sparse domain or let
    // the last pointer doubling overflow the distance on a cyclic input.
    if nodes > edges.len() * 2 || nodes + edges.len() > 1 << 31 {
        return None;
    }
    let mut up: Vec<u64> = (0..nodes as u64).collect();
    let mut extra = Vec::new();
    const BRANCH: u64 = 1 << 63;
    for &(node, parent) in edges {
        let link = (1 << 32) | parent as u64;
        let slot = &mut up[node as usize];
        if *slot == node as u64 {
            *slot = link;
        } else {
            *slot |= BRANCH;
            extra.push(node);
            up.push(link);
        }
    }
    if !extra.is_empty() {
        if edges.iter().any(|&(_, p)| up[p as usize] & BRANCH != 0) {
            return None;
        }
        let mut seen = HashSet::new();
        for (i, &node) in extra.iter().enumerate() {
            let first = &mut up[node as usize];
            let new = *first & BRANCH != 0;
            *first &= !BRANCH;
            let mut check = |mut link: u64| {
                while link >> 32 != 0 {
                    let ancestor = link as u32;
                    if !seen.insert((node, ancestor)) {
                        return false;
                    }
                    link = up[ancestor as usize];
                }
                true
            };
            if (new && !check(up[node as usize])) || !check(up[nodes + i]) {
                return None;
            }
        }
    }
    Some((up, extra))
}

pub(super) struct Plan {
    module: kernels::LoadedModule,
    staging: OutputStaging,
    pool: Arc<Pool>,
}

impl Plan {
    pub(super) fn new(pool: Arc<Pool>) -> Result<Self> {
        let module = unsafe { kernels::load(pool.context())? };
        Ok(Self {
            module,
            staging: OutputStaging::new(&pool),
            pool,
        })
    }

    pub(super) fn run(
        &mut self,
        edges: &[Edge],
        sources: std::ops::Range<usize>,
    ) -> Result<Option<Vec<Edge>>> {
        let start = Instant::now();
        let Some((links, aliases)) = links(edges) else {
            return Ok(None);
        };
        let rows = links.len();
        let nodes = rows - aliases.len();
        let pool = &self.pool;
        let stream = pool.stream();
        let m = &self.module;
        let mut jumps = vec![Buffer::from_host(pool.clone(), &links)?];
        let aliases = Buffer::from_host(pool.clone(), &aliases)?;
        let setup = start.elapsed();
        let compute = Instant::now();
        let config =
            |items: usize| LaunchConfig1D::new(items.div_ceil(256).min(65535) as u32, 256, 0);
        let double = m.prepare_double_link(config(rows))?;
        // Retain powers 1..32 for the warp scatter. Higher powers are only
        // needed to find total depths, so ping-pong two scratch buffers.
        let mut level = 0;
        while level < 5 || (1usize << level) < nodes {
            // SAFETY: double_link writes one link for every start, on this stream.
            let next = unsafe { Buffer::<u64>::uninitialized(pool.clone(), rows)? };
            m.double_link(
                stream,
                &double,
                jumps.last().unwrap().ptr(),
                next.ptr(),
                rows,
            )?;
            if level > 5 {
                jumps.pop();
            }
            jumps.push(next);
            level += 1;
        }
        let positions = Buffer::<u32>::zeroed(pool.clone(), rows + 1)?;
        let meta = Buffer::<u32>::zeroed(pool.clone(), 4)?;
        m.lengths(
            stream,
            &m.prepare_lengths(config(rows))?,
            jumps.last().unwrap().ptr(),
            rows,
            nodes,
            aliases.ptr(),
            sources.start,
            sources.end,
            positions.ptr(),
            meta.ptr(),
        )?;
        if meta.to_host_prefix(1)?[0] != 0 {
            return Ok(None); // a chain of at least `nodes` edges contains a cycle
        }
        let count = offsets::scan(
            pool,
            &positions,
            rows,
            &meta,
            Geometry {
                block_threads: 256,
                shared_bytes: 0,
            },
        )?;
        // SAFETY: each warp fills precisely its scanned range. A lane only
        // dereferences a link whose endpoint lies in the original node domain.
        let pairs = unsafe { Buffer::<u64>::uninitialized(pool.clone(), count)? };
        m.expand(
            stream,
            &m.prepare_expand(config(rows * 32))?,
            rows,
            nodes,
            aliases.ptr(),
            positions.ptr(),
            jumps[0].ptr(),
            jumps[1].ptr(),
            jumps[2].ptr(),
            jumps[3].ptr(),
            jumps[4].ptr(),
            jumps[5].ptr(),
            pairs.ptr(),
        )?;
        stream.synchronize()?;
        let fixpoint = compute.elapsed();
        let output = Instant::now();
        let result = self
            .staging
            .download_mapped(&pairs, |p| ((p >> 32) as u32, p as u32))?;
        let download = output.elapsed();
        if std::env::var_os("GPU_DATALOG_PHASES").is_some() {
            for (name, t) in [
                ("setup", setup),
                ("fixpoint", fixpoint),
                ("output", download),
            ] {
                eprintln!("phase\t{name}\t{:.6}", t.as_secs_f64());
            }
        }
        Ok(Some(result))
    }
}

#[cuda_host::cuda_module]
mod kernels {
    use cuda_device::{
        atomic::{AtomicOrdering::Relaxed, DeviceAtomicU32},
        kernel, launch_bounds, launch_contract, thread,
    };

    #[kernel]
    #[launch_bounds(256)]
    #[launch_contract(domain = 1, block = (256, 1, 1))]
    pub fn double_link(src: *const u64, dst: *mut u64, rows: usize) {
        let mut i = thread::index_1d().get();
        while i < rows {
            unsafe {
                let link = *src.add(i);
                *dst.add(i) = (link & 0xffff_ffff_0000_0000) + *src.add(link as u32 as usize);
            }
            i += thread::gridDim_x() as usize * 256;
        }
    }

    #[kernel]
    #[launch_bounds(256)]
    #[launch_contract(domain = 1, block = (256, 1, 1))]
    pub fn lengths(
        src: *const u64,
        rows: usize,
        nodes: usize,
        aliases: *const u32,
        start: usize,
        end: usize,
        pos: *mut u32,
        meta: *mut u32,
    ) {
        let mut i = thread::index_1d().get();
        while i < rows {
            unsafe {
                let depth = (*src.add(i) >> 32) as u32;
                if depth as usize >= nodes {
                    DeviceAtomicU32::from_ptr(meta).fetch_or(1, Relaxed);
                }
                let node = if i < nodes {
                    i
                } else {
                    *aliases.add(i - nodes) as usize
                };
                *pos.add(i) = if node >= start && node < end {
                    depth
                } else {
                    0
                };
            }
            i += thread::gridDim_x() as usize * 256;
        }
    }

    #[kernel]
    #[launch_bounds(256)]
    #[launch_contract(domain = 1, block = (256, 1, 1))]
    pub fn expand(
        rows: usize,
        nodes: usize,
        aliases: *const u32,
        pos: *const u32,
        one: *const u64,
        two: *const u64,
        four: *const u64,
        eight: *const u64,
        sixteen: *const u64,
        stride: *const u64,
        out: *mut u64,
    ) {
        let tid = thread::index_1d().get();
        let lane = tid % 32;
        let mut i = tid / 32;
        while i < rows {
            unsafe {
                let mut at = *pos.add(i) as usize + lane;
                let end = *pos.add(i + 1) as usize;
                if at < end {
                    let node = if i < nodes {
                        i as u32
                    } else {
                        *aliases.add(i - nodes)
                    };
                    let mut d = *one.add(i) as u32;
                    if lane & 1 != 0 {
                        d = *one.add(d as usize) as u32;
                    }
                    if lane & 2 != 0 {
                        d = *two.add(d as usize) as u32;
                    }
                    if lane & 4 != 0 {
                        d = *four.add(d as usize) as u32;
                    }
                    if lane & 8 != 0 {
                        d = *eight.add(d as usize) as u32;
                    }
                    if lane & 16 != 0 {
                        d = *sixteen.add(d as usize) as u32;
                    }
                    while at < end {
                        *out.add(at) = ((node as u64) << 32) | d as u64;
                        d = *stride.add(d as usize) as u32;
                        at += 32;
                    }
                }
            }
            i += thread::gridDim_x() as usize * 8;
        }
    }
}
