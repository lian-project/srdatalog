use gpu_relational_runtime::{
    Buffer, CandidateArena, CandidateBatch, Packing, Pool, RadixDirectoryRun, RadixDirectoryRunParams, Result, SortedBatch, Word,
};
use std::{
    fs::File,
    io::{BufWriter, Write},
    mem::size_of,
    path::PathBuf,
    sync::Arc,
    time::Instant,
};

pub(super) struct Measurement<W> {
    rows: usize,
    distinct: usize,
    seconds: f64,
    export: Option<(PathBuf, Vec<W>)>,
}

pub(super) fn batch<W: Word>(batch: &CandidateBatch) -> Result<Measurement<W>> {
    measure(batch.pool(), batch.packing(), |sorter| {
        // SAFETY: a detached batch is already an immutable initialized
        // interval. The empty set has no exclusions. Gather can borrow it
        // directly; radix still copies into private mutable scratch.
        let unique = unsafe { sorter.fresh_batches(batch.packing(), std::slice::from_ref(batch), None)? };
        Ok(Some((batch.len(), unique)))
    })?.ok_or_else(|| "missing private batch".into())
}

fn interval(first: usize, [end, failure]: [u32; 2], capacity: usize) -> Option<usize> {
    // A low cursor can look in bounds after wrap. The failure word is sticky.
    if failure != 0 || end as usize > capacity { return None; }
    (end as usize).checked_sub(first)
}

/// # Safety
/// Same prefix initialization and stream ordering as `Timer::measure_head`.
pub(super) unsafe fn head<W: Word>(arena: &CandidateArena, packing: &Packing, first: usize) -> Result<Option<Measurement<W>>> {
    let pool = arena.pool();
    measure(pool, packing, |sorter| {
        let (base, capacity, cursor) = arena.head_target(packing)?;
        let mut status = [0u32; 2];
        // SAFETY: the live head owns this initialized pair through synchronization.
        unsafe {
            cuda_core::simt::memory::memcpy_dtoh_async(
                status.as_mut_ptr(), cursor as u64, size_of::<[u32; 2]>(), pool.stream().cu_stream(),
            )?;
        }
        pool.stream().synchronize()?;
        gpu_relational_runtime::record_readback();
        let Some(rows) = interval(first, status, capacity) else { return Ok(None) };
        // SAFETY: the sticky failure flag and writer contract establish
        // this initialized interval. The private copy precedes its sort.
        let input = unsafe { Buffer::<W>::uninitialized(pool.clone(), rows)? };
        if rows != 0 {
            unsafe {
                cuda_core::simt::memory::memcpy_dtod_async(
                    input.cu_deviceptr(), base as u64 + (first * size_of::<W>()) as u64,
                    input.bytes(), pool.stream().cu_stream(),
                )?;
            }
        }
        Ok(Some((rows, unsafe { sorter.sort_unique(&input, rows)? })))
    })
}

fn measure<W: Word>(
    pool: &Arc<Pool>, packing: &Packing,
    sort: impl FnOnce(&RadixDirectoryRun<W, u64, ()>) -> Result<Option<(usize, SortedBatch<W>)>>,
) -> Result<Option<Measurement<W>>> {
    // Candidate lanes are native u128 at 128 bits, not MS-first [u64; 2].
    if W::BITS != packing.word_bits() || (W::BITS == 128 && W::MS_FIRST) {
        return Err("distinct word does not match native candidate packing".into());
    }
    let sorter = RadixDirectoryRun::<W, u64, ()>::new_set(
        pool.clone(),
        RadixDirectoryRunParams {
            ratio: 2,
            radix_bits: 0,
            merge_tile_rows: 1024,
            block_threads: 256,
        },
        W::BITS,
    )?;
    pool.context().synchronize()?;
    let start = Instant::now();
    let Some((rows, unique)) = sort(&sorter)? else { return Ok(None) };
    pool.context().synchronize()?;
    let seconds = start.elapsed().as_secs_f64();
    let distinct = unique.len();
    let export = match std::env::var_os("SINGLE_GATE_DIR") {
        Some(dir) => Some((PathBuf::from(dir), unique.buffer().to_host_prefix(distinct)?)),
        None => None,
    };
    Ok(Some(Measurement { rows, distinct, seconds, export }))
}

impl<W: Word> Measurement<W> {
    pub(super) fn report(self, hole: usize, round: usize, packing: &Packing) -> Result<()> {
        let Self { rows, distinct, seconds, export } = self;
        eprintln!("single_distinct\t{hole}\t{round}\t{rows}\t{distinct}\t{seconds:.9}");
        let Some((dir, keys)) = export else { return Ok(()) };
        let mut out = BufWriter::new(File::create(dir.join(format!("{hole}-{round}.u32")))?);
        for key in keys {
            // Invert the sign bias in logical field order without allocating a row.
            for field in packing.packed_fields() {
                let encoded = key.extract(field.shift, field.bits);
                let bias = i128::from(field.signed) << (field.bits - 1);
                let value = u32::try_from(i128::from(encoded) - bias)?;
                out.write_all(&value.to_le_bytes())?;
            }
        }
        out.flush()?;
        Ok(())
    }
}

#[test]
fn only_initialized_prefixes_can_be_sampled() {
    assert_eq!(interval(3, [8, 0], 8), Some(5));
    assert_eq!(interval(3, [3, 0], 8), Some(0));
    assert_eq!(interval(3, [9, 0], 8), None);
    assert_eq!(interval(3, [2, 0], 8), None);
    assert_eq!(interval(3, [4, 1], 8), None);
}
