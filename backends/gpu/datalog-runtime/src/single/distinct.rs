use gpu_relational_runtime::{
    Buffer, CandidateBatch, RadixDirectoryRun, RadixDirectoryRunParams, Result, Word,
};
use std::{
    fs::File,
    io::{BufWriter, Write},
    mem::size_of,
    ops::Range,
    path::PathBuf,
    time::{Duration, Instant},
};

/// Sort just this writer's validated bag, without subtracting siblings or committed rows.
pub(super) fn measure<W: Word>(
    hole: usize,
    round: usize,
    batch: &CandidateBatch,
    range: Range<usize>,
    cursor_time: Duration,
) -> Result<()> {
    let packing = batch.packing();
    // Candidate lanes are native u128 at 128 bits, not MS-first [u64; 2].
    if W::BITS != packing.word_bits() || (W::BITS == 128 && W::MS_FIRST) {
        return Err("distinct word does not match native candidate packing".into());
    }
    if range.start > range.end || range.end > batch.len() {
        return Err("distinct writer range exceeds validated candidates".into());
    }
    let rows = range.len();
    let pool = batch.pool();
    let sorter = RadixDirectoryRun::<W, u64, ()>::new(
        pool.clone(),
        RadixDirectoryRunParams {
            ratio: 2,
            radix_bits: 0,
            merge_tile_rows: 1024,
            block_threads: 256,
        },
    )?;
    pool.context().synchronize()?;
    let start = Instant::now();
    // SAFETY: the immutable batch exposes exactly its initialized native lanes.
    // The checked range therefore fits in its allocation, including the byte
    // offset. The copy initializes the entire disjoint buffer on the batch's
    // own stream before it is read.
    let input = unsafe { Buffer::<W>::uninitialized(pool.clone(), rows)? };
    if rows != 0 {
        let offset = range.start * size_of::<W>();
        unsafe {
            cuda_core::simt::memory::memcpy_dtod_async(
                input.cu_deviceptr(),
                batch.buffer().cu_deviceptr() + offset as u64,
                input.bytes(),
                pool.stream().cu_stream(),
            )?;
        }
    }
    // SAFETY: the full-width sort reads only the initialized input on that
    // same stream, with no mutable aliases through synchronization.
    let unique = unsafe { sorter.sort_unique(&input, rows)? };
    pool.context().synchronize()?;
    let seconds = (cursor_time + start.elapsed()).as_secs_f64();
    drop(input);
    eprintln!(
        "single_distinct\t{hole}\t{round}\t{rows}\t{}\t{seconds:.9}",
        unique.len()
    );

    if let Some(dir) = std::env::var_os("SINGLE_GATE_DIR") {
        let path = PathBuf::from(dir).join(format!("{hole}-{round}.u32"));
        let mut out = BufWriter::new(File::create(path)?);
        for key in unique.buffer().to_host_prefix(unique.len())? {
            // Invert the sign bias in logical field order without allocating a row.
            for field in packing.packed_fields() {
                let encoded = key.extract(field.shift, field.bits);
                let bias = i128::from(field.signed) << (field.bits - 1);
                let value = u32::try_from(i128::from(encoded) - bias)?;
                out.write_all(&value.to_le_bytes())?;
            }
        }
        out.flush()?;
    }
    Ok(())
}
