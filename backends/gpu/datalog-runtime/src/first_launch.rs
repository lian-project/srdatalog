//! Room for writers that have no count yet (`first_launch { inputs }` in the
//! device storage record). Without it a first launch has whatever idle slot its
//! arena still holds, often none: then it only counts its output and runs again.
//!
//! Room is advice. It changes no result, and a writer that needs more is
//! counted and replayed against its unchanged inputs (GPU-ReservePrevious).
use gpu_relational_runtime::{CandidateArena, Packing, Pool, Result};
use std::sync::Arc;

/// Rows a body can return, from the rows of its positive reads. Each part of
/// the body lists the reads that can add rows (DL-Fanout); parts share no
/// variable, so their results multiply.
///
/// One such read bounds its part. Two or more give no bound: twice the largest
/// is a guess.
pub fn rows(parts: &[&[usize]]) -> usize {
    parts.iter().fold(1, |rows, part| {
        let largest = part.iter().copied().max().unwrap_or(0);
        rows.saturating_mul(if part.len() > 1 { largest.saturating_mul(2) } else { largest })
    })
}

/// The arena's `RETAINED_SLOT_BYTES`: it drops a larger slot at once.
const LARGEST_SLOT: usize = 1 << 30;
/// The arena's `SPECULATIVE_SLOT_BYTES`: what it spends on a guess anyway.
const SMALLEST_SLOT: usize = 8 << 20;
/// Room that all arenas of a stratum keep together for later rounds: that of
/// sixteen small writers. Large room is returned, so it is not left idle.
const KEPT_ROOM: usize = 16 * SMALLEST_SLOT;

/// Bytes for one writer that wants `bytes`. All `writers` that launch together
/// hold their slots until they are admitted, so they share a quarter of the
/// free memory. One slot takes at most a sixteenth of the device. The pair
/// index uses the same two limits.
fn share(bytes: usize, free: usize, total: usize, writers: usize) -> usize {
    bytes.min(LARGEST_SLOT).min(total / 16).min(free / 4 / writers.max(1)).max(SMALLEST_SLOT)
}

/// Memory a large slot can get, and all device memory: what the driver reports
/// free, with the blocks its pool keeps mapped after a free. Small blocks come
/// from pools of their own, whose idle bytes cannot serve a large slot.
/// `None` if the driver does not say.
fn memory(pool: &Arc<Pool>) -> Result<Option<(usize, usize)>> {
    use cuda_core::sys;
    pool.context().bind_to_thread()?;
    let (mut free, mut total) = (0, 0);
    let mut driver = std::mem::MaybeUninit::uninit();
    let (mut reserved, mut used) = (0u64, 0u64);
    // SAFETY: every out-pointer is a live local of the type the call writes,
    // and the pool handle is read only after the driver has set it.
    let known = unsafe {
        sys::cuMemGetInfo_v2(&mut free, &mut total) == 0
            && sys::cuDeviceGetDefaultMemPool(driver.as_mut_ptr(), pool.context().cu_device()) == 0
            && sys::cuMemPoolGetAttribute(driver.assume_init(),
                sys::CUmemPool_attribute_enum_CU_MEMPOOL_ATTR_RESERVED_MEM_CURRENT, (&mut reserved as *mut u64).cast()) == 0
            && sys::cuMemPoolGetAttribute(driver.assume_init(),
                sys::CUmemPool_attribute_enum_CU_MEMPOOL_ATTR_USED_MEM_CURRENT, (&mut used as *mut u64).cast()) == 0
    };
    Ok(known.then(|| ((free + reserved.saturating_sub(used) as usize).min(total), total)))
}

/// Leave one idle slot for about `rows` rows in `arena`, and return its bytes.
/// The next lease that asks for no more takes all of it. Without the memory
/// the arena gets none and the writer starts as it would have.
pub fn reserve(arena: &mut CandidateArena, packing: &Packing, rows: usize, writers: usize, label: &str) -> Result<usize> {
    let row = packing.word_bits() as usize / 8;
    let wanted = rows.saturating_mul(row);
    let bytes = if rows == 0 {
        0
    } else if wanted <= SMALLEST_SLOT {
        SMALLEST_SLOT
    } else {
        memory(arena.pool())?.map_or(0, |(free, total)| share(wanted, free, total, writers))
    };
    let mut given = 0;
    if bytes != 0 {
        // An arena serves a lease from its smallest idle slot that fits, and a
        // writer without a count asks for nothing. So this slot must be the
        // only idle one. MiniLinq has no call that names the writer; the tests
        // in tests/first_launch.rs hold it to this behaviour.
        arena.release_unused();
        given = match arena.reserve(packing.clone(), bytes / row) {
            Ok(_idle) => bytes / row * row,
            // Device-columns reports exhaustion with this public diagnostic.
            Err(error) if error.to_string().starts_with("CQ_GPU_VRAM_EXCEEDED") => 0,
            Err(error) => return Err(error),
        };
    }
    if gpu_relational_runtime::trace_kernels() {
        eprintln!("gpu_datalog_first_launch\twriter={label}\testimate={rows}\troom={}", given / row);
    }
    Ok(given)
}

/// The writers of one stratum and phase that have not run yet, and the room its
/// arenas got. A writer whose inputs stay empty for some rounds keeps waiting.
pub struct Waiting {
    writers: Box<[bool]>,
    rooms: Box<[usize]>,
    given: bool,
}

impl Waiting {
    pub fn new(writers: usize, arenas: usize) -> Self {
        Self { writers: vec![true; writers].into(), rooms: vec![0; arenas].into(), given: false }
    }

    /// Whether `writer` launches for the first time. True once.
    pub fn first(&mut self, writer: usize) -> bool {
        std::mem::take(&mut self.writers[writer])
    }

    /// [`reserve`] for a writer of this stratum. `index` names its arena in
    /// [`Self::settle`].
    pub fn reserve(
        &mut self, index: usize, arena: &mut CandidateArena, packing: &Packing, rows: usize, writers: usize, label: &str,
    ) -> Result<()> {
        self.rooms[index] = reserve(arena, packing, rows, writers, label)?;
        self.given = true;
        Ok(())
    }

    /// Once the writers of an epoch are admitted: if the arenas were given more
    /// than they may keep, return what is idle in them. From then on they
    /// reserve by the counts they have seen. Other arenas are left alone.
    pub fn settle(&mut self, arenas: &mut [&mut CandidateArena]) {
        if !std::mem::take(&mut self.given) || self.rooms.iter().sum::<usize>() <= KEPT_ROOM { return; }
        for (arena, room) in arenas.iter_mut().zip(&mut self.rooms) {
            if std::mem::take(room) != 0 { arena.release_unused(); }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn one_growing_read_bounds_a_part_and_parts_multiply() {
        assert_eq!(rows(&[&[7]]), 7);
        assert_eq!(rows(&[&[7, 100]]), 200);
        assert_eq!(rows(&[&[7], &[100]]), 700);
        assert_eq!(rows(&[&[3], &[7, 100]]), 600);
        assert_eq!(rows(&[&[7], &[0]]), 0);
        assert_eq!(rows(&[]), 1); // a fact
        assert_eq!(rows(&[&[usize::MAX], &[2, 3]]), usize::MAX);
    }

    #[test]
    fn a_slot_respects_the_device_and_the_writers_beside_it() {
        const G: usize = 1 << 30;
        assert_eq!(share(G / 2, 40 * G, 48 * G, 1), G / 2);
        assert_eq!(share(9 * G, 40 * G, 48 * G, 1), G, "the arena would drop more");
        assert_eq!(share(9 * G, 8 * G, 8 * G, 1), G / 2, "a sixteenth of the device");
        assert_eq!(share(9 * G, 2 * G, 48 * G, 1), G / 2, "a quarter of what is free");
        assert_eq!(share(9 * G, 2 * G, 48 * G, 4), G / 8, "shared by four writers");
        assert_eq!(share(9 * G, 0, 48 * G, 4), SMALLEST_SLOT);
    }

    #[test]
    fn a_writer_waits_until_its_first_launch() {
        let mut waiting = Waiting::new(2, 0);
        assert!(waiting.first(0) && !waiting.first(0));
        assert!(waiting.first(1), "a later round is still its first");
        assert!(!waiting.first(0) && !waiting.first(1));
    }

    #[test]
    fn blocks_the_driver_pool_keeps_count_as_free() -> Result<()> {
        const BLOCK: usize = 512 << 20;
        let pool = Pool::new(0, 0, 0)?;
        let unused = || -> Result<usize> {
            let (mut free, mut total) = (0, 0);
            // SAFETY: both out-pointers are live locals.
            assert_eq!(unsafe { cuda_core::sys::cuMemGetInfo_v2(&mut free, &mut total) }, 0);
            Ok(memory(&pool)?.expect("a known device").0 - free)
        };
        // SAFETY: the block is never read.
        let block = unsafe { gpu_relational_runtime::Buffer::<u8>::uninitialized(pool.clone(), BLOCK)? };
        let before = unused()?;
        drop(block);
        pool.stream().synchronize()?;
        assert!(unused()? >= before + BLOCK / 2, "the freed block can serve the next slot");
        Ok(())
    }
}
