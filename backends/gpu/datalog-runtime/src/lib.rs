//! GPU execution strategies for checked Datalog programs.
//!
//! These strategies consume `gpu_relational_runtime` snapshots and return
//! results to the same publication path as ordinary Sequence evaluation.
pub mod cycle;
pub mod bitvector_closure;
pub mod output;
pub mod pointer_jumping;
pub mod union_project;
 pub mod walk;
 pub mod walk_policy;
#[cfg(feature = "single-profile")]
pub mod single;

use gpu_relational_runtime::{CandidateArena, Packing};

/// Rows to reserve for a writer that has never run. `parts` holds the rows of
/// its positive inputs, one slice per part of the body; parts share no
/// variable, so their results multiply.
///
/// A part that reads one input returns at most its rows, unless the body expands
/// values. A join has no such bound: twice its largest input is a guess. Either
/// way a launch that needs more is counted and replayed (GPU-ReservePrevious).
pub fn first_rows(parts: &[&[usize]]) -> usize {
    parts.iter().fold(1, |rows, part| {
        let largest = part.iter().copied().max().unwrap_or(0);
        rows.saturating_mul(if part.len() > 1 { largest.saturating_mul(2) } else { largest })
    })
}

/// Largest slot a candidate arena keeps for reuse; it drops a larger one at once.
const LARGEST_SLOT: usize = 1 << 30;
/// Small joins may fan out freely within the arena's own speculative budget.
const SMALLEST_SLOT: usize = 8 << 20;
/// [`return_room`] leaves an arena this much idle room for the next rounds.
const KEPT_ROOM: usize = 128 << 20;

/// Leave one idle slot of about `rows` rows in `arena`, so the next writer does
/// not start with room for nothing and launch once only to count its output.
///
/// This is advice: it changes no result, and without the memory the writer
/// starts as it did before. All `writers` that launch together hold their slots
/// until they are admitted, so they share a quarter of the free memory. One
/// slot takes at most a sixteenth of the device, as the pair index does.
pub fn first_room(arena: &mut CandidateArena, packing: &Packing, rows: usize, writers: usize)
    -> gpu_relational_runtime::Result<()>
{
    if rows == 0 { return Ok(()); }
    let row = packing.word_bits() as usize / 8;
    let mut bytes = rows.saturating_mul(row).min(LARGEST_SLOT);
    if bytes > SMALLEST_SLOT {
        arena.pool().context().bind_to_thread()?;
        let (mut free, mut total) = (0, 0);
        // SAFETY: both out-pointers are live locals.
        if unsafe { cuda_core::sys::cuMemGetInfo_v2(&mut free, &mut total) } != 0 { return Ok(()); }
        bytes = bytes.min(total / 16).min(free / 4 / writers.max(1));
    }
    // A writer without a count takes the smallest idle slot: leave no other.
    arena.release_unused();
    match arena.reserve(packing.clone(), bytes.max(SMALLEST_SLOT) / row) {
        // Device-columns reports exhaustion with this public diagnostic.
        Err(error) if error.to_string().starts_with("CQ_GPU_VRAM_EXCEEDED") => Ok(()),
        slot => slot.map(drop),
    }
}

/// Give a large guess back after its round. From then on the arena reserves by
/// the counts it has seen.
pub fn return_room(arena: &mut CandidateArena) {
    if arena.allocated_bytes() - arena.in_use_bytes() > KEPT_ROOM { arena.release_unused(); }
}

/// A group of pure writers appending to the same unpublished u32 cursor.
/// A trial can replace a projected union with its ordinary enumeration.
/// If it misses, replay the entire group once with normal operator selection.
#[derive(Default)]
pub struct HeadAttempt {
    speculative: bool,
    replay: bool,
}

impl HeadAttempt {
    fn try_append(&mut self, capacity: usize, bound: u64, crossover: u64) -> bool {
        if self.replay || bound > u64::from(u32::MAX) || capacity as u64 >= crossover {
            return false;
        }
        self.speculative = true;
        true
    }

    /// None publishes exactly `rows`. On overflow the low cursor word is
    /// invalid. Never size an allocation from that word, or from a large
    /// speculative bag which a grouped union may not need at all.
    pub fn retry_rows(&mut self, rows: usize, failed: bool, capacity: usize, floor: usize)
        -> gpu_relational_runtime::Result<Option<usize>>
    {
        if !failed && rows <= capacity { return Ok(None); }
        let trial = std::mem::take(&mut self.speculative);
        self.replay = true;
        if failed && !trial {
            return Err("Sequence device count or fold overflow".into());
        }
        let reserve = if trial { 0 } else { rows };
        Ok(Some(reserve.max(floor)))
    }
}

#[cfg(test)]
mod tests {
    use super::{HeadAttempt, first_rows};

    #[test]
    fn a_first_launch_reserves_a_bound_or_twice_the_largest_input() {
        assert_eq!(first_rows(&[&[7]]), 7); // a projection adds no row
        assert_eq!(first_rows(&[&[7, 100]]), 200);
        assert_eq!(first_rows(&[&[7], &[100]]), 700); // a product
        assert_eq!(first_rows(&[&[3], &[7, 100]]), 600);
        assert_eq!(first_rows(&[&[7], &[0]]), 0);
        assert_eq!(first_rows(&[]), 1); // a fact
        assert_eq!(first_rows(&[&[usize::MAX], &[2, 3]]), usize::MAX);
    }

    #[test]
    fn cumulative_overflow_discards_the_trial_but_never_accepts_a_wrapped_count() {
        let mut group = HeadAttempt::default();
        for _ in 0..2 {
            assert!(group.try_append(10, 1 << 31, 2_000_000));
        }
        assert_eq!(group.retry_rows(0, true, 10, 0).unwrap(), Some(0));
        assert!(!group.try_append(10, 1 << 31, 2_000_000));
        assert!(group.retry_rows(0, true, 10, 0).is_err());
    }

    #[test]
    fn a_short_trial_never_allocates_the_raw_product() {
        let mut group = HeadAttempt::default();
        assert!(!group.try_append(10, 1 << 32, 2_000_000));
        assert!(group.try_append(10, 1 << 31, 2_000_000));
        assert_eq!(group.retry_rows(1 << 31, false, 10, 128).unwrap(), Some(128));
        assert!(!group.try_append(128, 1 << 31, 2_000_000));
        assert_eq!(group.retry_rows(1000, false, 128, 128).unwrap(), Some(1000));
        assert_eq!(group.retry_rows(1000, false, 1000, 128).unwrap(), None);
    }
}
