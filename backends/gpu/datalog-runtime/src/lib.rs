//! GPU execution strategies for checked Datalog programs.
//!
//! These strategies consume `gpu_relational_runtime` snapshots and return
//! results to the same publication path as ordinary Sequence evaluation.
pub mod cycle;
pub mod expansion;
pub mod bitvector_closure;
pub mod output;
pub mod pointer_jumping;
pub mod union_project;
pub mod walk;
pub mod walk_policy;
#[cfg(feature = "single-profile")]
pub mod single;

pub mod first_launch;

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
    use super::HeadAttempt;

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
