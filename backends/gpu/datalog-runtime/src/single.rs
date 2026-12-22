//! Time a separable writer before its siblings run. Only publish the
//! measurement from the attempt that passes whole-head validation.
mod distinct;

use gpu_relational_runtime::{CandidateArena, CandidateBatch, Packing, Result, Word};
use std::{
    cell::Cell,
    collections::BTreeSet,
    time::Instant,
};

pub struct Selection(BTreeSet<(usize, usize)>);

impl Selection {
    pub fn from_env() -> Result<Self> {
        Self::parse(&std::env::var("SINGLE_ROUNDS")?)
    }

    fn parse(text: &str) -> Result<Self> {
        let mut pending = BTreeSet::new();
        for pair in text.split_whitespace() {
            let (hole, round) = pair.split_once(':').ok_or("expected SINGLE_ROUNDS='hole:round ...'")?;
            if !pending.insert((hole.parse()?, round.parse()?)) {
                return Err(format!("duplicate SINGLE_ROUNDS entry {pair}").into());
            }
        }
        if pending.is_empty() {
            return Err("empty SINGLE_ROUNDS".into());
        }
        Ok(Self(pending))
    }

    pub fn writer<W: Word>(&mut self, hole: usize, round: usize, live: bool) -> Option<Writer<W>> {
        (live && self.0.remove(&(hole, round))).then(|| Writer {
            hole,
            round,
            output: Cell::new(None),
        })
    }

    pub fn finish(self) -> Result<()> {
        if !self.0.is_empty() {
            return Err(format!("no independent recursive dispatch for hole/round {:?}", self.0).into());
        }
        Ok(())
    }
}

pub struct Writer<W> {
    hole: usize,
    round: usize,
    output: Cell<Option<distinct::Measurement<W>>>,
}

pub struct Timer<'a, W> {
    writer: &'a Writer<W>,
    first: Option<usize>,
    start: Instant,
}

impl<W: Word> Writer<W> {
    pub fn start(&self, arena: &CandidateArena, grouped: bool) -> Result<Timer<'_, W>> {
        // A sibling can invalidate an otherwise successful attempt. Discard
        // even a detached result when the group re-enters this writer.
        self.output.take();
        let first = grouped.then(|| arena.trace_head_count()).transpose()?;
        arena.pool().context().synchronize()?;
        Ok(Timer { writer: self, first, start: Instant::now() })
    }

    pub fn finish_head(&self, batch: &CandidateBatch) -> Result<()> {
        self.output.take().ok_or("missing validated writer measurement")?
            .report(self.hole, self.round, batch.packing())
    }

    pub fn finish(&self, batch: &CandidateBatch) -> Result<()> {
        distinct::batch::<W>(batch)?.report(self.hole, self.round, batch.packing())
    }
}

impl<W: Word> Timer<'_, W> {
    pub fn stop(&self, arena: &CandidateArena, label: &str, delta: usize) -> Result<()> {
        arena.pool().context().synchronize()?;
        let seconds = self.start.elapsed().as_secs_f64();
        let round = self.writer.round;
        eprintln!("single_profile\t{label}\t{round}\t{delta}\t{seconds:.9}");
        Ok(())
    }

    /// # Safety
    /// On the same head attempt as `start`, all dispatched writers must
    /// initialize every in-capacity reservation or set the sticky failure
    /// word. No other writer may run until this call returns.
    pub unsafe fn measure_head(self, arena: &CandidateArena, packing: &Packing, detached: Option<&CandidateBatch>) -> Result<()> {
        let first = self.first.ok_or("missing writer start cursor")?;
        let output = if let Some(batch) = detached {
            Some(distinct::batch(batch)?)
        } else {
            // SAFETY: the generated head writers satisfy the prefix contract.
            unsafe { distinct::head(arena, packing, first)? }
        };
        self.writer.output.set(output);
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn only_the_requested_live_dispatch_consumes_a_selection() {
        let mut selected = Selection::parse("119:48 119:187 138:187").unwrap();
        assert!(selected.writer::<u64>(119, 48, false).is_none());
        assert!(selected.writer::<u64>(119, 48, true).is_some());
        assert!(selected.writer::<u64>(119, 48, true).is_none());
        assert!(selected.writer::<u64>(138, 48, true).is_none());
        assert!(selected.writer::<u64>(138, 187, true).is_some());
        let error = selected.finish().unwrap_err().to_string();
        assert!(error.ends_with("{(119, 187)}"));
        for invalid in ["", "1:2 1:2", "1", "x:0", "1:2:3"] {
            assert!(Selection::parse(invalid).is_err());
        }
    }
}
