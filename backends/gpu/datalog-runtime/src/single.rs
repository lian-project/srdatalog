//! Diagnostic for separable recursive writers. Never read candidates until
//! the epoch has validated the entire head, including all sibling appends.
mod distinct;

use gpu_relational_runtime::{CandidateArena, CandidateBatch, Result, Word};
use std::{
    cell::Cell,
    collections::BTreeSet,
    time::{Duration, Instant},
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

    pub fn writer(&mut self, hole: usize, round: usize, live: bool) -> Option<Writer> {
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

pub struct Writer {
    hole: usize,
    round: usize,
    output: Cell<Option<Output>>,
}

enum Output {
    Interval(usize, usize, Duration),
    Detached(CandidateBatch),
}

pub struct Timer<'a> {
    writer: &'a Writer,
    first: Option<usize>,
    start: Instant,
}

impl Writer {
    pub fn start(&self, arena: &CandidateArena, grouped: bool) -> Result<Timer<'_>> {
        // A sibling can invalidate an otherwise successful attempt. Discard
        // even a detached result when the group re-enters this writer.
        self.output.take();
        let first = grouped.then(|| arena.trace_head_count()).transpose()?;
        arena.pool().context().synchronize()?;
        Ok(Timer { writer: self, first, start: Instant::now() })
    }

    /// Called once, on a validated batch. An independent writer owns its
    /// whole batch. Group members can switch between append and detached
    /// union on replay; only the final attempt determines the range.
    pub fn finish<W: Word>(&self, batch: &CandidateBatch) -> Result<()> {
        let output = self.output.take();
        let (batch, range, elapsed) = match &output {
            Some(Output::Interval(first, end, time)) => (batch, *first..*end, *time),
            Some(Output::Detached(own)) => (own, 0..own.len(), Duration::ZERO),
            None => (batch, 0..batch.len(), Duration::ZERO),
        };
        distinct::measure::<W>(self.hole, self.round, batch, range, elapsed)
    }
}

impl Timer<'_> {
    pub fn stop(self, arena: &CandidateArena, label: &str, delta: usize, detached: Option<&CandidateBatch>) -> Result<()> {
        arena.pool().context().synchronize()?;
        let seconds = self.start.elapsed().as_secs_f64();
        let round = self.writer.round;
        eprintln!("single_profile\t{label}\t{round}\t{delta}\t{seconds:.9}");
        if let Some(first) = self.first {
            let output = if let Some(batch) = detached {
                Output::Detached(batch.clone())
            } else {
                // Boundaries must be sampled before another writer appends.
                // Charge the end read to DISTINCT as in the standalone clock.
                let start = Instant::now();
                let end = arena.trace_head_count()?;
                Output::Interval(first, end, start.elapsed())
            };
            self.writer.output.set(Some(output));
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn only_the_requested_live_dispatch_consumes_a_selection() {
        let mut selected = Selection::parse("119:48 119:187 138:187").unwrap();
        assert!(selected.writer(119, 48, false).is_none());
        assert!(selected.writer(119, 48, true).is_some());
        assert!(selected.writer(119, 48, true).is_none());
        assert!(selected.writer(138, 48, true).is_none());
        assert!(selected.writer(138, 187, true).is_some());
        let error = selected.finish().unwrap_err().to_string();
        assert!(error.ends_with("{(119, 187)}"));
        for invalid in ["", "1:2 1:2", "1", "x:0", "1:2:3"] {
            assert!(Selection::parse(invalid).is_err());
        }
    }
}
