//! Per-receiver policy shared with the offline GPU planner. Horizons are
//! additional hops, never a replacement for normal one-hop propagation.

/// Row slots, including the initial frontier, in one speculative batch.
pub const MAX_ROWS: usize = 1 << 20;
const MAX_HOPS: usize = 256;
const MAX_FRONTIER: usize = 1 << 14;
const WARMUP: usize = 4;
pub const MIN_HOPS: usize = 4;

#[derive(Default)]
pub struct Policy {
    round: Option<usize>,
    previous: usize,
    streak: usize,
    requested: usize,
    overlap: usize,
    cooldown: usize,
    failures: u8,
    last_success: Option<(usize, usize)>,
}

impl Policy {
    /// Replay only what a measured delta history records. This is an upper
    /// limit: candidate pressure, edge availability and yield are live inputs.
    pub fn frontier(&mut self, round: usize, fresh: usize) -> usize {
        let contiguous = self.round.is_some_and(|last| last.checked_add(1) == Some(round));
        let expanding = fresh.saturating_sub(self.previous) > self.previous / 2;
        self.round = Some(round);
        self.previous = fresh;
        if !contiguous || expanding {
            self.streak = 0;
            self.overlap = 0;
        }
        if fresh == 0 || fresh > MAX_FRONTIER || self.cooldown != 0 {
            self.cooldown = self.cooldown.saturating_sub(1);
            self.streak = 0;
            return 0;
        }
        // Double the initial eight-hop trial only while the frontier stays
        // narrow. Wider trials run into the same fixed row-slot budget sooner.
        self.streak = (self.streak + 1).min(WARMUP + 5);
        if self.streak < WARMUP { return 0; }
        let horizon = 8 << (self.streak - WARMUP);
        horizon.min(MAX_HOPS).min(MAX_ROWS / fresh - 1)
    }

    /// Parallel distance probes use a single warp, not a serial edge walk.
    /// Limit both the scratch allocation and the burst delivered to other
    /// rules. Wider fronts already have independent work.
    pub fn prefix(&mut self, round: usize, fresh: usize) -> usize {
        let width = if fresh > 128 { 0 } else { fresh };
        self.requested = self.frontier(round, width).min(32);
        self.requested
    }

    // A joined walk runs serially per seed and is not limited to a warp.
    // A successful batch can itself cause a width jump next round. Keep
    // the ordinary eligibility test, but remember recent useful distances
    // across a short interruption instead of restarting every trial at 8.
    pub fn joined(&mut self, round: usize, fresh: usize) -> usize {
        const MAX_JOINED_HOPS: usize = 128;
        let trial = self.prefix(round, fresh);
        if trial == 0 { return 0; }
        if let Some((last, hops)) = self.last_success {
            if round > last && round - last <= 2 * WARMUP {
                self.requested = trial.max(hops * 2).min(MAX_JOINED_HOPS).min(MAX_ROWS / fresh - 1);
            }
        }
        self.requested
    }

    /// `fresh` is the admitted normal output, `candidates` its size before
    /// subtraction. In the next round ordinary writers can rediscover the
    /// intermediate rows of the last walk. Discount that overlap once, not
    /// arbitrary duplicate pressure or fan-out from the other writers.
    pub fn budget(&mut self, round: usize, fresh: usize, candidates: usize, edges: usize) -> usize {
        let horizon = self.frontier(round, fresh);
        let work = candidates.saturating_sub(std::mem::take(&mut self.overlap)).max(fresh);
        self.requested = 0;
        if horizon == 0 { return 0; }
        if work > 4 * fresh || edges < MIN_HOPS {
            self.streak = 0;
            return 0;
        }
        let hops = (horizon * fresh / work).min(edges);
        if hops >= MIN_HOPS { self.requested = hops; }
        self.requested
    }

    /// Only rows surviving canonicalization and subtraction count as useful.
    /// A single lucky extra row must not sustain repeated long failed walks.
    pub fn feedback(&mut self, fresh: usize, extra: usize) {
        self.overlap = extra;
        if extra < fresh * (self.requested / 4).max(2) {
            self.last_success = None;
            self.streak = 0;
            self.cooldown = 4 << self.failures;
            self.failures = (self.failures + 1).min(4);
        } else {
            self.failures = 0;
            self.last_success = self.round.map(|r| (r, self.requested));
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn joined_distance_survives_width_changes_but_not_a_dry_spell() {
        for joined in [false, true] {
            let probe = |p: &mut Policy, r, n| {
                if joined { p.joined(r, n) } else { p.prefix(r, n) }
            };
            let mut p = Policy::default();
            for i in 1..=6 {
                let mut budget = 0;
                for j in 0..4 {
                    let width = [8, 4, 3, 4][j];
                    budget = probe(&mut p, 4 * i - 3 + j, width);
                    if j < 3 { assert_eq!(budget, 0); }
                }
                assert_eq!(budget, if joined { (4 << i).min(128) } else { 8 });
                p.feedback(4, 2 * budget);
            }
            for r in 40..=42 { assert_eq!(probe(&mut p, r, 1), 0); }
            assert_eq!(probe(&mut p, 43, 1), 8);
            p.feedback(1, 0);
            for r in 44..=50 { assert_eq!(probe(&mut p, r, 1), 0); }
            assert_eq!(probe(&mut p, 51, 1), 8);
        }
    }

    #[test]
    fn narrow_chain_survives_ordinary_rediscovery_and_caps_scratch() {
        for width in [1, 64, 4096, MAX_FRONTIER] {
            let mut p = Policy::default();
            let mut extra = 0;
            for round in 1..=12 {
                let hops = p.budget(round, width, width + extra, usize::MAX);
                assert_eq!(hops == 0, round < WARMUP);
                assert!(hops <= MAX_HOPS && width * (1 + hops) <= MAX_ROWS);
                extra = width * hops;
                if hops != 0 { p.feedback(width, extra); }
            }
            assert_eq!(extra / width, MAX_HOPS.min(MAX_ROWS / width - 1));
        }
    }

    #[test]
    fn gaps_expansion_duplicates_and_wide_frontiers_do_not_build_momentum() {
        let mut p = Policy::default();
        for r in 1..=12 {
            let n = 1 << r;
            assert_eq!(p.budget(r, n, n, 1000), 0);
        }
        for r in 13..=24 { assert_eq!(p.budget(r, 1, usize::MAX, 1000), 0); }
        for r in 25..=36 { assert_eq!(p.budget(r, usize::MAX, usize::MAX, usize::MAX), 0); }
        for r in 37..=39 { assert_eq!(p.budget(r, 1, 1, 1000), 0); }
        assert_eq!(p.budget(41, 1, 1, 1000), 0);
        assert_eq!(p.budget(42, 0, 0, 0), 0);
    }

    #[test]
    fn prefix_stops_at_a_warp_and_backs_off_on_gaps_or_poor_yield() {
        let mut p = Policy::default();
        for r in 1..=12 {
            let h = p.prefix(r, 2);
            assert!(h <= 32);
            if h > 0 { p.feedback(2, 2 * h); }
        }
        assert_eq!(p.prefix(13, 2), 32);
        p.feedback(2, 0);
        assert_eq!(p.prefix(14, 2), 0);
        for r in 15..=25 { assert_eq!(p.prefix(r, 129), 0); }
        assert_eq!(p.prefix(26, 2), 0);
        assert_eq!(p.prefix(28, 2), 0);
    }

    #[test]
    fn duplicate_pressure_and_live_edge_count_reduce_the_trial() {
        let trial = |candidates, edges| {
            let mut p = Policy::default();
            (1..=WARMUP).map(|r| p.budget(r, 8, candidates, edges)).last().unwrap()
        };
        let clean = trial(8, 100);
        assert!(clean > trial(16, 100));
        assert_eq!(trial(8, 5), 5);
        assert_eq!(trial(8, 0), 0);
    }

    #[test]
    fn unproductive_walks_back_off_and_eventually_probe_again() {
        let mut p = Policy::default();
        let mut round = 0;
        let mut next = |extra| {
            for elapsed in 1..=100 {
                round += 1;
                if p.budget(round, 1, 1, 1000) != 0 {
                    p.feedback(1, extra);
                    return elapsed;
                }
            }
            panic!("policy stopped probing");
        };
        let first = next(0);
        let second = next(1);
        let third = next(8);
        assert!(first < second && second < third);
        assert_eq!(next(8), 1);
    }
}
