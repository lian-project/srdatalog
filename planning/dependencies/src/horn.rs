//! Finite Horn implications with a deterministic firing order. Multiple
//! conclusions abbreviate one implication per conclusion. A rule with no
//! conclusions is still observable in the trace (e.g. a readiness check).
use std::cmp::Reverse;
use std::collections::BinaryHeap;

#[derive(Debug)]
pub struct Rule {
    pub premises: Vec<usize>,
    pub conclusions: Vec<usize>,
}

#[derive(Debug, PartialEq, Eq)]
pub struct Saturation {
    pub known: Vec<bool>,
    /// Rule positions, in firing order. A rule fires at most once, even
    /// if all its conclusions were already known.
    pub trace: Vec<usize>,
}

#[derive(Debug, PartialEq, Eq)]
pub struct Blocked {
    pub rule: usize,
    /// First missing premise in the rule's written order.
    pub premise: usize,
}

struct Agenda {
    known: Vec<bool>,
    subscribers: Vec<Vec<usize>>,
    missing: Vec<usize>,
    ready: BinaryHeap<Reverse<usize>>,
}

impl Agenda {
    fn learn(&mut self, fact: usize) {
        if self.known[fact] {
            return;
        }
        self.known[fact] = true;
        // HornCounters: one subscription per premise occurrence, including
        // duplicates, but only the first insertion of a fact pays them off.
        for &id in &self.subscribers[fact] {
            self.missing[id] -= 1;
            if self.missing[id] == 0 {
                self.ready.push(Reverse(id));
            }
        }
    }
}

/// Compute the least extension of `seed` when `drivers` is empty. Ungrounded
/// cycles stay dormant. With drivers, withhold those rules from automatic
/// firing and interleave them in the supplied order: saturate before each
/// driver and once after the last. Never skip a blocked driver. Among ready
/// automatic rules always take the lowest original position, even when a
/// newly enabled rule precedes one already waiting.
///
/// Facts must be in `0..size`. Drivers must be distinct indices into `rules`.
/// Each premise occurrence is visited at most once after indexing; only
/// ready rules enter the priority queue. For unary reachability without a
/// firing trace, use [`crate::closure`] instead.
pub fn saturate(
    size: usize,
    rules: &[Rule],
    seed: &[usize],
    drivers: &[usize],
) -> Result<Saturation, Blocked> {
    let mut agenda = Agenda {
        known: vec![false; size],
        subscribers: vec![Vec::new(); size],
        missing: vec![0; rules.len()],
        ready: BinaryHeap::new(),
    };
    // Drivers have no subscriptions. Their inputs are checked exactly once
    // at their boundary; the marker is outside the range of Vec lengths.
    for &id in drivers {
        assert_ne!(agenda.missing[id], usize::MAX, "duplicate driver");
        agenda.missing[id] = usize::MAX;
    }
    for (id, rule) in rules.iter().enumerate() {
        if agenda.missing[id] == usize::MAX {
            continue;
        }
        agenda.missing[id] = rule.premises.len();
        if rule.premises.is_empty() {
            agenda.ready.push(Reverse(id));
        }
        for &fact in &rule.premises {
            agenda.subscribers[fact].push(id);
        }
    }
    for &fact in seed {
        agenda.learn(fact);
    }
    let mut trace = Vec::with_capacity(rules.len());
    let mut drivers = drivers.iter();
    loop {
        let id = if let Some(Reverse(id)) = agenda.ready.pop() {
            id
        } else if let Some(&id) = drivers.next() {
            if let Some(&premise) = rules[id].premises.iter().find(|&&x| !agenda.known[x]) {
                return Err(Blocked { rule: id, premise });
            }
            id
        } else {
            break;
        };
        trace.push(id);
        for &fact in &rules[id].conclusions {
            agenda.learn(fact);
        }
    }
    Ok(Saturation { known: agenda.known, trace })
}
