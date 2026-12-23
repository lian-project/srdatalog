//! `StagedDemand.agreement`: one projection per reached predicate. Discovery
//! is not a certificate: the ordinary round, insertion and reader checks
//! still decide which proposals survive and generate all equations.
use super::{Arm, Program};
use cq_dependencies::closure;

fn reads(arms: &[Arm]) -> impl Iterator<Item = usize> {
    arms.iter().flat_map(|arm| arm.body.iter().map(|(r, _)| *r))
}

pub(super) fn projections(source: &Program, rules: &[Vec<Arm>], query: &[Arm]) -> Vec<Arm> {
    // StagedDemand.reached_spec: even a presence-only guard activates its
    // producers. Ignore unrelated rules, including their equality tests.
    let mut pending = reads(query).collect();
    let reached = closure(rules.len(), &mut pending, |i| reads(&rules[i]));

    // Give only reached columns dense IDs. Projection order is independent
    // of discovery order; an empty range is still a predicate, not absence.
    let mut width = 0;
    let mut offsets = Vec::with_capacity(rules.len());
    for (r, &active) in reached.iter().enumerate() {
        offsets.push(width);
        if active {
            width += source.declarations[r].arity();
        }
    }
    let mut bindings = vec![Vec::new(); width];
    let mut first = Vec::new();
    let mut visit = |owner: Option<usize>, arm: &Arm| {
        first.clear();
        first.resize(arm.variables, None);
        for (r, args) in &arm.body {
            let start = offsets[*r];
            for (i, &x) in args.iter().enumerate() {
                let slot = start + i;
                if let Some(previous) = first[x] {
                    pending.push(previous);
                    pending.push(slot);
                } else {
                    first[x] = Some(slot);
                }
            }
        }
        // BindingEdges.split_needs: the first binding suffices because
        // every other occurrence is already a root of the column closure.
        for (i, &x) in arm.output.iter().enumerate() {
            let binding = first[x].expect("resolved heads are bound");
            if let Some(r) = owner {
                bindings[offsets[r] + i].push(binding);
            } else {
                pending.push(binding);
            }
        }
    };
    for arm in query {
        visit(None, arm);
    }
    for (r, arms) in rules.iter().enumerate() {
        if reached[r] {
            for arm in arms {
                visit(Some(r), arm);
            }
        }
    }
    let live = closure(width, &mut pending, |i| bindings[i].iter().copied());
    let mut stored = Vec::new();
    for (r, active) in reached.into_iter().enumerate() {
        if !active {
            continue;
        }
        let variables = source.declarations[r].arity();
        let output = (0..variables).filter(|&i| live[offsets[r] + i]).collect();
        stored.push(Arm {
            rule: stored.len(),
            body: vec![(r, (0..variables).collect())],
            output,
            variables,
        });
    }
    stored
}
