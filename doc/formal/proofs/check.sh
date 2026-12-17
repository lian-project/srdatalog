#!/usr/bin/env bash
# Compile every proof in dependency order. Each `Print Assumptions` in a file
# must report a closed result: no axiom, no admitted lemma.
set -euo pipefail
cd "$(dirname "$0")"
COQC=${COQC:-coqc}

prove() {
    local dir=$1 prefix=$2 file out expected closed
    local -a deps=()
    if [[ "$dir" == calculus ]]; then deps=(-Q ../routes Routes); fi
    shift 2
    for file in "$@"; do
        out=$(cd "$dir" && "$COQC" "${deps[@]}" -Q . "$prefix" "$file")
        expected=$(grep -c '^Print Assumptions' "$dir/$file" || true)
        closed=$(grep -c 'Closed under the global context' <<<"$out" || true)
        if [ "$closed" -ne "$expected" ]; then
            printf '%s/%s: %s of %s results closed\n%s\n' "$dir" "$file" "$closed" "$expected" "$out" >&2
            return 1
        fi
        if [ "$expected" -ne 0 ]; then
            echo "$dir/$file: $closed results closed"
        fi
    done
}

prove routes Routes Diagonal.v Schedule.v Policy.v
prove calculus Calculus Language.v Equations.v Interpretation.v Alternatives.v Strategy.v Translation.v \
    Logical.v Indexed.v SemiJoin.v Resources.v Iteration.v Positive.v Owned.v RecursivePlan.v ClosureExample.v \
    ForkJoin.v Materialization.v Partition.v Publication.v Layouts.v PhysicalExample.v \
    Pipeline.v Decision.v Realization.v Reschedule.v CompilerExample.v Symbolic.v Parameters.v Contracts.v \
    Elaboration.v Graph.v Scoped.v Linker.v Outcomes.v ScheduleExample.v
