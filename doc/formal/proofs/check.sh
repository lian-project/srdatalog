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

prove routes Routes Diagonal.v PointerJumping.v Schedule.v Policy.v
prove calculus Calculus SegmentCover.v
prove calculus Calculus Language.v Equations.v Interpretation.v Alternatives.v Strategy.v Translation.v \
    Logical.v Indexed.v SemiJoin.v Resources.v Iteration.v Positive.v FiniteClosure.v Propagation.v HornClosure.v \
    Determinacy.v Elimination.v Unfolding.v Substitution.v ProjectionFold.v ProjectionRules.v ViewExtension.v Stratified.v Unrolling.v SignedRules.v \
    Owned.v RecursivePlan.v ClosureExample.v ForkJoin.v Materialization.v ViewProjection.v \
    Provenance.v DerivativeViews.v PositiveRewriting.v Catalogue.v ViewSelection.v \
    CanonicalViews.v RelationalRewriting.v BatchRewriting.v RelationalSelection.v \
    RecursiveViews.v ConjunctiveRound.v RecursiveSelection.v CanonicalEvaluation.v ProjectionMaintenance.v FactoredRound.v MaintenanceClosure.v \
    Partition.v Factorization.v MaterializationPlan.v LiveCounts.v LiveColumns.v WitnessObservation.v \
    Publication.v Layouts.v PhysicalExample.v \
    Pipeline.v Decision.v Realization.v Reschedule.v CompilerExample.v Symbolic.v Parameters.v Contracts.v \
    Elaboration.v ValueTerms.v Graph.v Scoped.v Linker.v Prefix.v Outcomes.v Requests.v Planning.v ScheduleExample.v \
    Optimization.v ProviderV1.v Cursor.v Neighbors.v Eligibility.v BoundedSelection.v LayoutReplay.v LookupDemand.v \
    PrefixProjection.v PrefixSeparation.v LayoutObservation.v SelectiveViews.v \
    Deduction.v PlanSearch.v PlanSearchExample.v FiniteMemo.v DynamicProgramming.v \
    PlanComplexity.v DynamicProgrammingExample.v Residual.v AtomOrder.v SupportReduction.v OrderExample.v \
    Shared.v SharedOrder.v Descending.v PartialReads.v PartialExample.v Memoized.v PartialMemo.v \
    EstimateOrder.v Budget.v VariableOrder.v PhysicalCost.v VariableEnumeration.v Lowering.v Replay.v OrderPolicy.v ValuationPolicy.v \
    GroupMemo.v RepresentationSearch.v MaintenanceBehavior.v ColumnDemand.v \
    DependencyClosure.v BindingEdges.v StagedDemand.v ColumnSimulation.v \
    HornReplay.v HornCounters.v HornSchedule.v HornAgenda.v HornTrace.v HornEvaluation.v OccurrenceTransport.v \
    Preparation.v ProductionMemo.v \
    ObservationDemand.v ShardProjection.v WorkDominance.v Pruning.v
