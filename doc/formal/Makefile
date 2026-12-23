.PHONY: all pdf check proofs linker clean
all: check pdf
check:
	python3 check.py
proofs:
	./proofs/check.sh
# Optional Rust/Rocq comparison, after building the calculus with `make proofs`.
.PHONY: shard-projection
shard-projection:
	@set -e; dir=$$(mktemp -d); trap 'rm -rf "$$dir"' EXIT; \
	CQ_ROCQ_SHARD_PROJECTION="$$dir/CompareShard.v" cargo test --quiet --locked -p cq-cost --test parallel_formula shard_projection -- --exact; \
	test -s "$$dir/CompareShard.v"; \
	$${COQC:-coqc} -Q proofs/routes Routes -Q proofs/calculus Calculus "$$dir/CompareShard.v"
.PHONY: horn
horn:
	@set -e; dir=$$(mktemp -d); trap 'rm -rf "$$dir"' EXIT; \
	CQ_ROCQ_HORN="$$dir/cases" cargo test --quiet --locked -p cq-datalog-seminaive --lib crossing_tests::; \
	test -s "$$dir/cases"; \
	CQ_ROCQ_OCCURRENCES="$$dir/CompareOccurrences.v" cargo test --quiet --locked -p cq-datalog-fork --test correspondence inserted_constraints_shift_physical_sites; \
	$${COQC:-coqc} -Q proofs/routes Routes -Q proofs/calculus Calculus "$$dir/CompareOccurrences.v"; \
	CQ_ROCQ_SPLIT="$$dir/CompareSplit.v" cargo test --quiet --locked -p cq-cost --test static_advice split_delta_reads_keep_one_source_owner; \
	$${COQC:-coqc} -Q proofs/routes Routes -Q proofs/calculus Calculus "$$dir/CompareSplit.v"; \
	cp proofs/ExtractHorn.v proofs/compare_horn.ml "$$dir/"; \
	base=$$PWD/proofs; cd "$$dir"; \
	$${COQC:-coqc} -Q "$$base/routes" Routes -Q "$$base/calculus" Calculus ExtractHorn.v; \
	$${OCAMLOPT:-ocamlopt} -o compare horn.mli horn.ml compare_horn.ml; \
	./compare < cases
.PHONY: optimization
optimization:
	@set -e; dir=$$(mktemp -d); trap 'rm -rf "$$dir"' EXIT; \
	CQ_ROCQ_OPTIMIZATION="$$dir/CompareOptimization.v" cargo test --quiet --locked -p cq-schedule --test contract; \
	test -s "$$dir/CompareOptimization.v"; \
	$${COQC:-coqc} -Q proofs/routes Routes -Q proofs/calculus Calculus "$$dir/CompareOptimization.v"; \
	CQ_ROCQ_GRAPH="$$dir/CompareGraph.v" cargo test --quiet --locked -p cq-schedule-graph --test private; \
	test -s "$$dir/CompareGraph.v"; \
	$${COQC:-coqc} -Q proofs/routes Routes -Q proofs/calculus Calculus "$$dir/CompareGraph.v"
.PHONY: unfolding
unfolding:
	@set -e; dir=$$(mktemp -d); trap 'rm -rf "$$dir"' EXIT; \
	CQ_ROCQ_UNFOLDING="$$dir/CompareUnfolding.v" CQ_ROCQ_SUBSTITUTION="$$dir/CompareSubstitution.v" \
	    CQ_ROCQ_CALLERS="$$dir/CompareCallers.v" \
	    cargo test --quiet --locked -p cq-datalog --test unfold; \
	for file in "$$dir/CompareSubstitution.v" "$$dir/CompareCallers.v" "$$dir/CompareUnfolding.v"; do \
	    test -s "$$file"; \
	    $${COQC:-coqc} -Q proofs/routes Routes -Q proofs/calculus Calculus "$$file"; \
	done
.PHONY: maintenance
maintenance:
	@set -e; dir=$$(mktemp -d); trap 'rm -rf "$$dir"' EXIT; \
	CQ_ROCQ_MAINTENANCE="$$dir/CompareMaintenance.v" \
	    cargo test --quiet --locked -p cq-datalog-stratify --lib fold_projection::maintenance; \
	test -s "$$dir/CompareMaintenance.v"; \
	$${COQC:-coqc} -Q proofs/routes Routes -Q proofs/calculus Calculus "$$dir/CompareMaintenance.v"; \
	CQ_ROCQ_REPRESENTATIONS="$$dir/CompareRepresentations.v" \
	    cargo test --quiet --locked -p cq-datalog-schedules --test representations; \
	test -s "$$dir/CompareRepresentations.v"; \
	$${COQC:-coqc} -Q proofs/routes Routes -Q proofs/calculus Calculus "$$dir/CompareRepresentations.v"
.PHONY: projection-fold
projection-fold:
	@set -e; dir=$$(mktemp -d); trap 'rm -rf "$$dir"' EXIT; \
	cargo test --quiet --locked -p cq-datalog --test fold_projection; \
	CQ_ROCQ_PROJECTION_FOLD="$$dir/CompareFold.v" CQ_ROCQ_PROJECTION_FAMILY="$$dir/CompareFamily.v" \
	    CQ_ROCQ_PROJECTION_FOREST="$$dir/CompareForest.v" CQ_ROCQ_CONTAINMENT="$$dir/CompareContainment.v" \
	    CQ_ROCQ_FACTOR_PAIRS="$$dir" \
	    cargo test --quiet --locked -p cq-datalog-schedules --test nested -- documented_dispatch projections_discover factor_interposed factor_after_reuse factor_within_rule; \
	export_pair() { cargo run --quiet --locked -p cq-datalog-stratify --example factor_proof -- \
	    "$$dir/$$1.before" "$$dir/$$1.after" > "$$dir/Compare$$1.v"; }; \
	pairs="Choice7 Choice3 Choice5 Choice6 Interposed Interleaved Reversed Within WithinSubset"; \
	for name in $$pairs; do export_pair "$$name"; done; \
	cat "$$dir/Within.round" >> "$$dir/CompareWithin.v"; \
	test -s "$$dir/Swapped.before" && test -s "$$dir/Swapped.after" || exit 1; \
	if export_pair Swapped 2>"$$dir/rejection"; then echo 'accepted swapped call arguments'; exit 1; fi; \
	grep -q 'did not reconstruct' "$$dir/rejection" || { cat "$$dir/rejection"; exit 1; }; \
	for name in Signed WrongProjection; do \
	    cargo run --quiet --locked -p cq-datalog-stratify --example factor_proof -- \
	        "$$dir/Signed.original" "$$dir/$$name.before" "$$dir/$$name.after" > "$$dir/Compare$$name.v"; \
	done; \
	for name in $$pairs Signed; do \
	    echo 'Check certified_program. Check certified_round.' >> "$$dir/Compare$$name.v"; \
	done; \
	if $${COQC:-coqc} -Q proofs/routes Routes -Q proofs/calculus Calculus "$$dir/CompareWrongProjection.v" >"$$dir/rejection" 2>&1; then \
	    echo 'accepted reversed intermediate projection'; exit 1; fi; \
	grep -Eq 'Unable to unify "(true|false)" with "(false|true)"' "$$dir/rejection" || { cat "$$dir/rejection"; exit 1; }; \
	for name in Fold Family Forest Containment $$pairs Signed; do \
	    file="$$dir/Compare$$name.v"; \
	    test -s "$$file"; \
	    $${COQC:-coqc} -Q proofs/routes Routes -Q proofs/calculus Calculus "$$file"; \
	done
.PHONY: propagation
propagation:
	@set -e; dir=$$(mktemp -d); trap 'rm -rf "$$dir"' EXIT; \
	CQ_ROCQ_PROPAGATION="$$dir/ComparePropagation.v" cargo test --quiet --locked -p cq-datalog-fork --test diagonal_closure; \
	test -s "$$dir/ComparePropagation.v"; \
	$${COQC:-coqc} -Q proofs/routes Routes -Q proofs/calculus Calculus "$$dir/ComparePropagation.v"
.PHONY: column-order
column-order:
	@set -e; dir=$$(mktemp -d); trap 'rm -rf "$$dir"' EXIT; \
	CQ_ROCQ_COLUMNS="$$dir/CompareColumns.v" cargo test --quiet --locked -p cq-datalog-storage --lib nested_column_orders; \
	test -s "$$dir/CompareColumns.v"; \
	$${COQC:-coqc} -Q proofs/calculus Calculus "$$dir/CompareColumns.v"
.PHONY: witnesses
witnesses:
	@set -e; dir=$$(mktemp -d); trap 'rm -rf "$$dir"' EXIT; \
	CQ_ROCQ_WITNESSES="$$dir/CompareWitnesses.v" cargo test --quiet --locked \
	    --manifest-path ../../backends/gpu/Cargo.toml -p cq-gpu-datalog-core --lib shared::tests; \
	test -s "$$dir/CompareWitnesses.v"; \
	$${COQC:-coqc} -Q proofs/routes Routes -Q proofs/calculus Calculus "$$dir/CompareWitnesses.v"
.PHONY: layout-replay
layout-replay:
	@set -e; dir=$$(mktemp -d); trap 'rm -rf "$$dir"' EXIT; \
	CQ_ROCQ_LAYOUT_REPLAY="$$dir/CompareLayouts.v" cargo test --quiet --locked -p cq-datalog-partition --test sharded layout_replay; \
	test -s "$$dir/CompareLayouts.v"; \
	$${COQC:-coqc} -Q proofs/routes Routes -Q proofs/calculus Calculus "$$dir/CompareLayouts.v"
.PHONY: selective-views
selective-views:
	@set -e; dir=$$(mktemp -d); trap 'rm -rf "$$dir"' EXIT; \
	CQ_ROCQ_VIEWS="$$dir/CompareViews.v" cargo test --quiet --locked -p cq-datalog-specialize --test specialize filter_assignment_correspondence; \
	test -s "$$dir/CompareViews.v"; \
	$${COQC:-coqc} -Q proofs/routes Routes -Q proofs/calculus Calculus "$$dir/CompareViews.v"
.PHONY: prefix
prefix:
	@set -e; dir=$$(mktemp -d); trap 'rm -rf "$$dir"' EXIT; \
	CQ_ROCQ_PREFIX="$$dir/ComparePrefix.v" cargo test --quiet --locked -p cq-stage-schedule --test packages; \
	test -s "$$dir/ComparePrefix.v"; \
	$${COQC:-coqc} -Q proofs/routes Routes -Q proofs/calculus Calculus "$$dir/ComparePrefix.v"
.PHONY: pruning
pruning:
	@set -e; dir=$$(mktemp -d); trap 'rm -rf "$$dir"' EXIT; \
	CQ_ROCQ_PRUNING="$$dir/ComparePruning.v" cargo test --quiet --locked -p cq-schedule --test pruning; \
	test -s "$$dir/ComparePruning.v"; \
	$${COQC:-coqc} -Q proofs/routes Routes -Q proofs/calculus Calculus "$$dir/ComparePruning.v"
.PHONY: neighbors
neighbors:
	@set -e; dir=$$(mktemp -d); trap 'rm -rf "$$dir"' EXIT; \
	CQ_ROCQ_NEIGHBORS="$$dir/CompareNeighbors.v" cargo test --quiet --locked -p cq-schedule-graph --test representation; \
	test -s "$$dir/CompareNeighbors.v"; \
	$${COQC:-coqc} -Q proofs/routes Routes -Q proofs/calculus Calculus "$$dir/CompareNeighbors.v"
.PHONY: provider
provider:
	@set -e; dir=$$(mktemp -d); trap 'rm -rf "$$dir"' EXIT; \
	CQ_ROCQ_CURSOR="$$dir/CompareCursor.v" cargo test --quiet --locked -p cq-cost --no-default-features --features providers --test providers provider::; \
	test -s "$$dir/CompareCursor.v"; \
	$${COQC:-coqc} -Q proofs/routes Routes -Q proofs/calculus Calculus "$$dir/CompareCursor.v"
.PHONY: new-provider
new-provider:
	@set -e; dir=$$(mktemp -d); trap 'rm -rf "$$dir"' EXIT; \
	cargo run --quiet --locked -p cq-datalog-schedules --bin cq-compile -- \
	    new-provider batch-example --out "$$dir/example"; \
	mkdir "$$dir/example/tests"; \
	cp ../../planning/schedule-graph/tests/representation.rs "$$dir/example/tests/"; \
	cd "$$dir/example"; \
	cargo test --quiet --test representation; \
	cargo run --quiet -- 7; cargo run --quiet -- 7 single; \
	$(MAKE) proofs
linker: orders optimization propagation unfolding projection-fold column-order layout-replay selective-views prefix provider new-provider neighbors pruning horn shard-projection
	@set -e; dir=$$(mktemp -d); trap 'rm -rf "$$dir"' EXIT; \
	cargo run --quiet --locked -p cq-datalog-schedules --example linker_correspondence > "$$dir/Compare.v"; \
	$${COQC:-coqc} -Q proofs/routes Routes -Q proofs/calculus Calculus "$$dir/Compare.v"; \
	CQ_ROCQ_REQUESTS="$$dir/CompareRequests.v" cargo test --quiet --locked -p cq-cost --test static_advice requests::; \
	test -s "$$dir/CompareRequests.v"; \
	$${COQC:-coqc} -Q proofs/routes Routes -Q proofs/calculus Calculus "$$dir/CompareRequests.v"; \
	CQ_ROCQ_PLANNING="$$dir/ComparePlanning.v" cargo test --quiet --locked -p cq-schedule --test policy; \
	test -s "$$dir/ComparePlanning.v"; \
	$${COQC:-coqc} -Q proofs/routes Routes -Q proofs/calculus Calculus "$$dir/ComparePlanning.v"
.PHONY: orders shared partial variables valuation
# Explicit sibling comparison, independent of the Cargo Git pin.
MINI_LINQ ?= ../../../mini-linq
variables:
	@set -e; dir=$$(mktemp -d); trap 'rm -rf "$$dir"' EXIT; \
	(cd "$(MINI_LINQ)" && CQ_ROCQ_VARIABLES="$$dir/CompareVariables.v" CQ_ROCQ_PHYSICAL="$$dir/ComparePhysical.v" \
	    CQ_ROCQ_ENUMERATION="$$dir/CompareEnumeration.v" CQ_ROCQ_LOWERING="$$dir/CompareLowering.v" \
	    CQ_ROCQ_REPLAY="$$dir/CompareReplay.v" CQ_ROCQ_ORDER_POLICY="$$dir/CompareOrderPolicy.v" \
	    cargo test --quiet --locked -p cq-cost-model --lib -- variables:: \
	        enumerate::tests::full_read_replay_matches_legal_orders enumerate::tests::order_policy_validates_complete_source_orders); \
	for f in CompareVariables ComparePhysical CompareEnumeration CompareLowering CompareReplay CompareOrderPolicy; do \
	    test -s "$$dir/$$f.v"; \
	    $${COQC:-coqc} -Q proofs/routes Routes -Q proofs/calculus Calculus "$$dir/$$f.v"; \
	done
# Run the guide's external optimizer with the pinned production CPU solver.
valuation:
	@set -e; dir=$$(mktemp -d); trap 'rm -rf "$$dir"' EXIT; \
	(cd ../.. && cargo build --locked -p cq-cost -p cq-datalog \
	    -p cq-datalog-schedules --bin cq-cost --bin cq-compile --example reach \
	    --message-format=json-render-diagnostics > "$$dir/build.jsonl" && \
	    CQ_ROCQ_VALUATION="$$dir/CompareValuation.v" $${PYTHON:-python3} tools/check_schedule_expansion.py \
	    --order-policy "$$dir/build.jsonl"); \
	test -s "$$dir/CompareValuation.v"; \
	$${COQC:-coqc} -Q proofs/routes Routes -Q proofs/calculus Calculus "$$dir/CompareValuation.v"
partial:
	@set -e; dir=$$(mktemp -d); trap 'rm -rf "$$dir"' EXIT; \
	CQ_ROCQ_PARTIAL="$$dir/ComparePartial.v" cargo test --quiet --locked -p cq-cost --test cost_enumeration partial_traces_match_the_reference -- --exact; \
	test -s "$$dir/ComparePartial.v"; \
	$${COQC:-coqc} -Q proofs/routes Routes -Q proofs/calculus Calculus "$$dir/ComparePartial.v"
shared:
	@set -e; dir=$$(mktemp -d); trap 'rm -rf "$$dir"' EXIT; \
	CQ_ROCQ_SHARED="$$dir/CompareShared.v" cargo test --quiet --locked -p cq-cost --test cost_enumeration repeated_reads_share_one_build_per_key -- --exact; \
	test -s "$$dir/CompareShared.v"; \
	$${COQC:-coqc} -Q proofs/routes Routes -Q proofs/calculus Calculus "$$dir/CompareShared.v"
orders: shared partial
	@set -e; dir=$$(mktemp -d); trap 'rm -rf "$$dir"' EXIT; \
	CQ_ROCQ_ORDERS="$$dir/CompareOrders.v" cargo test --quiet --locked -p cq-cost --test cost_enumeration complete_small_candidate_sets_equal_independent_permutations -- --exact; \
	test -s "$$dir/CompareOrders.v"; \
	$${COQC:-coqc} -Q proofs/routes Routes -Q proofs/calculus Calculus "$$dir/CompareOrders.v"
pdf:
	latexmk -pdf -interaction=nonstopmode -halt-on-error -outdir=build compiler.tex
clean:
	latexmk -C -outdir=build compiler.tex
