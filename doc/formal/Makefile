.PHONY: all pdf check proofs linker clean
all: check pdf
check:
	python3 check.py
proofs:
	./proofs/check.sh
# Optional Rust/Rocq comparison, after building the calculus with `make proofs`.
.PHONY: optimization
optimization:
	@set -e; dir=$$(mktemp -d); trap 'rm -rf "$$dir"' EXIT; \
	CQ_ROCQ_OPTIMIZATION="$$dir/CompareOptimization.v" cargo test --quiet --locked -p cq-schedule --test contract; \
	test -s "$$dir/CompareOptimization.v"; \
	$${COQC:-coqc} -Q proofs/routes Routes -Q proofs/calculus Calculus "$$dir/CompareOptimization.v"; \
	CQ_ROCQ_GRAPH="$$dir/CompareGraph.v" cargo test --quiet --locked -p cq-schedule-graph --test private; \
	test -s "$$dir/CompareGraph.v"; \
	$${COQC:-coqc} -Q proofs/routes Routes -Q proofs/calculus Calculus "$$dir/CompareGraph.v"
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
.PHONY: neighbors
neighbors:
	@set -e; dir=$$(mktemp -d); trap 'rm -rf "$$dir"' EXIT; \
	CQ_ROCQ_NEIGHBORS="$$dir/CompareNeighbors.v" cargo test --quiet --locked -p cq-schedule-graph --test representation; \
	test -s "$$dir/CompareNeighbors.v"; \
	$${COQC:-coqc} -Q proofs/routes Routes -Q proofs/calculus Calculus "$$dir/CompareNeighbors.v"
.PHONY: provider
provider:
	@set -e; dir=$$(mktemp -d); trap 'rm -rf "$$dir"' EXIT; \
	CQ_ROCQ_CURSOR="$$dir/CompareCursor.v" cargo test --quiet --locked -p cq-cost --test static_advice provider::; \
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
linker: orders optimization layout-replay selective-views prefix provider new-provider neighbors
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
