.PHONY: proofs
proofs:
	@set -eu; work=$$(mktemp -d); trap 'rm -rf "$$work"' EXIT; \
	CQ_BATCH_CERTIFICATE="$$work/Selected.v" cargo test --quiet; \
	test -s "$$work/Selected.v"; \
	src=$$(cargo metadata --locked --format-version 1 | python3 -c 'import json,sys,pathlib; print(next(pathlib.Path(p["manifest_path"]).parents[2] for p in json.load(sys.stdin)["packages"] if p["name"]=="cq-schedule") / "doc/formal/proofs")'); \
	mkdir "$$work/Routes" "$$work/Calculus"; \
	cp "$$src"/routes/*.v "$$work/Routes/"; cp "$$src"/calculus/*.v "$$work/Calculus/"; \
	cat Provider.v "$$work/Selected.v" > "$$work/Checked.v"; cd "$$work"; \
	coq_makefile -docroot Provider -Q Routes Routes -Q Calculus Calculus Routes/*.v Calculus/*.v -o Makefile; \
	$(MAKE) -s -j4 Calculus/ProviderV1.vo > build.log || { cat build.log; exit 1; }; \
	coqc -Q Routes Routes -Q Calculus Calculus Checked.v > verdict; \
	count=$$(grep -c '^Print Assumptions ' Checked.v); \
	test "$$count" -gt 0 && test "$$(grep -cx 'Closed under the global context' verdict)" = "$$count" || { cat verdict; exit 1; }; \
	echo "$$count obligations closed; Rust partition accepted."
