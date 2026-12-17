.PHONY: all pdf check proofs linker clean
all: check pdf
check:
	python3 check.py
proofs:
	./proofs/check.sh
# Optional Rust/Rocq comparison, after building the calculus with `make proofs`.
linker:
	@set -e; dir=$$(mktemp -d); trap 'rm -rf "$$dir"' EXIT; \
	cargo run --quiet --locked -p cq-datalog-schedules --example linker_correspondence > "$$dir/Compare.v"; \
	$${COQC:-coqc} -Q proofs/routes Routes -Q proofs/calculus Calculus "$$dir/Compare.v"
pdf:
	latexmk -pdf -interaction=nonstopmode -halt-on-error -outdir=build compiler.tex
clean:
	latexmk -C -outdir=build compiler.tex
