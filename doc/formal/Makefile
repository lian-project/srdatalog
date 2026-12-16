.PHONY: all pdf check proofs clean
all: check pdf
check:
	python3 check.py
proofs:
	./proofs/check.sh
pdf:
	latexmk -pdf -interaction=nonstopmode -halt-on-error -outdir=build compiler.tex
clean:
	latexmk -C -outdir=build compiler.tex
