.PHONY: all pdf check clean
all: check pdf
check:
	python3 check.py
pdf:
	latexmk -pdf -interaction=nonstopmode -halt-on-error -outdir=build compiler.tex
clean:
	latexmk -C -outdir=build compiler.tex
