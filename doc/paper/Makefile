.PHONY: all clean

all: pal-csharp.pdf

pal-csharp.pdf: $(wildcard *.tex)
	mkdir -p build
	@if command -v latexmk >/dev/null 2>&1; then \
		latexmk -pdf -interaction=nonstopmode -halt-on-error -outdir=build pal-csharp.tex; \
	elif command -v tectonic >/dev/null 2>&1; then \
		tectonic --keep-logs --outdir build pal-csharp.tex; \
	else \
		echo "Install latexmk with a TeX distribution, or put tectonic on PATH." >&2; \
		exit 1; \
	fi
	cp build/pal-csharp.pdf $@

clean:
	rm -f build/pal-csharp.aux build/pal-csharp.fdb_latexmk build/pal-csharp.fls \
		build/pal-csharp.log build/pal-csharp.out build/pal-csharp.pdf \
		build/pal-csharp.toc pal-csharp.pdf
