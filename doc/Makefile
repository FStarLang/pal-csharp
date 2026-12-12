SPHINXBUILD ?= sphinx-build
SPHINXOPTS ?= -n -W --keep-going
BUILDDIR ?= _build

.PHONY: help html latex pdf linkcheck website

help:
	@$(SPHINXBUILD) -M help . "$(BUILDDIR)" $(SPHINXOPTS)

html latex linkcheck:
	@$(SPHINXBUILD) -M $@ . "$(BUILDDIR)" $(SPHINXOPTS)

pdf:
	@$(SPHINXBUILD) -M latexpdf . "$(BUILDDIR)" $(SPHINXOPTS)

# Static HTML for fstar-lang.org, laid out as the F* book's is there: `_static`
# renamed to `static`. Copy $(BUILDDIR)/website to the website's pal-cs/ directory.
website: html
	rm -rf "$(BUILDDIR)/website"
	cp -r "$(BUILDDIR)/html" "$(BUILDDIR)/website"
	rm -f "$(BUILDDIR)/website/.buildinfo"
	find "$(BUILDDIR)/website" -name "*.html" -exec sed -i 's/_static/static/g' {} +
	mv "$(BUILDDIR)/website/_static" "$(BUILDDIR)/website/static"
