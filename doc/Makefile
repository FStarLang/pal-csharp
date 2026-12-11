SPHINXBUILD ?= sphinx-build
SPHINXOPTS ?= -n -W --keep-going
BUILDDIR ?= _build

.PHONY: help html latex pdf linkcheck

help:
	@$(SPHINXBUILD) -M help . "$(BUILDDIR)" $(SPHINXOPTS)

html latex linkcheck:
	@$(SPHINXBUILD) -M $@ . "$(BUILDDIR)" $(SPHINXOPTS)

pdf:
	@$(SPHINXBUILD) -M latexpdf . "$(BUILDDIR)" $(SPHINXOPTS)
