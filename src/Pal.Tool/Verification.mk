# F* verification of this translated PAL project.
FSTAR_EXE := @FSTAR_EXE@
Z3_EXE := @Z3_EXE@
CACHE := cache
ROOTS := $(wildcard generated/*.fst generated/*.fsti)
SUPPORT := $(wildcard pulse/*.fst pulse/*.fsti)
FSTAR := "$(FSTAR_EXE)" --smt "$(Z3_EXE)" --cache_checked_modules --cache_dir $(CACHE) \
         --include $(CACHE) --include pulse --include generated \
         --already_cached Prims,FStar,Pulse,PulseCore,-Pulse.Lib.CSharp

.DEFAULT_GOAL := verify
.DELETE_ON_ERROR:
.PHONY: verify

.depend: Makefile $(ROOTS) $(SUPPORT) generated pulse | $(CACHE)
	$(FSTAR) --dep full $(ROOTS) -o $@

include .depend

verify: $(ALL_CHECKED_FILES)
$(ALL_CHECKED_FILES): Makefile

$(CACHE)/%.checked: | $(CACHE)
	@echo "$@" >> rebuilt-targets
	@rm -f "$@"
	$(FSTAR) --message_format json "$<" > "$@.log" 2>&1 || { rm -f "$@"; cat "$@.log" >&2; exit 1; }
	@touch -c "$@"

$(CACHE):
	mkdir -p "$@"
