.PHONY: all clean

# One harness per collection under pal/; see README.md.
HARNESSES := $(sort $(patsubst %/Makefile,%,$(wildcard pal/*/Makefile)))

# Start the longest dependency chain before the shorter collection proofs.
all: $(filter pal/SortedSet,$(HARNESSES)) $(filter-out pal/SortedSet,$(HARNESSES))

.PHONY: $(HARNESSES)
$(HARNESSES):
	@$(MAKE) -C $@

clean:
	@for d in $(HARNESSES); do $(MAKE) -C $$d clean; done
