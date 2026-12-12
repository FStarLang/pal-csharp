VERIFY_COMMAND = "$(PALCS)" verify -o "$(OUT)" Adler32.cs Adler32Variant.cs

include ../../test/verify.mk

# Reuse `make tools` when available; otherwise let palcs provision its nightly.
ifneq ($(wildcard $(PAL_ROOT)/tools/fstar/bin/fstar.exe),)
export PALCS_FSTAR ?= $(PAL_ROOT)/tools/fstar/bin/fstar.exe
endif
