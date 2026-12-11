# Demo applications, gated by `make test` at the root. Each one is verified (its
# annotated C# translated by palcs and checked in F*/Pulse) and then run end to end.
.PHONY: all petstore petstore-verify petstore-smoke clean

all: petstore

petstore: petstore-verify petstore-smoke

petstore-verify:
	$(MAKE) -C petstore/Verified

# Independent of the proof; runs alongside it under `make -j`.
petstore-smoke:
	petstore/scripts/smoke.sh

clean:
	$(MAKE) -C petstore/Verified clean
