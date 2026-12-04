# Checks the core invariant: annotated C# compiles, runs unchanged, and leaves
# no trace in the IL when PAL is not defined.

.PHONY: all clean

all:
	@mkdir -p ../../src/Pal.Annotations/obj
	@flock --close ../../src/Pal.Annotations/obj/pal-tests.lock \
		dotnet run -v q --nologo --project Erasure.csproj
	@bash package.sh

clean:
	@rm -rf bin obj
