# pal-csharp

[![CI](https://github.com/FStarLang/pal-csharp/actions/workflows/ci.yml/badge.svg)](https://github.com/FStarLang/pal-csharp/actions/workflows/ci.yml)

### Proof Annotation Language for C#

Write ordinary C#, annotate it with separation-logic specifications, and check it with
`palcs`. The tool translates annotated C# to
[Pulse](https://github.com/FStarLang/FStar/tree/master/pulse), the separation-logic
language built on F\*, and F\* checks the proofs. Failures are reported at the C# source.

`pal-csharp` is the C# analogue of [PAL](https://github.com/FStarLang/pal), which does the
same for C.

```csharp
[Ensures("y == Old(x) && x == Old(y)")]
public static void Swap(ref int x, ref int y)
{
    int tmp = y; y = x; x = tmp;
}
```

**Annotated C# always compiles and runs as ordinary C#, at zero runtime cost.** Attributes
are inert metadata, and the `Pal.*` proof intrinsics are `[Conditional("PAL")]`, so their
call sites — arguments included — are erased from a normal build. No preprocessor, no
source rewriting.

palcs is **experimental** and verifies a subset of C#. A successful check proves the
emitted contracts under explicit trust assumptions; see
[Limitations and trust](doc/limitations.rst) before relying on a result.

## Supported features

Each item links to a regression test or example that `make test` translates and verifies.

- **Contracts:** `[Requires]`, `[Ensures]`, `Old(...)`, `Result`; scalars and fixed-width
  integers with overflow checks; `ref`/`out`/`in` parameters ([`test/swap`](test/swap),
  [`test/out_param`](test/out_param)).
- **Control flow:** loops with `Pal.Invariant` and `Pal.Decreases`, `break`/`continue`
  ([`test/break_continue`](test/break_continue)), constant-label `switch`
  ([`test/switch_stmt`](test/switch_stmt)), and a restricted `[Throws]`/`try`/`catch` model
  ([`test/throw_catch`](test/throw_catch)).
- **Arrays and spans:** array ownership and contents, fractional (read-only) permissions
  ([`test/frac_alias`](test/frac_alias)), and `Span<T>`/`ReadOnlySpan<T>` borrows ended with
  `Pal.Restore` ([`test/array_view`](test/array_view)).
- **Specifications and ghost code:** pure `[Spec]` functions, `[Lemma]` methods (F\* lemmas,
  or Pulse `ghost fn`s for separation-logic lemmas), `Ghost<T>` parameters, and snapshots
  ([`test/lemma_call`](test/lemma_call), [`test/ghost_arg`](test/ghost_arg)).
- **Objects:** classes with an abstract `[Model]` and an `[Invariant]`, owned array and
  object fields ([`test/stack_class`](test/stack_class)); structs with `[Refine]`
  ([`test/point_struct`](test/point_struct)); single inheritance
  ([`test/shape_hierarchy`](test/shape_hierarchy)); nullable references.
- **Generics and linked structures:** unconstrained generic methods and generic classes;
  hand-written ownership predicates and cursors over lists and trees
  ([`test/dll_segment`](test/dll_segment), [`test/list_cursor`](test/list_cursor),
  [`test/tree_cursor`](test/tree_cursor)).
- **Extensibility:** include your own F\*/Pulse modules, name F\* types from C#
  (`[SpecType]`, `[SpecOp]`, `[SpecCtor]`), and bind C# methods to Pulse implementations
  with `[Implements]` ([`test/user_spec_type`](test/user_spec_type),
  [`test/implements_binder`](test/implements_binder)).
- **Tooling:** `palcs verify` and `palcs make` (parallel, incremental) with a pinned,
  automatically installed F\*/Z3; diagnostics mapped to C#; a Roslyn analyzer that shows
  `PALCS` diagnostics and failed proofs in the editor.

Larger verified code:

- [`examples/adler32`](examples/adler32): a ported Adler-32 checksum.
- [`samples/dotnet-runtime`](samples/dotnet-runtime): `List<T>`, `Stack<T>`, `Queue<T>`,
  `PriorityQueue`, `SortedList` and `HashSet<T>` from dotnet/runtime, annotated in place.
- [`demo/petstore`](demo/petstore): an ASP.NET application whose transactional core is
  verified against a concurrent Pulse model of its database.

**Not supported** (among others): C# interfaces, constrained generics, general iterators,
`async`, and general concurrency. See [Limitations and trust](doc/limitations.rst).

## Try it in a codespace

[![Open in GitHub Codespaces](https://github.com/codespaces/badge.svg)](https://codespaces.new/FStarLang/pal-csharp)

The quickest way to try palcs needs only a browser. Creating a codespace builds `palcs`
from this checkout, installs the pinned F\* release with its bundled Z3, and verifies the
[Adler-32 example](examples/adler32) before the editor opens, so allow a few minutes. It
needs no local .NET SDK and no NuGet package. The same container works locally with
**Dev Containers: Reopen in Container** in VS Code, on x86-64.

`palcs` is on the `PATH` in the container terminal:

```bash
cd examples/adler32
palcs make -j2 Adler32.cs Adler32Variant.cs
```

This first run reuses the proofs from setup and finishes in seconds. Now break a proof:
in `Adler32.Update`, change the loop invariant `s1 < BASE && s2 < BASE` to `s1 > BASE && s2 < BASE`
and rerun the command. It exits with an error, reported at the C# source as
`Adler32.cs(line,col): error PALCS0600: ...`. With the C# extension installed in the
codespace, the same failure also appears in the editor. Undo the edit and rerun to see it
verify again. Then try your own contracts, or follow the [guide](doc/index.rst).

## Install and use

You need the **.NET 10 SDK**. Automatic toolchain provisioning supports **Ubuntu x64**.
Until the packages are published to NuGet, build them into a local feed from a checkout:

```bash
dotnet pack src/Pal.Annotations -c Release -o "$HOME/palcs-feed" \
  -p:PackageId=FStarLang.PalCSharp.Annotations -p:PackageVersion=0.0.0-local.1
dotnet pack src/Pal.Tool -c Release -o "$HOME/palcs-feed" -p:PackageVersion=0.0.0-local.1
```

Then, in your own project (outside this repository):

```bash
dotnet add package FStarLang.PalCSharp.Annotations --version 0.0.0-local.1 --source "$HOME/palcs-feed"
dotnet new tool-manifest
dotnet tool install FStarLang.PalCSharp.Tool --local --version 0.0.0-local.1 --add-source "$HOME/palcs-feed"

dotnet build                          # ordinary C#; does not run the prover
dotnet palcs verify Identity.cs       # translate and check, one module at a time
dotnet palcs make -j8 Identity.cs     # the same, in parallel and incrementally
```

On first use, `palcs` downloads the pinned F\* release with its bundled Z3 and checks its
SHA-256. Pass all the C# files in the verified core explicitly; `palcs` does not load a
`.csproj`. See [Installing and running palcs](doc/getting-started.rst) and
[Using the verifier day to day](doc/workflow.rst) for output directories, offline use, and CI.

## Documentation

**The guide**, in [`doc/`](doc/index.rst), is the place to start. It is a Sphinx book: build it
with the instructions in [`doc/README.md`](doc/README.md). It covers installation,
contracts, arrays, objects, ghost code, extending palcs with F\* and Pulse, the
day-to-day workflow, and limitations, followed by worked examples (a stack, insertion
sort, and the pet store).

Reference documents:

| Document | Covers |
|----------|--------|
| [`doc/surface_syntax.md`](doc/surface_syntax.md) | Everything you can write: contracts, loops, ownership, `[Spec]`, `[Lemma]`, `Ghost<T>`, raw Pulse |
| [`doc/translation.md`](doc/translation.md) | The translation scheme, rule by rule: the specification of the emitter |
| [`doc/internals.md`](doc/internals.md) | How the translator is built: pipeline, spec binding, IR, emitters, test harness |
| [`doc/list-canon.md`](doc/list-canon.md) | Design notes for the `ListCanon` list-equation tactic: why it is built this way, its limits, and the F* facts it depends on |
| [`doc/soundness-campaign.md`](doc/soundness-campaign.md) | Current account of soundness repairs, residual assumptions, and untested areas |
| [`doc/soundness-audit.md`](doc/soundness-audit.md) | The earlier soundness audit (historical) |

## Design in one paragraph

The translator is a standalone .NET tool: a [Roslyn](https://github.com/dotnet/roslyn)
front end, its own IR, and its own Pulse emitter. Declaration-level contracts are carried
by attributes whose string payloads are parsed and **bound by Roslyn in the method's
scope**, so specifications are genuinely type-checked; statement-level constructs that
attributes cannot reach — loop invariants, asserts, ghost statements — are
`[Conditional]` `Pal.*` calls taking real C# expressions. Ownership is read off the C# type
system (`ref`, `out`, `in`, `Span<T>`, `T[]`), lemmas are ordinary C# method calls that
vanish at runtime, and pure specification functions are ordinary expression-bodied methods.

## Contributing

Contributions are most welcome. Contributors are required to sign a standard Contributor
License Agreement, as for F\*. To sign it, to build the translator from source, to run
the regression gate, or to set up the editor, see [`CONTRIBUTING.md`](CONTRIBUTING.md).

## License

[Apache 2.0](LICENSE)
