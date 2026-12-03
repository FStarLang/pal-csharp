# SortedSet proof improvements

## Open

### Use generic, substitutable inheritance and dispatch

Implementation roadmap: [Generic dispatch plan](../../../../doc/generic-dispatch-plan.md).

Extend Palcs's existing contract-typed hierarchy machinery to generic classes,
resource-aware slots, and borrowed implementations. Establish standalone positive
and negative tests before migrating SortedSet. The target is a shared public
contract for ordinary sets and views, without relying on exact receiver types,
concrete view-return tags, or view-specific public contract alternatives.

The plan explicitly addresses insertion domains, cache-writing observations,
base calls, ownership-preserving casts, and separate-unit clients. Removing the
parameter restrictions below through narrow adapters alone is not completion of
this architectural work.

Progress:
- M0–M3 are done.
- M4 is done for owned and lent windows. With R9.24, a window can be given a set
  and give it back with `Pal.Restore`.
- With R9.25, a non-virtual method can return a window onto `this` at a base
  type. `[return: Lends("this")]` and `[Restores]` give the caller a trade back
  to the owner.
- The lending pieces `GetViewBetween` would need are checked on standalone
  tests in `test/virtual_lending` (R9.27–R9.27e):
  * lending from a `virtual` method;
  * a lender that owns a region or a spatial invariant;
  * a window that runs a constructor body;
  * a window whose pointer aliases the lender's storage.
- **Paused** (doc/generic-dispatch-plan.md, M5 status). A virtual
  `GetViewBetween` and a SortedSet without `[Exactly]` would both make members
  divergent, so this round keeps total correctness instead.

### Remove exact-SortedSet input restrictions from collection constructors

Deferred while totality is kept: without `[Exactly]` the method performs a
runtime type test, which is divergent (doc/divergence-plan.md, "Ownership does
not make the type test total").

The two `SortedSet(IEnumerable<T> collection, ...)` overloads currently annotate
`collection` with `[Exactly(typeof(SortedSet<>))]`. This restricts the verified
input domain, although the original runtime constructors accept other enumerables.
An admission-free proof under this restriction does not cover those callers.

Remove the annotation from both overloads without changing the executable
algorithm, including `collection as SortedSet<T>` and its fast-path guard.
The `as` cast returns null for non-SortedSet inputs; those inputs must take the
existing materialize/sort/deduplicate path.

Work required:

- Express the general result and deduplication invariants using
  `Pal.Contents(collection)`, rather than unconditional SortedSet observations.
- Make comparer-specific requirements and exact-sequence guarantees conditional
  on appropriate SortedSet evidence.
- Preserve ownership and source contents across the cloning and materialization
  paths, including early returns and exceptional cleanup.
- Add implementation-backed constructor clients for Lists, arrays, bounded
  views, and a non-collection enumerable, while retaining existing SortedSet
  clients. Cover duplicates and differing comparers.

Completion means both overloads verify without `[Exactly]`, admissions, or
replacement exact-type preconditions, and the executable source remains shared
with stock C#. General enumerable inputs still require checked protocol evidence.
The existing size bound and comparer-consistency assumption are separate
limitations, not automatically removed by this item.

### Remove remaining exact-SortedSet enumerable restrictions

Deferred while totality is kept: without `[Exactly]` the method performs a
runtime type test, which is divergent (doc/divergence-plan.md, "Ownership does
not make the type test total").

Beyond the constructors, `SortedSet.cs` restricts these enumerable parameters
with `[Exactly(typeof(SortedSet<>))]`:

- `AddAllElements` (private helper).
- `UnionWith`, `IntersectWith`, `ExceptWith`, and `SymmetricExceptWith`.
- `IsSubsetOf`, `IsProperSubsetOf`, `IsSupersetOf`, and `IsProperSupersetOf`.
- `Overlaps`.

Generalize their contracts and proofs to checked enumerable inputs, preserving
the original runtime type tests and both optimized and general paths. Review
associated same-comparer preconditions and unconditional concrete observations;
merely deleting the attribute must not leave equivalent domain restrictions.

In particular, `RemoveAllElements` and `ContainsAllElements` currently have no
contracts or checked implementations under `TranslateAnnotatedOnly`. Their
callers, `ExceptWith` and `IsSupersetOf`, respectively, use `Pal.Unreachable()`
before these fallback calls because the current exact-type and same-comparer
preconditions exclude them. Add functional contracts and verify both helpers,
then verify their callers without excluding these legitimate runtime paths.

Audit the other affected callers for similarly excluded branches and unverified
helpers. Add implementation-backed clients exercising non-SortedSet inputs,
duplicates, empty inputs, differing comparers, and bounded views where supported.
Do not change executable algorithms or replace missing proofs with admissions.

Report coverage separately from admission counts: an admission-free selected
proof under restricted preconditions is not a proof of every original method
or every input accepted by the runtime API.
