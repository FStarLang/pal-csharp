# Plan: generic substitutable dispatch, then SortedSet

Status: M0's standalone foundations and M1's generic value-slot hierarchy
translation and M2's resource/exception slots are implemented, with the checked
scope recorded below and in `doc/translation.md` section 40. M3 is
implemented: inherited bodies, self/base calls, later-unit concrete
inheritance, constructor-time virtual calls at valid receiver states, and
runtime-tested downcasts `if (x is C c)` (R9.22), with the limits recorded in
its section.
Borrowed/interface integration (M4) and SortedSet migration (M5-M6) remain
pending. SortedSet's caller restrictions are not yet removed.

## Goal and scope

Extend Palcs's existing inheritance translation so a client can accept a generic
base-class reference, reason using its contract, and dispatch to any verified
implementation satisfying that contract. Then use that machinery for
`SortedSet<T>` and `TreeSubSet`, instead of exact-type assumptions and separately
authored view contracts.

The end state must cover ordinary and bounded sets through the same public
abstraction, and ordinary enumerable inputs without requiring them to be exact
SortedSets. Keep the executable C# algorithms, type tests, dispatch, and layouts.
Do not replace them with alternate verified implementations or `#if PAL` bodies.

Non-null and other preconditions excluding definite runtime exceptions are
acceptable. Restrictions excluding normally returning calls must remain visible
as coverage gaps, not be hidden in ownership packaging or new predicates.
Version-collision bugs and conservative size bounds require separate decisions;
this work must not silently claim to solve them.

## Starting implementation and its limitations

- `FrontendPass.InheritContracts` and `HierarchyEmitter` implement the existing
  contract-inheritance/vtable discipline: a leaf implements the base contract
  through a model projection. Reuse this architecture.
- `FrontendPass.RefuseGenericType` rejects generic hierarchies (`PALCS0581`).
  `IrClass.BaseClass` and `IrMethod.Overrides` currently identify classes by name;
  instantiated base types and substitutions need an explicit representation.
- `HierarchyEmitter.Admissible`/`CheckVirtual` accept only machine-integer/Boolean
  arguments and primitive results (`PALCS0545`). They cannot describe the generic
  elements, resources, or iterator results needed here.
- `OpenClasses` splits a nonsealed concrete class into an abstract contract and
  an implementation leaf. Its inheritance, constructor, and body-replication
  rules must preserve generic substitutions and C# dispatch semantics.
- `FrontendPass.ExactType` treats the current SortedSet as an effectively sealed
  leaf. `Borrowing.ViewBase` handles TreeSubSet separately as a borrowed record.
  Enumerable capabilities bridge selected observations/iterators, but their
  installation still depends on supported concrete source shapes.

References: `doc/translation.md` sections 9, 15, 27.1, 32.13, and 34.28-34.29;
`src/Pal.Compiler/Frontend/{FrontendPass,OpenClasses,Borrowing}.cs`;
`src/Pal.Compiler/Emit/{HierarchyEmitter,MethodPlan}.cs`;
`src/Pal.Compiler/Frontend/ExprLowerer.NominalEnumerable.cs`.
Some historical documentation describes superseded sample limitations; inspect
current emitted contracts and source before treating those passages as coverage.

## Design commitments

### One shared behavioral contract

Use the base declaration's precondition, normal postcondition, exceptional
postcondition, and resource footprint for every dispatch slot. Verify each
override against that contract through its model projection. Do not select a
different public contract because the dynamic receiver happens to be a view.

Initially retain the existing discipline of inheriting the base contract rather
than introducing a separate language of override precondition weakening and
postcondition strengthening. Concrete helpers may have stronger local facts,
but a base-typed client must never need them.

Audit exception inheritance explicitly: the current `InheritContracts`
assignment copies `Requires`, `Ensures`, `Preserves`, and `IsReadOnly`; establish
one complete slot-contract representation rather than assuming every other
contract component is already inherited correctly.

### Public models must describe behavior, not one representation

For SortedSet, distinguish its logical items, ordering, and operation domains
from ordinary-tree labels, retained nodes, backing-owner state, and view caches.
Keep structural facts in implementation predicates or concrete refinements.
Prove their correspondence to the shared abstraction; do not discard existing
functional correctness guarantees to make a vtable typecheck.

Two compatibility checks must precede the migration:

- Ordinary insertion accepts all items subject to capacity requirements; bounded
  insertion rejects out-of-range items. A shared contract must express the
  admissible range/domain, or specify the corresponding exceptional outcome.
  An override cannot simply strengthen the base precondition. If choosing a
  normal-return domain predicate, prove its concrete meaning and demonstrate that
  it excludes only the intended error cases, not arbitrary difficult inputs.
- Ordinary observations can be physically read-only while a view's `Count` or
  lookup refreshes a cache. Logical nonmutation is not permission to write through
  a fractional resource. Establish a generic slot permission/ownership rule that
  accounts for those writes. Do not assume every package can be split into two
  writable view-state cells, or label all observations read-only.

If existing runtime behavior does not satisfy the proposed shared contract,
record the counterexample. Do not introduce a subtype-specific escape clause
and call that substitutability.

### Preserve identities and ownership through abstraction

An upcast packages the actual implementation, its model projection, ownership,
and checked method slots. A cast or virtual call must not manufacture a base
tree invariant for a view, lose the underlying owner, or duplicate resources.
Generic type arguments and equality/default-value evidence must remain coherent
through packing, projection, casts, sharing, and calls.

Resource parameters and results need implementation-independent contracts:
borrow/return an array, retain a source while its iterator is live, or return an
owned object/view with a stated owner relationship. Reuse general resource
machinery; do not add a compiler rule naming SortedSet or TreeSubSet.

Exact knowledge from `new C(...)` can justify an optimization. It must not be a
precondition of a general base-typed client. Genuine semantic subtype relations,
not the closed list of classes in the current compilation, determine casts.

## Milestones and dependencies

### M0. Pin the contract and encoding in standalone Pulse studies

Implemented studies: `GenericDispatchFacts`, `GenericBorrowedDispatchFacts`,
`GenericRecursiveDispatchFacts`, `GenericExceptionDispatchFacts`,
`GenericIteratorDispatchFacts`, and `DispatchDomainFacts` under
`test/pulse_facts`. They check common clients, ownership restoration, cache-write
permissions, both exception exits, iterator release, and operation domains.
Negative controls pin proof/resource errors for invalid ownership and invalid
override installation. The existing runtime recovery assumption is reused, not
extended. The full foundational suite passes with `make -s -j4 -C test/pulse_facts all`.

Start from `test/pulse_facts/ShapeHierarchy.fst` and `DeepHierarchy.fst`.
Write the translation rules and small checked studies before extending emission,
as required by `doc/translation.md` section 0.

Study a generic base with two representations, including recursively owned
state, a mutating generic-value slot, an array operation, an owned result, an
iterator, and a borrowed window with its own cache. Include a shared base client
that has no concrete-type tests.
Resolve the insertion-domain and cache-permission choices here, not by patching
SortedSet after a failed migration.

Exit gate: the proposed pack/unpack, model projection, slot application, owner
restoration, and negative permission cases check without admissions or new
dispatch-specific axioms. Record any use of the existing trusted runtime model.
If a resource shape cannot yet be expressed, keep the corresponding milestone
blocked rather than emitting an approximation.

### M1. Generic hierarchy identities, contracts, and value slots

Depends on M0's generic encoding.

Implemented: instantiated ancestry and structural contract substitution; generic
models, object packages, value slots, equality evidence, and casts; generic
open-class splitting/construction; and later-unit extension of source-declared
abstract bases. `test/generic_hierarchy` covers direct, reordered, renamed,
closed, and intermediate bases plus false-claim controls.
`test/generic_hierarchy_client` adds an array-backed leaf in a separate unit and
uses the original generic client without changing that client's proof.
`test/_hierarchy_ir` checks nested substitutions and instantiated receiver models.
M3 now supplies inherited generic bodies for its checked cases below; resource
signatures and higher-rank method-generic virtual slots are not silently
treated as value slots.

- Represent instantiated base types and substitutions in the IR and unit
  manifests. Support renamed/reordered type parameters and a concrete subclass
  of a closed generic base, not only `Derived<T> : Base<T>`.
- Parameterize models, vtables, object packages, forgetting maps, and cast lemmas.
  Carry equality/default-value dictionaries consistently across every edge.
- Permit generic value arguments/results when their existing PAL representation
  is non-owning. Do not confuse a generic value with ownership of an object.
- Extend contract inheritance and open-class splitting without resolving
  overridable calls to the current leaf at a polymorphic call site.
- Preserve existing nongeneric hierarchy behavior and diagnostics for still
  unsupported shapes. Remove refusals only as their translations become checked.

Exit gate: an independently verified `Base<T>` client works with multiple leaves
and a later-added leaf without re-verifying the client's body against each leaf.

### M2. Resource-aware and exception-aware dispatch slots

Depends on M1 and M0's resource studies.

Implemented first slice: slot types, implementation adapters, and dispatch
wrappers use `MethodPlan` for the same resource/contract calculation as ordinary
methods. Array parameters inherit their permission annotations from the base;
generic array reads and mutations, owned array results, and intermediate-class
forwarding are checked by `test/generic_hierarchy/Resources.cs`. Negative controls
reject an incorrect array update and writing an array borrowed at a fraction.
Declared throws clauses are inherited, and native-outcome adapters restore the
indexed/plain receiver on both exits. Checked clients forward exceptions, catch
after mutation, retain array ownership/length, and receive owned results only on
the normal exit. A false exception-domain control is rejected.

Owned object parameters/results and value-typed `ref`/`out` slots are now checked,
including an object argument mutated before a throw. Full, non-consuming object
arguments return an existential post-state; fractional arguments retain their
model. `Recursive.cs` composes hierarchy ownership with a private two-node
inductive representation and reuses the original generic client. Recursive
instance methods use the existing checked elimination/introduction helpers;
constructor calls retain parameter types for nullable ownership conversions.

Default-value evidence is captured by concrete vtable closures, as checked by
`GenericDefaultDispatchFacts.fst`. Installation and concrete conversions acquire
the implementation's dictionary requirements through the ordinary fixed-point
propagation; abstract slots and base-typed clients do not. Generic array
allocation is checked through intermediate bases, reordered and extra leaf
parameters, closed instantiations, open-class constructors, and a later unit.
The controls reject a wrong snapshot and guard against dictionary leakage into
base interfaces and clients.

The contract audit covers inherited parameter metadata, requires/ensures,
preserves, throws, unconditional postcondition counts, and receiver permission.
Open-class splitting clears the moved body's contract before inheritance and
keeps body-specific default requirements off the abstract declaration. Throwing
open-class array results are checked. The M2 exit gate is met for the documented
value, array, object, and value-ref/out shapes; iterator/borrowed-owner packaging
is M4, not an implied extension of these results.

- Derive the slot ABI, implementation adapter, and call wrapper from one canonical
  contract/resource plan, sharing machinery with `MethodPlan` where appropriate.
  Avoid separate analyses that disagree about permissions or mutation.
- Add arrays, owned reference arguments/results, and needed `ref`/`out` shapes
  incrementally. Specify their frames and aliasing requirements explicitly.
- Compose hierarchy ownership with existing inductive predicates for private
  recursive structures. Distinguish a recursive internal node type from a class
  participating in the public hierarchy; do not remove recursive/hierarchy
  diagnostics without a checked encoding for the particular combination.
- Carry declared exceptional outcomes and restore the promised resources on
  both normal and exceptional exits. Do not require exception-domain exclusion
  merely to avoid implementing dispatch cleanup.
- Allow stronger concrete facts to remain available locally without making
  them prerequisites of the base slot.

Exit gate: standalone base-typed callers prove contents/results and resource
restoration, including a method that mutates and then throws within its contract.

### M3. Inheritance semantics and open-world casts

Depends on M1-M2.

Implemented first slice: structural body substitution, reordered/closed
inherited receivers, and concrete-leaf self-call rebinding. A base-qualified
call selects a checked copy of that base body on the same receiver; virtual
self-calls inside that copy still select the actual leaf. Field-reading and
mutating overrides close/reopen their invariant around self-calls, with a
negative control rejecting a broken invariant at the call point.

Constructor chaining substitutes types and alpha-renames the base parameters
and locals, preserving the derived constructor's scope. Open-class source-body
templates survive unit reconstruction, allowing a later unit to derive from an
exported open generic base without regenerating the base client. Exact-only
representations are not granted that permission.

`Inherited.cs` covers inherited nonvirtual calls, virtual overrides, `base`
calls, generic allocation, mutation, constructor-name collisions, and closed
instantiations. `generic_hierarchy_client/Later.cs` extends the concrete base in
a later unit. `runtime.py` checks CLR results/identity and emitted self/base
call targets. `Construction.cs` checks constructor-time virtual calls on the
actual leaf using the existing allocate-first constructor path. Derived field
initializers execute before the base constructor, and a negative control rejects
an invalid field value observed by the virtual call. Such calls must establish
the receiver invariant at the call point; there is no invented partial-object
contract. Arbitrary unknown-type casts and the remaining inheritance-shape
audit were pending at that point.

The open-world cast gate blocked completion of M3 and the dependent
migration until R9.22 below. `OpenWorldTypeTest.cs` pins an explicit refusal rather than turning
an unknown dynamic type into `false`. The current `Assumptions.recover` operation
requires an already-known erased witness and its `mkdyn` equation; it does not
perform a nominal type test. `TypeTest.unbox` supplies only a boxing equation,
and that model deliberately does not make boxing injective. Consequently it
cannot justify transferring an arbitrary receiver's ownership to the unboxed
value. A checked nominal cast-evidence package was needed before implementing
general tests/downcasts. Adding an identity/injectivity axiom or assuming the
test outcome would violate this plan's trust boundary; neither is done here.

Resolution (approved design). A runtime type test is undecidable in F* for an
open hierarchy, so one trusted `stt` operation models it:
`try_recover #a #b #x (d: dyn{d == mkdyn x}) : stt (option a) emp (fun r ->
pure (match r with Some y -> a == b /\ y === x | None -> True))`. A failed test
is uninformative, so an unknown type is never treated as cast failure; an
always-`None` implementation of the signature shows consistency. It breaks
parametricity only for code that performs type tests, as C#'s `is` does, and
relies on the CLR keeping generic type arguments at runtime. The emitter must
call it only on a singleton type over the dispatch package, one fixed value per
class instantiation, so the CLR test succeeds exactly when the packages agree.
Each intermediate class presents one fixed parent-level package whose
representation is the intermediate reference and whose invariant is the
intermediate's open invariant, so "is a `Mid<T>`" is one package test for every
descendant, including later units. `test/pulse_facts/OpenWorldCastFacts.fst`
checks exact, intermediate, two-step and late-descendant casts, ownership
transfer, identity, failure-preserves-ownership, and pins that `None` refutes
nothing, ownership is not available without a successful test, and static
disjointness is not provable.

- Cover inherited nonvirtual methods that call virtual methods on `this`.
  Their calls must dispatch to the actual receiver's override.
- Implement/check `base.M()` as the selected base body on the same receiver,
  not virtual redispatch and not a second base object. This is required by the
  actual view implementation, not an optional follow-up.
- Preserve constructor chaining, inherited fields, and virtual calls during
  construction according to C# semantics. Test the required forms explicitly;
  do not infer them from ordinary method dispatch.
- Preserve nominal identity through upcasts, downcasts, interface conversions,
  and generic instantiations. Unknown dynamic type is not proof of cast failure.
- Ensure hierarchy metadata survives separate-unit references; a client must
  not need the source or a closed enumeration of all possible subclasses.

Exit gate: runtime and proof results agree on dispatch traces and identity,
including an implementation added in a separate unit.

Implemented (R9.22). `if (x is C c) S1 [else S2]` lowers to the trusted
`try_recover` through per-class `class_C__try_from_P`/`class_C__restore_P`
helpers. On success `x`'s ownership is lent to `c` for `S1` and restored at the
model `c` reached; on failure `x` is untouched. A deep test becomes one nested
test per edge. `TypeTestClients` in `test/generic_hierarchy/Cells.cs` covers
leaf, intermediate, deep and read-only tests. `LaterClient.SetArray`/`TypeTests`
test for a later-unit leaf and run the earlier unit's tests on it. Proof is
backed by three mutation controls, two diagnostics cases, and CLR parity in
`runtime.py`. The exit gate is met for these forms. Still refused, with
PALCS0866/PALCS0627: a bare `x is C` expression, `as`, a test inside a loop or
`try`, a deep test with `else`, a use of `x` inside the success arm, and a
leaf with vtable defaults.

### M4. Borrowed implementations and enumerable/iterator integration

Depends on M2-M3 and M0's borrowed-window study.

- Package an implementation whose state includes a borrowed underlying owner
  and an exclusive cache cell behind the ordinary base abstraction.
- Express the returned view's relationship to its owner in a general checked
  resource contract. Do not use a concrete `[return: Exactly(...View)]` tag as
  the mechanism that discovers the relationship.
- Use the same abstraction for a resource-producing iterator: retain the source,
  own the cursor state, and restore resources after exhaustion, partial disposal,
  or permitted exceptional exit.
- Connect existing enumerable capability protocols to hierarchy/interface
  evidence instead of demanding a known concrete source at every installation.
  A successful nominal cast alone does not establish a behavioral protocol.
- Support an enumerable-only source as well as `ICollection<T>` sources; do not
  impose Count/CopyTo capabilities on every `IEnumerable<T>`.
- Reuse general borrowed-owner support, but remove dependence on the special
  nested/sealed/direct-base view shape for this dispatch path.

Exit gate: the same separately verified base client accepts an ordinary
implementation and a cache-writing borrowed window; no caller-side exact/view
annotation or knowledge of the window's concrete type is required.

Progress: the first slice is implemented. In `test/borrowed_dispatch`, one
`StoreClients.Update` verifies against both `Plain<T>` and a cache-writing
`Cached<T>` that owns its source, with no exact or view annotation. A call on
an owned field now opens R9.18e's view (`translation.md`, R9.18e).

Still open: giving the source back to its lender. Today, `new Cached<int>(s, 0)`
moves `s` (PALCS0550). `test/pulse_facts/LentWindowFacts.fst` studies the
chosen design:
- the window's reference is an immutable record holding the lent owner, so
  `w.source == s` is a pure fact that survives opaque calls;
- its mutable state lives in a cell of its own;
- the ghost `restore` returns the owner at the window's model and parks the
  cell;
- lending again re-establishes the invariant by a checked step, such as
  clearing a cache that may be stale, never by assumption.

Negative cases: re-lending a stale cache, and using the owner while it is lent.

Done since: the emitter follows this design (`translation.md`, R9.24). A
`[Lent] readonly` field makes the class's reference the record `{lent_f;
lent_cell}`, and `Pal.Restore(w, s)` gives `s` back at the window's model.
`Lend` and `LendTwice` in `test/borrowed_dispatch` lend a `Plain` to a
`Cached`, run the shared `Update` on it, and read the owner back. The
negatives are:
- a wrong owner, which F* refuses (`pulse_refusals/LentWrongOwner`);
- using the owner while it is lent, and using the window after restore
  (PALCS0550);
- shapes that are not supported (PALCS0867).

Re-lending the same window is deferred: build a new window instead.

Done since: a leaf stays usable after it is passed at its base type
(`translation.md`, R9.23). A parameter of an `abstract` class, on a method with
no vtable slot, is held at its object record before and after the call, so the
caller keeps the record and casts the leaf back. This is a prerequisite for
restore: the lender has to know that the window it gets back is the one it
lent. `WindowAgain`, `Twice` and `Fresh` in `test/borrowed_dispatch` verify it.

Done since: a method can return a window onto its receiver at the window's base type
(`translation.md`, R9.25). `[return: Lends("this")]` and `[Restores(P)]` give the caller a
trade back to the owner, proved in the callee, so the caller never learns the window's
class. `Plain<T>.Window` returns a `Cached<T>` as a `Store<T>`. `LendViewDispatch` runs the
shared `Update` on it and restores the owner with the update visible. `LendViewDropped`
drops it, and the owner is given back. Negative cases are in `test/diagnostics`
(`Lends*`, `RestoresWithoutLends`). A false `[Restores]` fails in the callee, and leaving it
out makes the clients fail.

Done since: a `virtual` lending method (`translation.md`, R9.27), by option 4 below. A
`[Divergent]` slot returning its root is a `Dv`-guarded knot, which takes the receiver's own
class as `up`. `test/virtual_lending` verifies a dispatched view, a direct call on the
leaf, and a view of a view that re-lends its field.

Still open for SortedSet's `GetViewBetween`:
- a knot whose root is a concrete class (SortedSet), not an `abstract` one;
- a window class whose base has a spatial invariant, or whose constructor chains to `base(…)`;
- a window used as a temporary rather than a local;
- more than one upcast edge.

Blocker for the first item (`test/pulse_facts/VirtualLendFacts.fst`): a `virtual`
method that returns a base-typed window needs a slot that promises a base object. With
today's tables (`slots` → `object` → `slots`), that occurrence is not strictly positive,
and F* refuses it. Composing trades is not the problem: the override's
`_underlying.GetViewBetween` can combine the inner trade with the view's parked state.
Parameterising the slots by the predicate that returned objects satisfy is accepted. What
is missing is the fixpoint `self == owns`. Pulse has no guarded fixpoint for slprops, and
every definition tried so far mentions `owns` again. Options:
1. Stratify by an erased level `k`, so that a level-`k+1` table returns level-`k`
   windows. This needs no axiom, but levels enter the public contracts, which bounds the
   depth of views of views. It would weaken specs.
2. Add a trusted knot next to R9.22's `try_recover`. It states that the base predicate
   is a fixpoint of the parameterised one. It would be a new axiom, so it needs approval.
3. Find an axiom-free encoding built on `later` and `slprop_ref` (Iris-style guarded
   recursion). This is a research study. Its cost would be later credits at each
   dispatch of a returned window.
4. Guard the slot with `Dv`. F*'s positivity check does not look under a `Dv` arrow, so
   a slot may quantify over its own table type. The base predicate is then a
   non-recursive definition after the table, and the knot closes with no axiom.
   `VirtualLendFacts.fst` verifies a dispatched view, and a view of that view dispatched
   again through the table it carries, using only R9.22's `recover`. The cost is
   termination: the computation leaves `Dv` only through `hide_div`, so dispatch through
   such a slot is `stt_div`. Every caller is then a `divergent fn`, with partial
   correctness only. `Dv (stt …)` also passes positivity, but a terminating `fn` cannot
   call it, as the expected failure `view_total` shows. Only slots whose contracts
   mention their own hierarchy's objects need this. Today that is `GetViewBetween`.
   Option 4 is the fallback. Its partiality spreads to every transitive caller.
5. Make `stt` strictly positive upstream (preferred;
   `test/pulse_facts/upstream/`). Mark `stt`'s and `stt_div`'s result type and
   postcondition `[@@@strictly_positive]` in `PulseCore.InstantiatedSemantics` and
   `Pulse.Lib.Core`. This is a two-line interface patch. F* checks the annotation
   against the definitions, so it is not trusted. A false annotation is rejected with
   Error 3, and the patched modules re-verify with full SMT. The underlying
   definition is `unit -> Dv (m …)`, so the check passes through F*'s existing `Dv`
   rule. It adds no assumption beyond the one option 4 already relies on.

   With the patch, an object type may occur in a slot's result and post. The post may
   inspect the returned object only by `match`: projectors and helper functions take the
   table as a non-positive argument. The object type may still not occur in a
   precondition or an argument, or negatively. `TotalVirtualLendFacts.fst` checks all
   of these cases. To avoid a self-referential table, a slot returns either `Same`, a
   value of the receiver's own class whose table the dispatcher reattaches, or
   `Other`, any object. Tables are then ordinary values, dispatch and dispatch on the
   returned object are terminating `fn`s, and a client verifies. `check.sh` checks the
   study against the patched Pulse and confirms that today's Pulse rejects it.

   Remaining design work:
   - classes whose views return each other need their tables bundled per strongly
     connected component;
   - the patch must be accepted upstream.

   If `stt` is redefined without `Dv`, the annotations still check, but only for
   some definitions (`NoDvSttPositivity.fst`):
   - Accepted: a tree with `a` and `post` as uniform parameters, with or without
     `Par`. With `Par`, forked threads need their own unit-result layer;
     `ParamActionTree.fst` is a full candidate with bind, fork and a total step.
     `ForkJoinTree.fst` lifts the unit/emp restriction on forked threads, which
     PulseCore shares today: threads have results and posts, and Par is fork-join.
   - Accepted: a state-passing denotation, if slprop's interpretation is positive.
   - Rejected: today's `Sem.m` with total continuations, because `Par` uses `a`
     non-uniformly as an index.
   - Rejected: CPS or WP encodings.

   Caveat: with `--admit_smt_queries true`, F* 2026.10.25 accepts non-positive
   inductives. Never test positivity in that mode.

Sequencing (`doc/divergence-plan.md`, D4): option 4 lands first, once Palcs has divergent
members, so views are divergent members and only code that dispatches through them is
divergent. Option 5 then makes the same views total. No coercion from `Dv` into `stt` is
used, so both steps also check on a Pulse whose `stt` is total.

### M5. Migrate SortedSet's receiver hierarchy and contracts

**Status: paused after S2c; this round ends at a total-correctness milestone.**
SortedSet keeps `[Exactly]` and its exact-view machinery (R32.13, R32.14). Every verified
member stays a terminating `fn`, with no `[Divergent]` member. What carries forward is the
lending infrastructure, checked on standalone tests: S1 and S2a–S2c (R9.27–R9.27e,
R40.11a).

Why the rest waits:
* **S6 is divergent.** A `virtual` `GetViewBetween` needs a knot slot (R9.27), and today
  that is `stt_div`. It would spread to `IsSubsetOf`, `IsSupersetOf` and their callers.
  Option 5 (strictly positive `stt`) would remove it.
* **M6 is divergent.** Without `[Exactly]`, the set operations test `other is
  SortedSet<T>`, and a type test is `stt_div`. Demanding ownership of the tested object
  does not make it total (`test/pulse_facts/OwnedCastFacts.fst`, `OwnedCastFull.fst`;
  doc/divergence-plan.md). That would leave a choice between `[Divergent]` set operations
  and a sound total type test, which is an open research question.

Resume S3 when option 5 is available, or when partial correctness is accepted for the
members listed above.


Depends on M1-M4 passing independently of the runtime sample.

- Introduce the shared behavioral model/domain established in M0 and prove the
  ordinary-tree and bounded-view projections. Retain the inductive ownership
  proofs as implementation facts.
- Check ordinary and view methods against the shared slot contracts, including
  inherited methods, protected virtual helpers, and explicit base calls.
- Replace public `At = typeof(TreeSubSet)` contract alternatives with the shared
  contract. Keep genuinely implementation-local specifications local.
- Remove reliance on exact-leaf translation and view-body replicas for the
  polymorphic API. Remove concrete view-return tags where general owner-aware
  result contracts now express their purpose.
- Preserve checked view cache/version conditions. Classify each remaining
  condition as a maintained invariant, an error-domain restriction, or an
  unresolved runtime/proof limitation. Do not hide version-collision exclusions
  inside an opaque predicate.

Exit gate: public calls through a `SortedSet<T>` reference returned by a factory
verify for ordinary and bounded implementations, with no view-specific client
annotations. Demonstrate another verified subclass using the same contracts.

**Done (R9.27a, `test/virtual_lending/Concrete.cs`).** A knot is rooted at a concrete
class, which is the shape SortedSet needs. `Set<T>.View()` returns `new Sub<T>(this)`, and
the sealed window `Sub<T> : Set<T>` re-lends. Clients verify by dispatch and through a
view of a view. Three things were established:

1. The window holds its lender at the class's own leaf (`Set__impl`), because a
   TreeSubSet reads `_underlying`'s nodes, version and comparer directly. A subclass that
   shares the representation (R27.57, SortedDictionary's `TreeSet`) is a `Set__impl` and
   may inherit `GetViewBetween`. Any other class passing itself is a type error.
2. The window declares its own `[Model]` over its lent field, and overrides the base's
   `protected virtual` `[Model]` as the forgetting function (R9.21d). Keeping inherited
   fields in step with the lender does not work: the copy is stale after a re-lend.
3. No change to Flatten was needed for (2). The existing R9.21d path already admits it.

**Staged remainder.** Each stage is a separate commit and is checked against
`samples/dotnet-runtime/pal/SortedSet` before the next.

- **S1. A knot may throw. Done (R9.27b, R19.2a, `test/virtual_lending/Throwing.cs`).**
  The knot slot's result is the exception sum, and the trade is only on the normal
  outcome. On the raise, the receiver is given back at `raised_owner`. Raising
  dispatched calls with live local ownership now go through a checked dispatcher
  `__outcome` adapter. This was a gap for every raising virtual call, not only knots.
- **S2. A region-owned lender.** SortedSet's invariant is
  `SortedSetOwnership.Owner(root, ownershipState, …)` (R32.10). The window must hold the
  lender's region whole while lent and give it back with the lender's model changed only
  as the window's own model says. Prove this first on a tiny region-owned `Set` in
  `test/virtual_lending`, then check that the R32.13/R32.14 view facts (`ViewRoot`,
  `SpecCoherent`) carry over as the window's invariant over its lent `SortedSet__impl`.
  - **S2a. Done (R9.27c, `test/virtual_lending/Region.cs`)** for a `[Region]`-owning
    lender: re-lend and restore handle the window's inherited, unused region, and a
    region-owning hierarchy has no dispatched share/gather.
  - **S2b. Done (R9.27d, `test/virtual_lending/Spatial.cs`)** for a lender whose
    ownership is a spatial `[Invariant]` over a ghost state, as SortedSet's is:
    * A window does not inherit its base's invariants.
    * A window's constructor may run a body (R22.9), as `TreeSubSet`'s does.
    * The window releases what its inlined base constructor built.
  - **S2c. Done (R9.27e, R40.11a, `test/virtual_lending/SpatialAlias.cs`)** for a
    window whose inherited pointer aliases the lender's storage:
    * The window re-reads the pointer from the owner. It is not a window invariant,
      because a re-lent owner can come back with another root. This is the
      `VersionCheck` design question for S3/S4.
    * The window reads the lender's cell by leasing `class_L__impl__inv` through
      lemmas over the leaf, which are named by `[SpecType]` structs.
    * `[Plain]` references may cross slots.
- **S3. Shared behavioural root model.** The root's public observations (`SpecItems`,
  `SpecComparer`, `SpecCount`, `SpecVersion` and the §37 range observations, which are
  already virtual) become the shared model. `SortedSet__impl` forgets its tree model
  to it; `TreeSubSet` forgets its filtered view to it. The model refinements
  (strictly sorted, count = size) are restated on the shared model.
- **S4. Rewrite the `At = typeof(SortedSet<>)` / `At = typeof(TreeSubSet)` alternatives**
  (75 clauses) as single shared contracts, e.g. "throws `ArgumentOutOfRange` exactly
  when the item is outside `SpecRange`", where an unbounded set's range is everything.
  Implementation-local facts (node shapes, `_rootLevel`) stay on the leaves.
- **S5. Every member is a slot.** After the R9.21 split, each non-virtual SortedSet
  method is a slot plus a replica in TreeSubSet (about 100). Measure the verification
  cost. If it is too high, keep non-virtual members as non-dispatched functions over
  the shared model. They call the slots, which C# does too, since they are written
  against `this`.
- **S6. Divergence.** `GetViewBetween` becomes `[Divergent]` (R9.27 knot). Its callers
  `IsSubsetOf`, `IsSupersetOf` and `IsProperSupersetOf` (and their callers) become
  `[Divergent]` until option 5 lands. List them in `IMPROVEMENTS.md`.
- **S7.** Drop `[return: Exactly(typeof(SortedSet<>.TreeSubSet))]` and the R32.13
  exact-view machinery for SortedSet, then rerun the sample and compare its report with
  the pre-M5 baseline.

### M6. Generalize enumerable inputs and verify excluded fallbacks

Depends on M5 and the enumerable bridge from M4.

- Remove `[Exactly(typeof(SortedSet<>))]` from both collection constructors and
  the ten remaining helper/bulk/comparison parameters listed in
  `samples/dotnet-runtime/pal/SortedSet/IMPROVEMENTS.md`.
- Use `Pal.Contents(input)` for the source sequence. Require SortedSet-specific
  information only after the actual runtime type test establishes it.
- Retain the clone/merge fast paths and materialize/enumerate fallback paths.
  Remove `Pal.Unreachable()` only where formerly restrictive preconditions made
  a legitimate runtime path unreachable; prove the newly reachable code.
- Give `RemoveAllElements` and `ContainsAllElements` functional contracts and
  check their implementations. Audit the other fallback dependencies rather
  than assuming these are the only unannotated helpers.
- Remove same-comparer preconditions used merely to force a fast path. For
  comparer `Equals`, state and use the necessary semantic agreement explicitly;
  do not silently assume it implies identical comparer objects/models.
- Expose self-aliasing requirements explicitly. Verify supported self-calls using
  a resource contract that owns the receiver once, not two incompatible copies.
  If that needs additional general alias support, make it an explicit dependency,
  not an undocumented exception to this milestone's coverage.

Exit gate: implementation-backed clients exercise both sides of the actual
type/comparer tests, with no replacement exact-type assumption.

## Standalone acceptance tests

Use small non-tree examples, independent of `samples/dotnet-runtime`.
Extend the existing hierarchy, borrowed-owner, enumerable-protocol, and
unit-reference harnesses; introduce focused `test/` directories where needed.
Proposed directory names below are not existing test commands.

| Area / proposed suite | Positive witness | Required negative control |
| --- | --- | --- |
| `generic_hierarchy`: substitution | Two-parameter base, renamed/reordered derived parameters, closed instantiations; generic input/result | Wrong model projection or cross-instantiation evidence is rejected |
| Generic storage evidence | A generic owned container behind a base reference retains its equality interpretation | Refolding/packing with inconsistent evidence fails |
| Recursive representation | A base implementation owns a private linked structure through an inductive predicate | Packaging without a node's ownership or with a duplicated node fails |
| Behavioral substitutability | One base client uses two different leaf representations | Override that needs a stronger precondition or violates the base postcondition cannot be installed |
| Shared contracts | Inherited receiver frame, return value, and declared exceptions all survive dispatch | An override violating an inherited frame or exception contract fails |
| `resource_dispatch`: arrays and results | Virtual copy/update, `out` result, and newly owned result | Lost array ownership, duplicate returned ownership, and incorrect output contents fail |
| Exceptional resources | A dispatched operation updates state and throws, with a checked caller catching it | Missing owner restoration or an out-of-contract exception fails |
| Permissions | Supported read sharing and full-permission mutation | Mutation with insufficient permission and duplicated cache ownership fail |
| `hierarchy_dispatch`: call selection | Nonvirtual base method calls an override; override calls `base.M()` | Wrong dispatch trace fails the client proof and runtime comparison |
| Construction | Constructor chaining initializes one object with the correct inherited state | Wrong initialization/model correspondence fails |
| Casts and identity | Base/interface references, successful/failed casts, and preserved object identity | Unknown subtype must not be classified as disjoint; invented base ownership fails |
| Separate units | Base and client verified before adding a new implementation unit | Existing client cannot rely on the current list of leaf classes |
| `borrowed_hierarchy`: views | A window with its own cache and an underlying owner's resource crosses a base-typed boundary | Wrong owner/projection or stale-cache correspondence fails |
| View domains | Ordinary insertion and bounded insertion implement the same domain-aware contract | Subtype silently excludes a base-admitted input |
| Resource-producing iterators | Base factory, MoveNext/Current, partial Dispose, and source restoration | Wrong yielded contents, premature Current, duplicate cursor, or missing reclamation fails |
| Enumerable interface | Both ICollection copy path and enumerable-only traversal reach the same abstract contents | Bad Count/CopyTo/enumeration correspondence fails |
| Self-aliasing | A self-operation follows its real branch while owning the object once | Duplicating the same mutable owner is rejected |

Every positive witness must check actual implementation bodies and the calling
client, not only a slot signature. Negative tests must first have a successful
positive implementation closure, then fail for the intended contract/resource
obligation in an isolated output/cache. A parse error, missing module, stale
positive artifact, or unrelated frontend failure is not an acceptable proof
negative. Use frontend negatives only for explicitly unsupported syntax/shapes.

Stock-C# compilation checks erasure. Small runtime comparisons check dispatch
traces, casts, exception selection, and identity; they complement, not replace,
the functional and ownership proofs. Test at least integer and reference-element
instantiations where relevant.

## SortedSet integration matrix and reporting

### Client proofs are a specification-adequacy gate

Checking method implementations against their own specifications is not enough.
Also verify ordinary client programs using only public contracts and logical
contents, without tree-node facts, representation invariants, or implementation
ownership lemmas. The contracts must let callers prove useful, exact results.

Require these implementation-backed client scenarios:

- Create an empty set and prove its contents are empty.
- Insert out of order (for example 3, 1, 2), prove each return value, and prove
  the exact resulting sequence `[1, 2, 3]`, not just a count bound or membership
  of the inserted item.
- Insert a duplicate and remove an absent item; prove the false return values
  and preservation of the entire contents.
- Remove a present item, prove the true return value and the exact remaining
  contents, and check agreement with `Count` and `Contains`.
- Reinsert a removed item, then remove all elements and prove the set is empty
  again, including an unsuccessful removal from the empty set.
- Compose a constructor/factory and a separately verified update helper. The
  caller must prove its next operation and final assertion from their exported
  postconditions, without unfolding either helper's implementation.

`samples/dotnet-runtime/pal/SortedSet/ClientRegression.cs` is the initial
ordinary-set witness. Its proofs use the existing public contracts and checked
sequence-search lemmas, without strengthening the SortedSet specifications.
Run `make -j12 -C samples/dotnet-runtime/pal/SortedSet clients` for the
implementation closure, client proofs, and false-claim controls; the `runtime`
target also executes the round-trip client under stock C#.
These initial clients use the current ordinary-set translation, not M5's
polymorphic hierarchy. Retain them through the migration. Add analogous base-typed
and bounded-view clients in M5, proving both view contents and the corresponding
backing-set updates while preserving elements outside the view. Add enumerable
constructor clients in M6, proving exact contents after sorting/deduplication.
Exercise custom comparer equivalence with distinguishable representatives:
do not mistakenly specify object equality when the API uses comparer equality.

Require negative controls that change a claimed remaining element or treat a
duplicate insertion as successful. The corresponding client proof must fail.
If a client needs a stronger specification, strengthen it and verify the actual
implementation; do not assume the missing fact in the client or reduce the
assertion to fit an inadequate contract. Checked, reusable logical sequence/set
lemmas are acceptable; representation-specific lemmas are not client obligations.

### Coverage matrix

Check ordinary receivers, bounded receivers held through base references, and a
separately verified subclass. Cross them with exact sets, different-comparer
sets, Lists, arrays, bounded views, and enumerable-only inputs as applicable.
Exercise empty inputs, duplicates, out-of-range items, early exits, and supported
self/overlapping-owner cases. A factory with an abstract/base result must suffice;
fresh-allocation exactness must not be the only way clients verify.

Retain the public range-regression client, its removed-guard negative,
the 256-element true/false clients, and the stock runtime fallback checks.
Run the complete SortedSet dependency gate, including SortedDictionary consumers
and affected collection units, after targeted gates pass.

Maintain a coverage table with:

- Public method and supported receiver/input domains.
- Preconditions excluding definite exceptions versus remaining proof restrictions.
- Normal/exceptional contracts, implementation closure, and aliasing coverage.
- Remaining unannotated methods and excluded branches.
- Remaining exact/view-specific annotations and their justification.

Do not equate admission-free modules with complete API coverage. No completion
claim while valid input/receiver cases remain excluded without being listed.

## Validation and review checkpoints

Use `test/verify.mk` for stock compilation and dependency-driven verification,
`test/pulse_facts/Makefile` for the foundational studies, and the existing
positive/negative harness patterns. Run independent modules with bounded
`make -j` parallelism. Integrate new suites into normal discovery, negative-test
targets, editor configs, C# project wiring, and separate-unit manifests.
Preserve unrelated worktree changes when regenerating project files.

After each compiler milestone, run its targeted tests plus the existing
`shape_hierarchy`, `deep_hierarchy`, `open_class`, borrowed-owner, and enumerable
regressions it affects. Before declaring integration complete, run the root
build/test gates, source-erasure/runtime checks, trust-boundary and genericity
checks, diagnostics, provenance, module references, and configuration checks.
Do not add admissions, increase trust, or skip SMT to make a gate pass.

Suggested review groups, committed in dependency order:

1. Translation rules and foundational Pulse studies.
2. Generic hierarchy IR/evidence and value dispatch, with standalone tests.
3. Resource/exception slot contracts, with standalone tests.
4. Inheritance/cast/separate-unit semantics, with standalone tests.
5. Borrowed hierarchy and enumerable/iterator integration, with standalone tests.
6. SortedSet common model, receiver hierarchy, and removal of view-specific public
   contract alternatives.
7. Constructor generalization, then small orthogonal groups of bulk/comparison
   methods and newly verified fallback helpers.
8. Final coverage documentation and removal of obsolete workaround paths where
   no remaining client depends on them.

Do not delete general capability or borrowed-owner libraries merely because
SortedSet stops using a restricted adapter path. Remove or redirect the obsolete
path only with its remaining users accounted for.

This is a compiler-and-proof architecture project, larger than the earlier
estimate for removing a single constructor parameter restriction. M0-M4 are
explicit prerequisites to the full migration, not incidental cleanup inside a
SortedSet patch.
