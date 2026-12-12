Limitations and trust
=====================

What a result means
-------------------

A successful check establishes the emitted Pulse contracts under their
preconditions and the assumptions of the dependency closure. It does **not**
establish that arbitrary application callers satisfy those preconditions,
that the contracts describe the intended behavior, or that every aspect of
the CLR is modeled.

palcs remains experimental. Regression proofs and comparisons with executed
C# provide evidence for specific fragments, not a proof of semantic preservation
for every accepted program. The
`soundness campaign <https://github.com/FStarLang/pal-csharp/blob/main/doc/soundness-campaign.md>`_
is the current account of repairs, residual assumptions, and untested areas.
The older soundness audit, ``doc/soundness-audit.md``, is historical, not a
soundness certificate.

Language and project boundary
-----------------------------

The following are practical boundaries, not a complete list of diagnostics:

* **Not a project verifier.** The CLI takes source files, not a solution or
  project, and does not import arbitrary package references or build settings.
  Calls outside that compilation need an explicitly supported binding; a BCL
  method being available to C# does not mean palcs models it.
* **Not all C# polymorphism.** Unconstrained generic methods and supported
  generic classes work. Constrained type parameters and general C# interface
  declarations/implementations are not supported. Specialized library bindings
  are not general interface support.
* **Restricted control flow.** Ordinary loops and constant-label ``switch``
  statements work. ``goto case``, guarded/pattern switch labels, and early
  switch-section exits are refused. Exception verification has a restricted
  ``[Throws]``/``try``/``catch`` model; ``finally`` and returns inside ``try``
  are not supported. This is not a model of every CLR exception.
* **Restricted storage and aliasing.** Ordinary value structs cannot own
  arrays or objects and cannot have user-written constructors. Static mutable
  state is outside the ordinary per-object model. General shared mutable
  object graphs need explicit ownership modeling; automatic recursive ownership
  has shape restrictions.
* **Spans are borrows.** End them with ``Pal.Restore``; do not use the owner's
  lent resource simultaneously. ``stackalloc``, span reassignment, and
  span-typed returns are outside the supported span model.
* **Not a general numeric/runtime model.** Ordinary integer operations require
  absence of overflow; wrapping operations and modular casts are distinct.
  Potentially overflowing checked narrowing conversions and reordered named
  arguments are refused. Floating-point/decimal support is specialized and
  partial, not full IEEE/CLR arithmetic verification. There is no general
  asynchronous or concurrent C# verification workflow.

The :doc:`worked-petstore` case study models concurrent database transactions
explicitly in Pulse and binds C# operations to that model. It does not remove
the general concurrency limitation or verify the web framework and SQL engine.

Some library-verification features work only in the annotated-only translation
mode used by the samples. For example, collection enumerators, setters, and
selected framework calls have dedicated translations; their presence in a
sample does not imply support for arbitrary iterators, properties, or delegates.
Consult a matching regression example before expanding a verification boundary.

Proof obligations are work
--------------------------

You supply functional contracts, class models, loop invariants, and measures
that are not inferred for a simple counted loop. You may also need explicit
sharing, borrow restoration, or lemmas. SMT automation can fail or time out on
a true statement. A timeout is not a counterexample, and an unproved statement
is not permission to assume it.

Trust extensions and library assumptions
-----------------------------------------

Review these separately from whether the prover exits successfully:

* ``Pal.Assume`` and ``[Admit]`` bypass proof obligations. User-supplied Pulse
  and specification bindings can add assumptions too.
* ``[Implements]`` proves the contract of a supplied Pulse term rather than the
  C# body; their agreement is trusted and reported by ``PALCS0904``.
* The hierarchy encoding trusts a dynamic recovery primitive. The platform
  size assumption, generic empty-array allocation, and LINQ sorting also have
  residual assumptions or admitted implementations.
* Comparer, equality, hash, and delegate models can assume laws, purity,
  determinism, or termination that arbitrary C# implementations do not satisfy.
  Opaque object, type, decimal, null, and identity bindings are not a complete
  executable CLR.
* F*, Pulse, their primitives, the solver, and the translation/runtime boundary
  remain part of the trusted computing base.

The repository tracks sensitive support sources in
``doc/trusted-sources.sha256``. This is a review tripwire, not a proof that
all assumptions are consistent. Checking a support implementation does not
remove assumptions it explicitly contains.
