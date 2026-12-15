Specifications, lemmas, and ghost code
========================================

A verified C# file holds two kinds of code. *Program code* runs. *Ghost code*
exists only for the proof: specification functions, lemmas, ghost parameters
and values, and proof statements such as ``Pal.Invariant`` and ``Pal.Assert``.
palcs checks both, but ordinary builds discard the ghost code:

* ``[Spec]`` functions are meant for contracts and other ghost code, and
  ``[Lemma]`` methods are ``[Conditional("PAL")]``, so compiled programs
  never run them.
* ``Pal.*`` proof statements and lemma calls are conditional, so C# drops the
  call *and its arguments* when ``PAL`` is undefined.
* ``Ghost<T>`` is an empty struct. Passing one costs nothing, and
  reading its ``Value`` at run time throws.

This chapter introduces each kind of ghost code with small, checked examples
from the repository's tests. :doc:`worked-sort` and :doc:`worked-petstore`
then use them at a larger scale.

Specification functions
-----------------------

A ``[Spec]`` function is a pure, mathematical definition for use in contracts.
Its body is ordinary C#, which palcs translates into an F* definition. From
``test/sum_array/SumArray.cs``:

.. literalinclude:: ../test/sum_array/SumArray.cs
   :language: csharp
   :start-at: [Spec(Recursive = true)]
   :end-at: int.MinValue <= SumUpTo(s, k)
   :dedent: 4

Inside a ``[Spec]`` function, ``int`` means an unbounded mathematical integer,
and both ``T[]`` and ``Seq<T>`` mean a sequence. ``SumUpTo`` cannot overflow,
which is why ``SumsFit`` can say what it means for the *program's* sums to fit
in an ``int``. A recursive specification needs ``Recursive = true`` and a
``[Decreases]`` measure, so that F* accepts it as a total function.

Contracts may call ``[Spec]`` and ``[Lemma]`` methods but never program
methods, because a program method may have side effects. To describe what a
program method computes, define a ``[Spec]`` model and state the relation in an
``[Ensures]``, as ``Sum`` does with ``SumUpTo``.

Lemmas: proof steps you call
-----------------------------

The SMT solver behind F* is good at arithmetic and at facts that follow
directly from what it already knows. It is deliberately cautious about two
things: unfolding recursive definitions, and instantiating quantifiers or
general theorems. A *lemma* supplies such a fact at the point it is needed.

In palcs a lemma is a ``void`` method marked ``[Lemma]``. Its ``[Requires]``
and ``[Ensures]`` are the theorem, and calling it applies the theorem to the
call's arguments. Unlike a ``[Spec]`` function, a lemma's parameters keep
their program types, since it talks about values the program holds: an ``int``
parameter is a 32-bit integer, and ``SpecInt`` is unbounded. Always mark
lemmas ``[Conditional("PAL")]`` so that ordinary builds drop every call.

There are three ways to prove a lemma.

**Let the solver prove it.** If an empty body suffices, palcs asks F* to prove
the contract with no further help. The sum example needs one unfolding of
``SumUpTo``:

.. literalinclude:: ../test/sum_array/SumArray.cs
   :language: csharp
   :start-at: [Lemma]
   :end-at: public static void SumUpToStep
   :dedent: 4

The loop calls it in every iteration, just before the addition (see
:doc:`arrays`). Inside the lemma, the solver unfolds ``SumUpTo`` once and
proves the equation. Inside the loop, where the solver does not unfold the
recursive definition, the call supplies the equation instead. Most
lemmas in the repository's examples are like this: a small, precisely stated
fact, proved automatically when stated separately.

**Call an F* lemma.** Some facts need a real proof, by induction or by a library
theorem. ``[PulseBody]`` supplies the lemma's proof as F* text. From
``test/lemma_call/LemmaCall.cs``:

.. literalinclude:: ../test/lemma_call/LemmaCall.cs
   :language: csharp
   :start-at: [Lemma]
   :end-at: public static void SetAtSelfIsIdentity
   :dedent: 4

Writing back the element just read leaves a sequence unchanged, but proving
two sequences equal needs extensionality, which the solver does not apply on
its own. The body calls the F* standard library's ``Seq.lemma_eq_intro``. In
the text, ``$(s)`` stands for the translation of the C# parameter ``s``. Since
``i`` keeps its program type ``Int32``, the text converts it to a
mathematical integer with ``I32.v``. palcs checks that the F* text proves
the C# contract, so a ``[PulseBody]`` is a proof, not an assumption. The
caller applies it like any other method:

.. literalinclude:: ../test/lemma_call/LemmaCall.cs
   :language: csharp
   :start-at: public static void Touch
   :end-at: a[i] = v;
   :dedent: 4

palcs's support library, ``Pulse.Lib.CSharp.*`` in the repository's
``pulse/`` directory, contains general lemmas for exactly this use. The
insertion-sort example's permutation step is one of them. When the library
does not have the fact you need, write it in your own F* module, as described
below.

**Assume it.** ``[Admit]`` accepts the lemma's contract without proof. palcs
reports a warning for every admitted lemma, because a false admitted lemma
makes every proof that uses it meaningless. Use ``[Admit]`` while developing a
proof, to check that the rest of the proof works if the lemma holds, and then
remove it.

``Pal.Assert(p)`` is the lightest proof step: it asks the solver to prove
``p`` at that point and then adds ``p`` to what the solver knows. An
assertion often helps by stating an intermediate fact the solver would not
think to derive.

Lemmas in your own F*
---------------------

A lemma's ``[PulseBody]`` may call any F* or Pulse module that the
translation can see. ``[assembly: IncludePulseFile("M.fst")]`` copies an F*
module from beside the C# file into the translation, and palcs checks it
along with the generated code. The pet store's ``Db.cs`` exposes its model's
theorems like this:

.. literalinclude:: ../demo/petstore/Verified/Db.cs
   :language: csharp
   :lines: 77-81
   :dedent: 4

The F* side is an ordinary lemma in ``PetStoreModel.fst``, proved there by
whatever means suit it: induction, library lemmas, or calculation. C# code
calls ``ModelLemmas.StockLeReceived(d, p)``. Because the F* module is a real
file, your editor and F*'s interactive mode can check it while you work on
it. :doc:`extending` describes the other ways to bring F* and Pulse
definitions into C#.

Re-bracketing a list
--------------------

A method that appends in several steps often leaves a list-valued resource holding
``(c @ a) @ b``, where its contract says ``c @ (a @ b)``, or ``c @ f x @ f y``
where the contract says ``c @ f (x @ y)``. The solver can prove these equal, but it
has to find the right instances of ``append_assoc`` and of ``f``'s distributing lemma
among everything in context, and that search gets expensive, or does not end, as the
number of parts grows.

``Pulse.Lib.CSharp.ListCanon.canon`` is an F* tactic that proves such an equation by
computing instead. It reduces both sides to a normal form, using that append is
associative, that ``[]`` is its unit, and that a function with a law
``f (x @ y) == f x @ f y`` can be pushed through append. The sides are equal when the
normal forms are. It issues no solver query. The library ships the laws for
``List.map`` and ``List.concatMap`` (``map_append`` and ``flatMap_append``). For your
own function, state its law once and tag it with ``[@@LC.canon_law]`` (``LC`` is
``Pulse.Lib.CSharp.ListCanon``), or name it in a single call, as ``canon [`%law]``.
``canon [`%f]`` unfolds a definition first. This mirrors ``@[simp]`` and ``simp [h]``
in Lean:

.. literalinclude:: ../test/pulse_facts/ListCanonFacts.fst
   :language: fstar
   :start-at: let enc (xs
   :end-at: by (LC.canon [`%member])

``canon`` decides equality up to those laws; it does not close goals. ``x @ y == y @ x``
is rejected, because append is not commutative, and so is an equation that needs a law
it was not given. It does not handle laws with premises, laws that change the element
type, or equations between literals such as ``['a'] @ ['b'] == ['a'; 'b']``. The
`design notes <https://github.com/FStarLang/pal-csharp/blob/main/doc/list-canon.md>`_
explain why it is built this way and what it depends on in F*.

``Pulse.Lib.CSharp.ListReshape.reshape`` applies it to the content of a resource, in a
ghost statement. It takes any function from the list to an ``slprop``, the names to give
``canon``, and the list the resource should hold:

.. literalinclude:: ../test/pulse_facts/ListCanonFacts.fst
   :language: fstar
   :start-at: /// A predicate in the shape of a writer's
   :end-at: }

A wrong target is rejected. Pulse reports it as a failed pure property, with the
equation it could not prove; the tactic's own message appears only when the equation is
checked outside Pulse.

Ghost parameters and ghost values
---------------------------------

Some contracts need to name a value that the program does not hold. For
example, a linked list's elements are a mathematical list that no C# variable
contains. A ``Ghost<T>`` parameter names such a value. From
``test/list_cursor/Walks.cs``:

.. literalinclude:: ../test/list_cursor/Walks.cs
   :language: csharp
   :lines: 42-46
   :dedent: 4

``Chain.Whole(head, xs)`` says that ``head`` owns a chain of cells holding the
list ``xs``. The parameter is erased: in Pulse it becomes an implicit
argument, which the verifier infers at each call from the caller's ownership.
C# callers omit it, so ``Walks.Count(head)`` is an ordinary call. A few rules
follow from this design:

* Ghost parameters come last and default to ``default``, so callers can omit
  them.
* In contract strings, refer to the parameter by name (``xs``). In C# proof
  statements, such as ``Pal.Invariant``, write ``xs.Value``. Both denote the
  same ghost value.
* The verifier can infer a ghost argument only from an ownership clause, such
  as ``Chain.Whole(head, xs)``. A method whose ghost parameter appears only in
  pure facts cannot currently be called from translated code.

A *ghost local* records a value for later use in the proof, typically the
state before an update. From ``test/collections_hashing/Search.cs``:

.. literalinclude:: ../test/collections_hashing/Search.cs
   :language: csharp
   :start-at: public static void SetFirst
   :end-at: Pal.Assert(Pal.Contents(a) == expected.Value);
   :dedent: 4

``Pal.Proof`` is a constant ``null``, so in ordinary builds ``?.`` skips the
call and the local is ``default``. The expression passed to ``Snapshot`` is
therefore never evaluated at run time. palcs rejects the shorter
``Ghost<Seq<int>> before = Pal.Contents(a);``, because C# would evaluate the
initializer when the program runs. Snapshots are immutable, so you cannot
reassign them.

Ghost functions: lemmas that move ownership
-------------------------------------------

A lemma may also mention *ownership*: a clause of type ``SlProp``, such as
``Chain.Whole`` above. ``SlProp`` is the C# name, in the ``PalLang``
namespace, for Pulse's ``slprop``, and ``*`` on it translates to Pulse's
``**``. Such a lemma consumes the resources in its
``[Requires]`` and produces those in its ``[Ensures]``. palcs emits it as a
Pulse ``ghost fn`` rather than an F* lemma. It costs nothing at run time,
yet it changes how the proof views memory. The list-walking loop uses one
ghost function per step: ``Start`` splits the chain into an empty prefix and
the whole remainder, ``Open`` exposes the next cell's fields, and
``Advance`` moves that cell from the remainder to the prefix:

.. literalinclude:: ../test/list_cursor/Cell.cs
   :language: csharp
   :lines: 188-197
   :dedent: 4

Like every lemma, a ghost function is ``[Conditional("PAL")]``, so C# drops
its calls from ordinary builds. Each ``[PulseBody]`` names a ``ghost fn`` in
``CellSeg.fst``. That file
defines a list-segment predicate and proves each step in Pulse. The loop
itself is plain C# plus lemma calls:

.. literalinclude:: ../test/list_cursor/Walks.cs
   :language: csharp
   :start-at: ChainProof.Start(head, xs);
   :end-at: return i;
   :dedent: 8

The first two invariant clauses are ownership: the walked prefix and the
remaining suffix, both described by the loop counter ``i``. A loop invariant
may combine ownership clauses with ordinary facts. Writing ``[SpecOp]``
predicates and their ghost-function lemmas is the most advanced use of palcs.
Do it when no built-in ownership form describes your structure; see the
complete files in ``test/list_cursor``.

Ghost state
-----------

palcs offers three kinds of ghost state:

* **An object's model.** A ``[Model]`` (see :doc:`objects`) is computed from the
  fields, so it adds no storage, yet clients reason about it as the object's
  abstract state.
* **Ghost parameters and snapshots**, as above. They are immutable values.
* **Ghost state defined in F*/Pulse.** Proofs sometimes need state that is not a
  function of the program's fields: a history of past states, a permission
  to perform a step later, or a counter shared by concurrent clients. Define
  it in a Pulse module and expose it through ``SlProp`` predicates. The pet
  store keeps a monotonic history of database states this way, so that a
  receipt proves that its transition really happened.

palcs has no ghost fields and no mutable ghost locals in C#. A
``Ghost<T>`` field is rejected (``PALCS0531``), and snapshots cannot be
reassigned. When a proof needs mutable ghost state, it belongs in F*/Pulse.
