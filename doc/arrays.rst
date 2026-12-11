Arrays, loops, and borrowed windows
========================================

``Contents(a)`` is a ghost sequence describing an array's elements.
``Seq<T>`` and ``SpecInt`` are specification types, not runtime collections
and integers. State the whole result sequence, or quantify over its elements,
when a contract needs to say what changed and what stayed the same.
For a complete nested-loop correctness proof, see :doc:`worked-sort`.

Summing an array
----------------

``test/sum_array/SumArray.cs`` defines the mathematical result recursively:

.. literalinclude:: ../test/sum_array/SumArray.cs
   :language: csharp
   :lines: 14-18
   :dedent: 4

The program adds into an ``int``, so *every prefix sum*, not just the final sum,
must fit. The specification makes that requirement explicit:

.. literalinclude:: ../test/sum_array/SumArray.cs
   :language: csharp
   :lines: 25-29
   :dedent: 4

A lemma exposes one step of the recursive definition:

.. literalinclude:: ../test/sum_array/SumArray.cs
   :language: csharp
   :lines: 35-39
   :dedent: 4

palcs checks this lemma's contract in Pulse; its empty C# body is not an
assumption. ``Conditional("PAL")`` erases calls to it from ordinary builds.
:doc:`ghost` explains lemmas and other ghost code in more detail.
The implementation then uses the lemma at each iteration:

.. literalinclude:: ../test/sum_array/SumArray.cs
   :language: csharp
   :lines: 41-58
   :dedent: 4

The invariant explains the accumulator as the sum of the processed prefix.
It also carries the bounds and the no-overflow precondition into the loop.
The body cannot rely on an enclosing precondition unless the invariant keeps
the fact available.

Put ``Pal.Invariant`` calls first in a loop body. A simple counted ``for`` loop
has an inferred termination measure; otherwise write ``Pal.Decreases(m)``.
The measure must be nonnegative and decrease on every relevant path.
``break``, ``continue``, and loop returns have support, but their exit facts
may need explicit invariants; see the annotation reference.

Borrowing a span
----------------

From ``test/array_view/ArrayViews.cs``:

.. literalinclude:: ../test/array_view/ArrayViews.cs
   :language: csharp
   :lines: 159-169
   :dedent: 4

Creating a window borrows ownership from its parent. While ``inner`` is live,
the caller cannot also use the lent ownership through ``outer`` or ``a``.
``Pal.Restore`` ends the borrow explicitly, innermost first, and returns the
updated contents to the parent. It is an erased proof step, not a runtime copy.
``ReadOnlySpan<T>`` supplies a read-only permission from its type.

C# forbids capturing a span in a lambda. For a quantified loop invariant,
define a ``[Spec]`` predicate over ``Seq<T>`` and pass ``Pal.Contents(span)``
to it, rather than capturing the span inside ``Pal.Forall``.

Sharing read access
-------------------

An ordinary array parameter requires exclusive ownership. A
``[Frac("p")] int[]`` parameter takes a read-only fraction instead.
Give two such parameters different permission names. To pass one array to both,
write ``Pal.Share(a)`` before the call and ``Pal.Gather(a)`` afterwards.
Gathering restores full ownership, allowing mutation again.
``test/frac_alias`` has complete array and object examples.
