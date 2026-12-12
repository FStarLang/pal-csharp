Worked example: insertion sort
========================================

This proof combines a familiar algorithm with two independent requirements:
the output is sorted, and it contains exactly the input elements, including
duplicates. The interesting step is not a comparison: it is describing the
array while one element is temporarily held in a local variable.

The chapter uses the ingredients introduced earlier: loop invariants over
arrays (:doc:`arrays`), ``[Spec]`` predicates, and one ``[Lemma]`` whose proof
is a call into an F* library (:doc:`ghost`). Read those first if they are new.
It also uses two built-in specification functions over sequences:
``IsPermutation(s1, s2)``, which holds when ``s2`` is a reordering of ``s1``
(every value occurs equally often in both), and ``SetAt(s, i, v)``, which is
``s`` with element ``i`` replaced by ``v``. ``SetAt`` writes nothing: it names
a sequence that the proof wants to discuss.

The complete source is
:download:`InsertionSortSorted.cs <../test/insertion_sort_sorted/InsertionSortSorted.cs>`.
From the repository root, after building the tools and support library:

.. code-block:: bash

   make -C test/insertion_sort_sorted

The command compiles the C# and verifies the generated modules. All
specification functions, the lemma binding, and the implementation are in
that one file.

State both requirements
------------------------

.. literalinclude:: ../test/insertion_sort_sorted/InsertionSortSorted.cs
   :language: csharp
   :lines: 56-59
   :dedent: 4

Sortedness alone would permit replacing every element with zero. Permutation
alone would permit leaving the input untouched. Their conjunction specifies
sorting, while the length clause supplies a useful explicit bound.

``Sorted`` compares all pairs in a half-open interval:

.. literalinclude:: ../test/insertion_sort_sorted/InsertionSortSorted.cs
   :language: csharp
   :lines: 18-21
   :dedent: 4

The bounds are in the implication, not preconditions of ``Sorted``. The
predicate remains meaningful when an interval is empty or extends past the
end of the sequence. That matters for an empty input: the outer counter starts
at 1 even when the array's length is 0.

Grow a sorted prefix
---------------------

.. literalinclude:: ../test/insertion_sort_sorted/InsertionSortSorted.cs
   :language: csharp
   :lines: 61-70
   :dedent: 8

At the top of an outer iteration, ``[0, i)`` is sorted and the whole array is
a permutation of the original. The loop condition gives a valid next element
``a[i]``. The body saves it in ``key``, shifts larger elements right, and
finally writes ``key`` into its insertion position. The counted ``for`` loop
has an inferred termination measure.

Describe the hole
------------------

The inner loop regards ``j + 1`` as a *logical hole*. The array still has a
value there; the proof temporarily ignores it because ``key`` is being held
outside the array.

For example, inserting 2 into ``[1, 4, 5, 2]`` first shifts 5 right. The
physical array becomes ``[1, 4, 5, 5]``: it is **not** a permutation of the
input. Filling the hole at index 2 with the saved key gives the virtual array
``[1, 4, 2, 5]``, which is. After shifting 4, the virtual array is
``[1, 2, 4, 5]``.

Two helper predicates describe the ordering around that hole:

.. literalinclude:: ../test/insertion_sort_sorted/InsertionSortSorted.cs
   :language: csharp
   :lines: 24-34
   :dedent: 4

``AllAbove`` puts the saved key below the shifted run. ``Dominated`` puts
every element of the left run below every element of the right run.

Here is the complete inner invariant:

.. literalinclude:: ../test/insertion_sort_sorted/InsertionSortSorted.cs
   :language: csharp
   :lines: 72-86
   :dedent: 16

The two sorted runs are ``[0, j + 1)`` and ``[j + 2, i + 1)``. Together
with ``AllAbove`` and ``Dominated``, they say enough to reconnect the runs
when the hole is filled. The permutation clause is about
``SetAt(Contents(a), j + 1, key)``, the *virtual* array, not the physical one.
``j + 1`` is also the inner loop's decreasing, nonnegative measure.

Justify one shift
------------------

Each shift moves an element, and the solver cannot see on its own that a
shift preserves the permutation of the virtual array. That fact is a small
theorem about sequences, so the proof states it as a lemma (see
:doc:`ghost` for lemmas in general):

.. literalinclude:: ../test/insertion_sort_sorted/InsertionSortSorted.cs
   :language: csharp
   :lines: 45-51
   :dedent: 4

Read the contract with ``s = Contents(a)``. Before the shift, the virtual
array is ``s`` with ``x`` (the saved key) in the hole at ``j + 1``. The shift
copies ``s[j]`` into ``j + 1``, and the hole moves to ``j``. The new virtual
array is that sequence with ``x`` at ``j``. The two virtual arrays differ
only by exchanging the neighbouring cells ``j`` and ``j + 1``, so they are
permutations of each other.

Nothing in the lemma mentions sorting: it holds for any sequence, index, and
value. The proof is therefore not written here but in palcs's support
library, ``pulse/Pulse.Lib.CSharp.Seq.fst``:

.. literalinclude:: ../pulse/Pulse.Lib.CSharp.Seq.fst
   :language: fstar
   :start-at: let upd_shift_is_permutation
   :end-at: Seq.lemma_swap_permutes (Seq.upd s (j + 1) x) j (j + 1)

It first shows that the shifted sequence equals a swap of two cells, by
extensionality (``upd_shift_is_swap``), and then applies the F* standard
library's theorem that a swap is a permutation. The C# ``[PulseBody]`` passes
the translated arguments to it, converting the 32-bit ``j`` to a
mathematical integer with ``I32.v``. palcs checks that this call proves the
C# contract, so the binding is a proof, not an assumption. The C# lemma is
``[Conditional("PAL")]``, so its call disappears from ordinary builds.

The loop calls the lemma just before the shift, while ``Contents(a)`` still
denotes the array before the write:

.. literalinclude:: ../test/insertion_sort_sorted/InsertionSortSorted.cs
   :language: csharp
   :lines: 88-100
   :dedent: 16

The four assertions re-establish the ordering facts for the next, smaller
hole. They describe the state after the array write but before ``j--``, which
is why their indices are one below the invariant's indices.

Close the two loops
-------------------

On inner-loop exit, either ``j == -1`` or ``a[j] <= key``. The invariant
already says that the shifted right run is above ``key``. Thus:

.. literalinclude:: ../test/insertion_sort_sorted/InsertionSortSorted.cs
   :language: csharp
   :lines: 102
   :dedent: 12

makes the virtual array physical and establishes a sorted prefix through
``i``. It also recovers the outer permutation invariant. The next outer
iteration extends that prefix again.

When the outer loop finishes, the prefix covers the whole array. Empty and
singleton inputs execute no iterations and satisfy the same contract; there
is no special-case proof or implementation.

Try a weaker invariant
-----------------------

In a disposable copy, remove the inner loop's three-line
``Pal.Invariant(Pal.IsPermutation(Pal.SetAt(...), ...))`` clause, leaving the
outer permutation invariant and the postcondition intact. Then run:

.. code-block:: bash

   make -C test/insertion_sort_sorted verify

The ordering facts still describe where the elements belong, but they no
longer connect the inner loop's final array to the input's multiset. The
proof cannot re-establish the outer permutation property. Restore the clause
and recheck.

Replacing it with permutation of the *physical* array is not a fix: the
duplicate 5 in the concrete trace above shows why that proposed invariant is
false during a shift.
