Worked example: a bounded stack
========================================

This example puts :doc:`objects` to work: an object owns an array, exposes a
sequence model, and gives clients enough information to prove a sequence of
calls without inspecting its fields.

The complete sources are :download:`Stack.cs <../test/stack_class/Stack.cs>`
and :download:`StackUse.cs <../test/stack_class/StackUse.cs>`. All snippets
below are excerpts from those files.

Run the example
---------------

From the repository root, after the setup in :doc:`getting-started`:

.. code-block:: bash

   make -C test/stack_class

This compiles the annotated sources as ordinary C#, translates them, and checks
the generated Pulse. The directory also contains an independently written
variant. For this walkthrough, concentrate on ``Stack`` and ``StackUse``.
You can inspect their generated modules under ``test/stack_class/out/``.

Choose the observable state
---------------------------

A bounded stack is not just a sequence: its capacity matters to clients too.
Otherwise a caller could describe what ``Push`` does but could not establish
that there is room to call it.

.. literalinclude:: ../test/stack_class/Stack.cs
   :language: csharp
   :lines: 15-20

The representation is an array and a count:

.. literalinclude:: ../test/stack_class/Stack.cs
   :language: csharp
   :lines: 30-35

The invariant bounds ``top``. The abstraction function takes just the occupied
prefix of ``items``; unused cells are deliberately absent from the model:

.. literalinclude:: ../test/stack_class/Stack.cs
   :language: csharp
   :lines: 47-53,56-63
   :dedent: 4

``[Refine]`` publishes that the model's length fits its capacity. This is a fact
clients need, unlike the private representation invariant. The ``[Spec]``
properties are observations of the model, not executable getters for clients.

Establish the initial state
---------------------------

.. literalinclude:: ../test/stack_class/Stack.cs
   :language: csharp
   :lines: 65-72
   :dedent: 4

The nonnegative capacity makes allocation legal. ``top = 0`` establishes the
empty prefix and both representation bounds. The two postconditions give the
caller an empty stack *with the requested capacity*, not just an unspecified
well-formed stack.

Specify every effect of a push
------------------------------

.. literalinclude:: ../test/stack_class/Stack.cs
   :language: csharp
   :lines: 81-90
   :dedent: 4

There are three parts to the proof:

* ``Count < Capacity`` and the representation invariant justify
  ``items[top]``. Since the count is below the array's bounded length,
  incrementing it also fits in an ``int``.
* The new model is the old prefix extended by ``v``. Its length increases by
  one, its final element is ``v``, and every earlier element is unchanged.
* The capacity is unchanged. This fact is easy to overlook because the body
  never assigns ``items``, but callers see the contract, not the body.

The contract orders the count equation before indexing the new sequence. The
bound needed to make that index meaningful is part of the proof.

Pop restores the previous prefix
---------------------------------

.. literalinclude:: ../test/stack_class/Stack.cs
   :language: csharp
   :lines: 99-108
   :dedent: 4

The nonempty precondition makes the decrement safe. The returned array element
is the old sequence's last element, and the remaining sequence is its prefix
of length ``Old(Count) - 1``. Nothing requires clearing the unused array cell:
the model excludes it after ``top`` decreases.

Prove a client from contracts alone
-----------------------------------

.. literalinclude:: ../test/stack_class/StackUse.cs
   :language: csharp
   :lines: 19-25
   :dedent: 4

The constructor gives ``Count == 0`` and ``Capacity == 4``. ``Push`` establishes
``Count == 1`` and ``Elems[0] == 7``. Those facts establish ``Pop``'s
precondition and identify its result as 7. The client never opens the array's
ownership predicate or reads ``top``.

A second client shows why preservation clauses are part of a usable API:

.. literalinclude:: ../test/stack_class/StackUse.cs
   :language: csharp
   :lines: 32-39
   :dedent: 4

Write the entry count as ``n`` and capacity as ``k``. The precondition says
``n + 2 <= k``. After the first call, the count is ``n + 1`` and capacity
is still ``k``, so the second call has room. Its postcondition gives the final
count ``n + 2``.

Try a weaker contract
---------------------

In a disposable copy, remove **only** the capacity-preservation ``Ensures``
from ``Push`` and rerun verification:

.. code-block:: bash

   make -C test/stack_class verify

Do not remove the corresponding clause from ``Pop`` or the clients. The
implementation of ``Push`` has not changed, but its callers no longer learn
that capacity was preserved. The client proof fails: its remaining contracts
cannot establish ``Count < Capacity`` at the second ``s.Push(b)`` in
``PushTwo``.

Restore the clause and rerun the same command. This is the lesson of the
example: a verified implementation needs a sufficiently informative contract
before other verified code can use it.
