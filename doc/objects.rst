Objects and abstract state
==========================

A class packages owned storage with a pure model chosen by its author.
Contracts describe the model; implementations manipulate fields.
For an end-to-end example with owned storage and verified clients, see
:doc:`worked-stack`.

A counter
---------

These excerpts are from ``test/counter_class/Counter.cs``. First, the
representation, its invariant, and the abstraction function:

.. literalinclude:: ../test/counter_class/Counter.cs
   :language: csharp
   :lines: 16-19,35-37,43-44

``[Invariant]`` constrains the stored fields. ``[Model]`` relates them to the
abstract state, here a mathematical integer. ``[Spec]`` observations such as
``Value`` must be functions of that model, not direct field reads.

``[Refine("Result >= 0")]`` is deliberately on the model: callers can use it
without opening the representation. A field invariant alone would hide the
nonnegativity fact inside the object's opaque ownership predicate.

The constructor establishes the initial model:

.. literalinclude:: ../test/counter_class/Counter.cs
   :language: csharp
   :lines: 51-55
   :dedent: 4

The mutator describes the change:

.. literalinclude:: ../test/counter_class/Counter.cs
   :language: csharp
   :lines: 63-68
   :dedent: 4

In specification strings spell the receiver ``@this``, not ``this``.
The precondition bounds the increment; the postcondition relates the two model
states. palcs opens the representation where needed and requires the invariant
again at the boundary. A read-only method can expose the value:

.. literalinclude:: ../test/counter_class/Counter.cs
   :language: csharp
   :lines: 74-78
   :dedent: 4

Ownership is not reachability
-----------------------------

Two ordinary object parameters demand separate ownership resources. They do
not permit two arbitrary aliases of the same mutable object. Use fractional
permissions and explicit sharing for read-only aliasing.

A class may own arrays or other objects. A copied value struct cannot
automatically own an array: copying it would duplicate ownership. Use a class,
or pass storage separately from a scalar state struct.

Where to go next
-----------------

The regression suite contains working patterns beyond this small counter:

.. list-table::
   :header-rows: 1
   :widths: 35 65

   * - Need
     - Example directory
   * - An object owning an array
     - ``test/stack_class``
   * - Unconstrained generic methods
     - ``test/type_param``
   * - Generic nodes and recursive models
     - ``test/generic_list``, ``test/generic_tree``
   * - Virtual dispatch and inheritance
     - ``test/shape_hierarchy``, ``test/open_concrete``
   * - Iterative traversal with ownership invariants
     - ``test/list_cursor``, ``test/tree_cursor``
   * - A hand-written Pulse ownership predicate
     - ``test/dll_segment``

For the last pattern, ``[Plain]`` opts out of derived ownership and
``[assembly: IncludePulseFile("...")]`` includes a hand-written helper module.
Use it when ownership does not follow the shape of the fields; it requires
Pulse proofs, not just C# contracts.
