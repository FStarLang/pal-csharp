Writing a contract
==================

A precondition is what the caller must establish. A postcondition is what the
implementation must establish on return. Start with a postcondition that says
what the method computes, not just that its result is in range.

Swapping two cells
------------------

From ``test/swap/Swap.cs``:

.. literalinclude:: ../test/swap/Swap.cs
   :language: csharp
   :start-at: public static class Swapping

``Old(x)`` means the entry value of ``x``. Repeated ``Ensures`` attributes are
conjoined. The C# ``ref`` types supply the ownership obligations: the method
requires and returns access to both cells. A caller must supply those resources;
this is not a contract permitting arbitrary aliasing between the two arguments.

The strings are parsed and bound in the member's scope, so a misspelled parameter
or an ill-typed specification is a diagnostic, not an uninterpreted comment.
In an attribute use ``Old(e)`` and ``Result``. In a proof statement use
``Pal.Old(e)`` and ``Pal.Result<T>()``.

Making arithmetic safe
-----------------------

From ``test/abs_max/AbsMax.cs``:

.. literalinclude:: ../test/abs_max/AbsMax.cs
   :language: csharp
   :lines: 12-22
   :dedent: 4

The excluded input is ``int.MinValue``: its negation does not fit in an ``int``.
The first postcondition says the result is nonnegative; the second ties it to
the input. Without the second, returning zero would meet the specification.

Ordinary integer arithmetic generates no-overflow obligations. Specification
arithmetic uses mathematical integers, so bounds such as ``x + 1 <= int.MaxValue``
can express the obligation without overflowing themselves. Explicit integer
casts are modular; specialized wrapping support is discussed in the
translation reference, not inferred from arbitrary C# arithmetic.

Useful vocabulary
-----------------

.. list-table::
   :header-rows: 1
   :widths: 32 68

   * - Annotation
     - Use
   * - ``[Requires("p")]``
     - Ask the caller to establish ``p``.
   * - ``[Ensures("p")]``
     - Establish ``p`` on return; ``Result`` names the returned value.
   * - ``[Preserves("p")]``
     - Require and ensure ``p``.
   * - ``[PreservesValue("e")]``
     - Ensure ``e == Old(e)``.
   * - ``Pal.Assert(p)``
     - Check an intermediate fact.
   * - ``[Spec]``
     - Define a pure specification function.
   * - ``[Decreases("m")]``
     - Supply a recursive method's termination measure.

You can also put ``Pal.Requires(...)`` and ``Pal.Ensures(...)`` at the start of
a method body, using real C# expressions and editor completion.

Order bounds before expressions that need them: for example, establish
``0 <= Result && Result < a.Length`` before indexing ``Contents(a)[Result]``.
Do not use ``Pal.Assume`` to make a stuck proof pass: it adds an unchecked
assumption rather than proving the fact.
