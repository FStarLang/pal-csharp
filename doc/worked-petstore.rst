Worked example: checkout in a pet store
==========================================

The stack and sorting examples verify self-contained data structures and
algorithms. The pet store shows a different boundary: verified C# business
logic inside an ordinary ASP.NET Core application, connected to a database
through explicitly trusted bindings.

We will follow one operation, ``Ops.PlaceOrder``, from its business contract
to its loops, transaction model, and running SQLite-backed application.
This example uses hand-written F*/Pulse; it does not ask palcs to infer a
database model from SQL.

.. warning::

   **The pet-store proof currently needs an update for the pinned toolchain.**
   With F* ``nightly-2026-12-10``, the verification command below fails in
   ``PetStoreDb.commit_step`` with ``Cannot prove: later_credit 1`` at lock
   release. The stack and insertion-sort walkthroughs check with that pin;
   this chapter explains the pet store's intended proof structure and
   integration boundary, not a currently passing end-to-end proof.
   The pure ``PetStoreModel`` module checks, and the web application and
   runtime audit can be run independently.

Find and check the sources
---------------------------

The example lives in ``demo/petstore``:

.. list-table::
   :header-rows: 1
   :widths: 36 64

   * - File
     - Role
   * - ``Verified/Ops.cs``
     - The C# business operations to translate and check.
   * - ``Verified/Db.cs``
     - C# specification types, proof steps, and database bindings.
   * - ``Verified/PetStoreModel.fst``
     - Pure database states, legal transitions, and invariant proofs.
   * - ``Verified/PetStoreDb.fst``
     - The Pulse model of transactions, locking, and ghost history.
   * - ``Verified/StoreBackend.cs``
     - The unverified runtime interface used by the bindings.
   * - ``Web/``
     - The unverified web application and SQLite implementation.

Complete sources for the proof are available here:
:download:`Ops.cs <../demo/petstore/Verified/Ops.cs>`,
:download:`Db.cs <../demo/petstore/Verified/Db.cs>`,
:download:`PetStoreModel.fst <../demo/petstore/Verified/PetStoreModel.fst>`,
:download:`PetStoreDb.fst <../demo/petstore/Verified/PetStoreDb.fst>`,
and :download:`StoreBackend.cs <../demo/petstore/Verified/StoreBackend.cs>`.
Run this from the repository root after the toolchain and support-library
build in :doc:`getting-started`:

.. code-block:: bash

   make -C demo/petstore/Verified -j8

The command compiles the C# and attempts to check both the generated code and
the included model modules. It currently stops at the lock-release proof
described above. The ``PALCS0904`` warnings for the ``[Implements]`` database
bindings are separate: they mark a trust boundary, not that proof failure.

Decide what checkout means
---------------------------

A cart is fillable when it is nonempty and every requested quantity is
available. With an order id still available, checkout must accept it,
decrease stock by exactly those quantities, record exactly those lines,
and empty the cart. Otherwise it must reject the checkout without changing
the database.

.. literalinclude:: ../demo/petstore/Verified/Ops.cs
   :language: csharp
   :lines: 95-103
   :dedent: 4

``Db.Live(s)`` is a shareable right to use the store, not exclusive ownership
of its tables. ``Db.Witnessed`` connects the receipt's before/after model states
to the shared history. The result uses 0 to denote rejection; accepted orders
take the next id. ``Before`` and ``After`` are ghost observations, not runtime
copies of the database.

The model has functions for stock, total units received, and each customer's
cart, together with accepted orders and the next id. Its conservation condition
is:

.. literalinclude:: ../demo/petstore/Verified/PetStoreModel.fst
   :language: text
   :start-at: let conserved_at
   :end-before: (* Carts hold

For every product, all received units are either still in stock or accounted
for in accepted orders. The full invariant also bounds quantities and
relates the next order id to the number of accepted orders.
``cart_updated``, ``restocked``, and ``order_placed`` specify legal state
transitions; ``evolves`` permits any finite sequence of them. The pure proof
shows each transition preserves the invariant, then lifts that result to
``evolves``. Consequently:

.. literalinclude:: ../demo/petstore/Verified/PetStoreModel.fst
   :language: text
   :start-at: let no_oversell
   :end-at: assert (conserved_at d1 p)

This theorem starts from a state satisfying ``inv``. Establishing that the
real database is initialized and accessed according to the model is part
of the runtime integration boundary, not something the theorem discovers.

Acquire a transaction, then scan
---------------------------------

.. literalinclude:: ../demo/petstore/Verified/Ops.cs
   :language: csharp
   :lines: 105-144
   :dedent: 8

``Begin`` acquires the model's lock and returns a transaction whose ``Start``
is the database state at acquisition. The first loop only reads:

* ``Db.Open(s, t, t.Start)`` carries ownership of that unchanged transaction
  state through every iteration.
* ``AnyUpTo(c, p)`` says that some product before ``p`` has positive cart
  quantity; ``StockedUpTo(c, p)`` says every product before ``p`` has enough
  stock. The equivalences make the booleans describe *all* processed products.
* The bounds identify the scanned prefix and justify the measure
  ``count + 1 - p``. ``Model.Inv`` supplies the quantities' bounds.

At exit, the prefix is the whole catalog. ``FillableIff`` relates these
computations to the business predicate. Empty or insufficient carts roll
back. Exhausting the bounded integer order ids also rolls back, before any
stock changes.

Track the changing database
----------------------------

.. literalinclude:: ../demo/petstore/Verified/Ops.cs
   :language: csharp
   :lines: 147-172
   :dedent: 8

The second loop's key invariant is now
``Db.Open(s, t, DbState.TakeUpTo(t.Start, c, p))``.
``TakeUpTo`` describes the start state with products before ``p`` deducted.
It is the database analogue of the sorting example's virtual array: a named
description of a partly completed operation.

``StockedAt`` extracts the current product's stock bound, so ``have - want``
is nonnegative. At loop exit, all products have been processed. Inserting the
order uses the still-intact cart; clearing the cart happens afterwards.
``CheckoutPlaced`` proves that this exact composite update is an
``OrderPlaced`` transition. ``CommitOrder`` requires that fact before it
publishes the new state and releases the lock.

The global conservation invariant need not hold halfway through a transaction:
stock has been deducted before an order records the sale. The open-transaction
predicate instead tracks the intermediate state. The invariant must hold
again when a legal transition is committed.

Why concurrent checkouts do not oversell
-----------------------------------------

The Pulse model protects the database and an authoritative ghost history with
one lock. A transaction holds it from begin to commit or rollback; other
clients cannot update between that transaction's scan and deduction.
The history advances only by ``evolves``. Receipts retain snapshot evidence
about their before/after states even after later transactions occur.

If two customers request the last unit, the first accepted transaction leaves
zero stock. The next transaction's scan starts from that updated state and
rejects the other cart. The contract does not rely on stock displayed in a
browser before checkout.

This reasoning is conditional on the SQL bindings and database isolation
matching the model. It is not a general analysis of concurrent C# or of
ASP.NET's request scheduler.

See the binding boundary
-------------------------

For example, a stock write has this C# face:

.. literalinclude:: ../demo/petstore/Verified/Db.cs
   :language: csharp
   :start-at: [Implements("PetStoreDb.write_stock
   :end-at: => s.Backend.SetStock(t.Handle, p, v);
   :dedent: 4

The postcondition tracks precisely one changed product in the current
transaction state. ``[Implements]`` makes the translated binding call the
``PetStoreDb.write_stock`` model function. Verification must check its contract
against that function. The backend's SQL implementation is **not** translated:
agreement between the SQL update and the model update is trusted.

The current failure illustrates a different resource boundary.
``Pulse.Lib.SpinLock.release`` in the pinned distribution requires a
``later_credit 1`` in addition to the lock's invariant and acquired token.
The demo's commit and rollback code does not supply that credit. This is
not an SMT timeout or evidence that the conservation equation is false.
It is a missing resource in the transaction proof.

Simply adding ``later_credit_buy 1`` is not a terminating proof repair:
that operation has a potentially divergent effect, whereas these model
functions are terminating. A repair needs to account for credits and effects
at the transaction boundary. Admitting the goal, silently using a different
toolchain, or adding another trusted axiom would not validate this example
under its current contracts.

Run the application and audit it
---------------------------------

In one terminal, from the repository root:

.. code-block:: bash

   cd demo/petstore/Web
   dotnet run --urls http://localhost:5077

The app creates and seeds ``petstore.db`` in that directory. Open
``http://localhost:5077``, put items in a cart, and check out. The Staff page
can restock and audit the live conservation condition. In a second terminal,
from the repository root:

.. code-block:: bash

   curl --fail http://localhost:5077/api/audit
   python3 demo/petstore/scripts/stress.py http://localhost:5077 300 48

The stress test creates concurrent shoppers and restocks. It checks accepted
order lines, emptied accepted carts, unchanged rejected carts, sequential
order ids, and the audit. These are useful runtime checks of the integration;
they are not an exhaustive proof of all interleavings. Stop the app with
``Ctrl-C`` when finished.

What is proved, and what is trusted
------------------------------------

The intended end-to-end statement is that the C# core follows the modeled
transitions, whose conservation properties are proved in F*. Completing the
transaction proof is a prerequisite for that statement. Even then it depends on:

* The SQL backend matching each binding, runtime handles/receipt observations
  matching their specification types, and initialization establishing the
  modeled invariant.
* SQLite's ``BEGIN IMMEDIATE`` serializing the relevant writes like the model's
  lock. Other writers bypassing the verified operations are outside the claim.
* An explicit ``assume val acquire`` in ``PetStoreDb.fst``. Lock acquisition
  is assumed to return; absence of starvation, deadlock, timeouts, or database
  failures is not proved.
* The unverified web layer, customer identification, display queries, and
  failure cleanup, as well as the general toolchain assumptions in
  :doc:`limitations`. This is a demo, not a verified authentication or payment
  system.

Read this as a partial-correctness case study under an explicit integration
boundary, not as verification of SQLite, ASP.NET, or the whole deployed service.
