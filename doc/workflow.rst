Using the verifier day to day
====================================

Choose the verification boundary
--------------------------------

Pass **all source files in the verified core explicitly**:

.. code-block:: bash

   dotnet palcs verify Algorithms.cs Models.cs
   dotnet palcs make -j8 Algorithms.cs Models.cs

``verify`` checks modules sequentially and needs no Make installation.
``make`` runs the dependency graph in parallel using GNU Make.
These commands do not load a ``.csproj`` or inherit its references,
preprocessor definitions, or build options. The translator references the
shared framework and its annotations, not arbitrary dependencies of your project.
Keep application integration outside the initial verification boundary.

Only enable ``--preview``, ``--unsafe``, or ``--nullable disable`` when they
match the sources being checked. In particular, ``--unsafe`` enables parsing
and compilation; it does not give arbitrary unsafe C# a verification model.

Both modes check the generated modules and reachable bundled PAL support
sources, including implementations behind imported interfaces. They still
depend on the trusted declarations described in :doc:`limitations`.

Inspect the result
------------------

The default output root is ``out``; ``-o DIR`` changes it. Every invocation
prints and retains a fresh audit directory, ``out/runs/<run-id>/``, including
on failure:

.. list-table::
   :header-rows: 1
   :widths: 35 65

   * - Path
     - Contents
   * - ``generated/``
     - Translated Pulse and source maps.
   * - ``pulse/``
     - The bundled support sources used by this run.
   * - ``cache/``
     - Checked-module artifacts.
   * - ``Makefile``, ``.depend``
     - The dependency-driven build, in a ``palcs make`` run.

Proof diagnostics are mapped to C# locations and written to
``out/verification.txt``. Translation and toolchain failures are errors too;
always check the process exit status, not merely whether a report exists.
For a Make run, ``cache/*.checked.log`` contains each target's prover output,
``inputs/`` preserves the C# inputs, ``toolchain.json`` identifies the checked
binaries, and ``targets.tsv`` records which proofs were rebuilt or reused.

Repeated ``palcs make`` runs with the same ``-o`` are incremental: they reuse
``out/work/``, retranslate the C# every time, and recheck only the proofs whose
inputs changed. An unchanged successful build starts no F* or Z3 process.
``palcs make --fresh`` forces a cold build, as do changes to the verifier,
solver, or verification flags. ``palcs verify`` always starts cold. Each run
still gets its own audit directory; delete old ones when you no longer need
them. Keep source changes in the C# or hand-written helpers, not in generated
audit files. From a parallel GNU Make recipe, call ``+palcs make ...`` without
``-jN`` so that it shares the parent's job slots.

To translate without proving, use:

.. code-block:: bash

   dotnet palcs -o generated Algorithms.cs Models.cs
   dotnet palcs --print-pulse-dir

The second command locates the packaged support library.

When a proof fails
------------------

First distinguish a C#/translation diagnostic from an F* proof failure.
A refused construct needs a supported formulation or a tool change; more
invariants cannot make an unsupported construct translate.

For a proof failure, check the contract at the failing call, then the
invariants at the nearest loop. Carry required bounds explicitly, and put
``Pal.Assert`` at an intermediate point to find the first missing fact.
An ownership failure often means a resource was consumed, lent to a span, or
requested twice through aliases. Strengthen an insufficient callee contract
and prove it, rather than asking callers to inspect its implementation.

``Pal.Analyzers`` provides translation diagnostics in the editor. It does not
run the prover between keystrokes: proof diagnostics come from the last
``verification.txt`` report supplied as a Roslyn ``AdditionalFile``.
The repository's test projects already configure that integration.

Continuous integration
----------------------

Commit the consumer project and local tool manifest. Configure the feed
containing matching package versions before restoring. After checkout and
feed setup on an Ubuntu x64 runner:

.. code-block:: yaml

   - uses: actions/setup-dotnet@v4
     with:
       dotnet-version: '10.0.x'
   - run: dotnet tool restore
   - run: dotnet build
   - run: dotnet palcs make -j2 Algorithms.cs Models.cs

Choose the job count for the runner. Cache the pinned toolchain if useful,
but do not replace the verification step with an ordinary successful build.
