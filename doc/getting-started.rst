Installing and running palcs
====================================

Use the **.NET 10 SDK**. The packaged verification workflow automatically
installs F*/Pulse and its bundled solver on **Ubuntu x64**; parallel checking
also needs GNU Make and a POSIX shell.

.. note::

   The packaged commands in this guide describe the workflow introduced by
   `#48 <https://github.com/FStarLang/pal-csharp/pull/48>`_. Until it lands,
   use its branch to build the packages. Publication to NuGet is separate:
   the instructions below work with a local feed and do not assume packages
   have been published.

Stage the packages
------------------

From a checkout containing that change, create a local feed. These commands
build packages; they do not publish anything:

.. code-block:: bash

   mkdir -p "$HOME/palcs-feed"
   dotnet pack src/Pal.Annotations -c Release -o "$HOME/palcs-feed" \
     -p:PackageId=FStarLang.PalCSharp.Annotations -p:PackageVersion=0.0.0-local.1
   dotnet pack src/Pal.Tool -c Release -o "$HOME/palcs-feed" \
     -p:PackageVersion=0.0.0-local.1

Create a consumer project **outside the checkout**:

.. code-block:: bash

   mkdir -p "$HOME/palcs-hello"
   cd "$HOME/palcs-hello"
   dotnet new classlib -f net10.0
   dotnet add package FStarLang.PalCSharp.Annotations \
     --version 0.0.0-local.1 --source "$HOME/palcs-feed"
   dotnet new tool-manifest
   dotnet tool install FStarLang.PalCSharp.Tool --local \
     --version 0.0.0-local.1 --add-source "$HOME/palcs-feed"

With published packages, use the same package IDs and a matching published
version from your configured feed instead. A local tool manifest records the
tool version alongside your project.

Check a first contract
----------------------

Create ``Identity.cs``:

.. code-block:: csharp

   using PalLang;

   public static class Example
   {
       [Ensures("Result == x")]
       public static int Identity(int x) => x;
   }

Build the C# and check its contract as separate steps:

.. code-block:: bash

   dotnet build
   dotnet palcs setup
   dotnet palcs verify Identity.cs

``setup`` is an optional prefetch; ``verify`` also installs the pinned toolchain
on first use. Success means a zero exit status. Change ``Result == x`` to
``Result != x`` and check again: the ordinary C# build still succeeds, but
verification fails with a nonzero exit status and a diagnostic on the C# source.
Restore the true contract afterwards.

.. warning::

   ``dotnet build`` does not run the prover.
   ``dotnet palcs -o generated Identity.cs`` only translates.
   Use ``verify`` or ``make`` to check proofs.

Toolchain and offline use
------------------------------------

The package pins an F* release and the download's SHA-256. The workflow in #48
uses ``nightly-2026-12-10`` and bundled Z3 5.3.0. It caches the installation under
``$XDG_CACHE_HOME/palcs/toolchains`` (normally
``~/.cache/palcs/toolchains``). No OCaml switch or separate Z3 installation is
needed for this workflow.

For offline use, preinstall the matching distribution and set
``PALCS_FSTAR=/absolute/path/to/bin/fstar.exe``. The tool checks the F* and solver
versions; it does not silently substitute another version. Automatic provisioning
is Ubuntu x64 only; the override is not a promise that every other platform works.

Working in the repository
-------------------------

To develop palcs or run its existing examples, use the repository build instead:

.. code-block:: bash

   make tools
   make -j"$(nproc)"
   make -C test/swap
   make -j"$(nproc)" test

``make tools`` installs the checkout's pinned toolchain. The root build produces
the translator and checks its Pulse support library; ``make test`` is the full
regression gate, including examples and samples.
