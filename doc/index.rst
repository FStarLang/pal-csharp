Proof-oriented C# with palcs
====================================

palcs checks annotated C# by translating it to
`Pulse <https://fstar-lang.org/tutorial/book/pulse/pulse.html>`_, the
separation-logic language built on F*. You keep ordinary C# implementations
and add contracts describing what they require and what they compute.

Start with a small, self-contained core: an array algorithm, a numeric routine,
or a class with a clear abstract state. Prove a contract for it, then use that
contract when checking its callers. You do not need to learn Pulse to try the
first examples.

The annotations use the ``Pal.Annotations`` assembly and ``using PalLang;``.
Attributes are metadata; proof statements such as ``Pal.Invariant`` are
conditional calls erased, including their arguments, from ordinary builds
without ``PAL``. Keep ``PAL`` undefined in your runtime build. Specification
values and proof helpers are not runtime APIs.

.. important::

   palcs is an experimental verifier for a subset of C#, not a verifier for
   arbitrary .NET applications. Read :doc:`limitations`, including the trust
   assumptions, before relying on a verification result.

.. toctree::
   :maxdepth: 2
   :caption: Practical guide

   getting-started
   contracts
   arrays
   objects
   ghost
   extending
   workflow
   limitations

.. toctree::
   :maxdepth: 2
   :caption: Worked examples

   worked-stack
   worked-sort
   worked-petstore

The examples are drawn from the repository's regression suite and pet-store
demo, not pseudocode. Each worked example links its complete sources and
explains how to check them. The longer
`annotation reference <https://github.com/FStarLang/pal-csharp/blob/main/doc/surface_syntax.md>`_,
`translation specification <https://github.com/FStarLang/pal-csharp/blob/main/doc/translation.md>`_,
and `internals <https://github.com/FStarLang/pal-csharp/blob/main/doc/internals.md>`_
cover details beyond this guide.
