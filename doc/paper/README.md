# PAL-C# technical paper

Read [pal-csharp.pdf](pal-csharp.pdf). The canonical source is
[pal-csharp.tex](pal-csharp.tex), with one included file per topic.
The main text is example-led:

1. What PAL-C# offers, starting with Counter, supported features, and contributions.
2. Core design and translation, with each rule instantiated on Counter or a
   Shape/Square hierarchy; specification libraries and conditional erasure.
3. Arrays, spans, structs, and exceptions.
4. Further corpus examples: aliasing, sorting, user theories, and open classes.
5. .NET collections: inductive SortedSet ownership and the two counting bugs.
6. The concurrent transaction model and the pet-store business-operation proofs.
7. Building the end-to-end pet store: Razor Pages and JSON handlers, SQL tables,
   transaction bindings, and the composed guarantee and its trust boundary.

Appendix A is the engineering guide and practical-assurance discussion.
Further appendices hold operational details, exact counting contracts,
historical reproduction instructions, and the trust/evidence inventory.
The exposition is not constrained to a main-body page limit.

## Build

From the repository root:

```sh
make -C doc/paper
```

The build uses `latexmk` with a TeX distribution, or `tectonic` from `PATH`.
No shell escape or external syntax-highlighting service is required.
Listings use built-in LaTeX highlighting: C# by default, with explicit
`language=FStar` and `language=Pulse` for proof code and language tags for SQL
and shell commands. Keywords, specification annotations, types, strings, and
comments have distinct styles.
Tectonic may download public TeX packages on its first run.
Intermediate files live in `build/`; the resulting PDF is copied here.
Use `make -C doc/paper clean` to remove generated files.

## Evidence and scope

- **Current tool and collections:** PR [#12](https://github.com/FStarLang/pal-csharp/pull/12)
  at `30e347fb12495fcf0bb84fcd2784d8dcfd5e4ee4`. The paper branch is based directly
  on this head, including the inductive-ownership migration and conditional erasure.
- **Webapp:** `68787f0d828dea85434e6ff75eab0c19f3fa17dc`, the separate `main`
  development containing the pet store and `Implements` extension. It is not part
  of the PR #12 head.
- **Historical negative experiments:** `9d10c26e07f5abc9b0bf2d86bf0f2c08d8c77a8a`.
  The counting theory is retained in PR #12, but the original patch experiments
  belong to this earlier, region-based development.

All implementation links are commit-pinned. The paper does not imply that these
developments are one integrated release. The calculus is an explanatory
formalization, not a newly mechanized compiler soundness theorem.

The source and recorded proof reports were inspected. The PR #12 translator was
built, and ten selected example harnesses were stock-compiled and translated
during revision. Full F*/Pulse proofs, historical SortedSet negative experiments,
and the application stress test were not rerun for this document. The appendix
distinguishes recorded results from authoring-time checks and supplies
revision-specific reproduction commands.
