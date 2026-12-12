# Building the palcs guide

The guide uses the same tools and source format as the
[F* book](https://github.com/FStarLang/FStar/tree/master/doc/book/PoP-in-FStar):
Sphinx, reStructuredText (`.rst`), Pygments, MathJax, and `sphinx_rtd_theme`.
No F* checkout is needed to build it.

From the repository root, with Python 3 and GNU Make installed:

```bash
python3 -m venv doc/.venv
doc/.venv/bin/python -m pip install -r doc/requirements.txt
make -C doc html SPHINXBUILD="$PWD/doc/.venv/bin/sphinx-build"
```

Open `doc/_build/html/index.html`. Warnings, missing includes, and unresolved
cross-references fail the build. `make -C doc linkcheck` also checks external URLs.
Use the same `SPHINXBUILD` override if Sphinx is not on your `PATH`.

`make -C doc pdf` produces `doc/_build/latex/pal-csharp.pdf` and additionally
requires a LaTeX installation with Sphinx's dependencies and `latexmk`.
`make -C doc latex` generates the LaTeX sources without compiling them.
`make -C doc website` produces `doc/_build/website`, the HTML laid out for
fstar-lang.org (`_static` renamed to `static`, as for the F* book); copy it to the
website's `pal-cs/` directory.

Keep the guide practical: explain a small example and its proof obligations before
listing related features. Prefer `literalinclude` excerpts from existing `test/`
or `examples/` sources over copies of their code. Those programs are compiled and
verified by the repository's existing `make test` gate; building the guide itself
does not run the prover. Keep detailed emitter rules and implementation notes in
the existing Markdown references.
