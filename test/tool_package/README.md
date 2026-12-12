From the repository root, run `make tools` and `make -C test/tool_package`.
The gate installs the freshly packed tool into a local manifest outside the
checkout, restores the annotations from its local feed, and builds ordinary C#.
`dotnet palcs setup` and `dotnet palcs verify` use `PALCS_FSTAR` set to the
repository's pinned executable (not the repository's include-path wrapper).

Run `make -C test/tool_package all-packages` to also test the release package
IDs and check that the installed analyzer actually reports a diagnostic. Until
both library projects have release packaging metadata, supply their pre-staged
`.nupkg` files instead:

```sh
make -C test/tool_package all-packages STAGED_FEED=/absolute/path/to/feed PACKAGE_VERSION=0.0.0-test.1
```

The feed must contain `FStarLang.PalCSharp.Annotations` and
`FStarLang.PalCSharp.Analyzers` at the specified version. The tool always comes
from the checkout. Neither target publishes packages or fetches PR branches.
