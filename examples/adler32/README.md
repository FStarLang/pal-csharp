# Verifying Adler-32

With the `palcs` .NET tool installed in a local tool manifest, run this from
`examples/adler32`:

```bash
dotnet palcs verify Adler32.cs Adler32Variant.cs
```

To check the same proof with up to eight F* processes instead of one, run
`dotnet palcs make -j8 Adler32.cs Adler32Variant.cs`.
Repeat that command after an edit to reuse unaffected proofs. The printed
audit directory's `targets.tsv` shows which modules were rebuilt or reused;
add `--fresh` to recheck all of them.

This checks the SharpZipLib checksum port and its variant. In `Adler32.Update`,
for example, F* checks that deferring the modulo operation does not overflow
and that the result agrees with the `Adler` specification. A failed proof exits
nonzero and is reported on the C# source line. The editor report is written to
`out/verification.txt`. Both commands print their audit directory under `out/runs/`.
Look there for `generated/Func_Adler32_Update.fst`, its `.checked` file under
`cache/`, and (for `palcs make`) the exact `Makefile` used. See the [tool quickstart](../../README.md#verify-an-external-net-project-ubuntu-x64-preview)
for installation and the pinned F* binary.

To try it **from the checkout without installing the .NET tool**, run from the
repository root:

```bash
make build
make -C examples/adler32
```

The sample's Makefile runs the checkout's `palcs verify`. It honors `PALCS_FSTAR`,
reuses the repository's F* binary if `make tools` installed it, and otherwise
lets `palcs` fetch or reuse its cached nightly on Ubuntu x64.
It also compiles both files with stock C# and keeps the translated
Pulse in `out/` for inspection and the repository's provenance check.
