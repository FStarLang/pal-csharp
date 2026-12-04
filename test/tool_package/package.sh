#!/usr/bin/env bash
# Exercise the packaged tool from a project outside the repository.
set -euo pipefail

TEST_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT="$(cd "$TEST_DIR/../.." && pwd)"
WORK_DIR="$(mktemp -d "${TMPDIR:-/tmp}/pal-tool-package.XXXXXXXX")"
trap 'rm -rf "$WORK_DIR"' EXIT

PACKAGE_ID=FStarLang.PalCSharp.Tool
PACKAGE_VERSION=0.0.0-test.1
FEED="$WORK_DIR/feed"
CONSUMER="$WORK_DIR/consumer"
mkdir -p "$FEED" "$CONSUMER"

# Separate build outputs avoid races with the other tests that build Pal.Tool.
dotnet pack "$ROOT/src/Pal.Tool/Pal.Tool.csproj" --configuration Release \
    --artifacts-path "$WORK_DIR/artifacts" --output "$FEED" \
    -p:PackageVersion="$PACKAGE_VERSION" --nologo --verbosity quiet

python3 - "$ROOT/pulse" "$FEED/$PACKAGE_ID.$PACKAGE_VERSION.nupkg" <<'PY'
from pathlib import Path
import sys
from zipfile import ZipFile

support_dir = Path(sys.argv[1])
sources = {path.name: path for path in support_dir.iterdir()
           if path.name.startswith("Pulse.Lib.CSharp.") and path.suffix in (".fst", ".fsti")}
assert sources
prefix = "tools/net10.0/any/pulse/"
with ZipFile(sys.argv[2]) as package:
    bundled = {name.removeprefix(prefix) for name in package.namelist() if name.startswith(prefix)}
    assert bundled == sources.keys()
    for name, source in sources.items():
        assert package.read(prefix + name) == source.read_bytes()
PY

cat > "$WORK_DIR/NuGet.Config" <<'EOF'
<configuration>
  <packageSources><clear /></packageSources>
</configuration>
EOF
export NUGET_PACKAGES="$WORK_DIR/packages"
export DOTNET_CLI_HOME="$WORK_DIR/dotnet-home"
export DOTNET_NOLOGO=1
export DOTNET_SKIP_FIRST_TIME_EXPERIENCE=1
cd "$CONSUMER"
dotnet new tool-manifest
dotnet tool install "$PACKAGE_ID" --local --version "$PACKAGE_VERSION" \
    --configfile "$WORK_DIR/NuGet.Config" --add-source "$FEED"

dotnet palcs --help > "$WORK_DIR/help.txt" 2>&1
grep -q -- '--print-pulse-dir' "$WORK_DIR/help.txt"
PULSE_DIR="$(dotnet tool run palcs --print-pulse-dir)"
test -f "$PULSE_DIR/Pulse.Lib.CSharp.Array.fst"

dotnet tool run palcs -o out "$ROOT/test/abs_max/AbsMax.cs"
test -f out/Func_Arithmetic_Abs.fst
test -f out/TranslationErrors.fst
printf 'Verified module: example\n' | dotnet tool run palcs report -q -o out
test -f out/verification.txt

if dotnet tool run palcs -o invalid "$ROOT/test/diagnostics/cases/DecimalArithmetic.cs" \
    > "$WORK_DIR/invalid.txt" 2>&1; then
    echo "tool package: an unsupported program unexpectedly translated" >&2
    exit 1
fi
grep -q 'PALCS0624' "$WORK_DIR/invalid.txt"
grep -q 'let translation_failed' invalid/TranslationErrors.fst
echo "tool package: OK"
