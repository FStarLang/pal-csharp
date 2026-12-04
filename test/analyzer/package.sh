#!/usr/bin/env bash
# Exercise analyzer package loading and diagnostics from a separate project.
set -euo pipefail

TEST_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT="$(cd "$TEST_DIR/../.." && pwd)"
WORK_DIR="$(mktemp -d "${TMPDIR:-/tmp}/pal-analyzer-package.XXXXXXXX")"
trap 'rm -rf "$WORK_DIR"' EXIT

VERSION=0.0.0-test.1
FEED="$WORK_DIR/feed"
ARTIFACTS="$WORK_DIR/artifacts"
mkdir -p "$FEED"

# Independent outputs keep package builds apart from the other acceptance tests.
dotnet pack "$ROOT/src/Pal.Annotations/Pal.Annotations.csproj" --configuration Release \
    --artifacts-path "$ARTIFACTS" --output "$FEED" \
    -p:PackageVersion="$VERSION" --nologo --verbosity quiet
dotnet pack "$ROOT/src/Pal.Analyzers/Pal.Analyzers.csproj" --configuration Release \
    --artifacts-path "$ARTIFACTS" --output "$FEED" \
    -p:PackageVersion="$VERSION" --nologo --verbosity quiet

python3 - "$FEED/FStarLang.PalCSharp.Analyzers.$VERSION.nupkg" <<'PY'
import sys
from xml.etree import ElementTree
from zipfile import ZipFile

with ZipFile(sys.argv[1]) as package:
    assemblies = {name for name in package.namelist() if name.endswith(".dll")}
    assert assemblies == {
        "analyzers/dotnet/cs/Pal.Analyzers.dll",
        "analyzers/dotnet/cs/Pal.Compiler.dll",
        "analyzers/dotnet/cs/Pal.Annotations.dll",
    }
    nuspec = ElementTree.fromstring(package.read("FStarLang.PalCSharp.Analyzers.nuspec"))
    metadata = nuspec.find("{*}metadata")
    assert metadata is not None
    assert metadata.findtext("{*}license") == "Apache-2.0"
    assert not metadata.findall(".//{*}dependency")
PY

export NUGET_PACKAGES="$WORK_DIR/packages"

make_project() {
    local name=$1 source=$2
    local dir="$WORK_DIR/$name"
    mkdir -p "$dir"
    cp "$source" "$dir/Case.cs"
    # Use the README's exact consumer configuration so that its package references and
    # AdditionalFiles wiring are exercised together.
    python3 - "$ROOT/README.md" "$dir/Consumer.csproj" "$VERSION" <<'PY'
from pathlib import Path
import sys

readme = Path(sys.argv[1]).read_text()
section = readme.split("### Trying the analyzer package\n", 1)[1]
section = section.split("\n### ", 1)[0]
example = section.split("```xml\n", 1)[1].split("\n```", 1)[0]
assert example.count("0.0.0-local.1") == 2
example = example.replace("0.0.0-local.1", sys.argv[3])
Path(sys.argv[2]).write_text('''<Project Sdk="Microsoft.NET.Sdk">
  <PropertyGroup>
    <TargetFramework>net10.0</TargetFramework>
    <Nullable>disable</Nullable>
    <LangVersion>latest</LangVersion>
    <NoWarn>CS0169;CS0414;CS0649</NoWarn>
    <TreatWarningsAsErrors>true</TreatWarningsAsErrors>
  </PropertyGroup>
''' + example + '\n</Project>\n')
PY
    dotnet restore "$dir/Consumer.csproj" --source "$FEED" --nologo --verbosity quiet
}

make_project good "$ROOT/test/counter_class/Counter.cs"
dotnet build "$WORK_DIR/good/Consumer.csproj" --no-restore --configuration Release --nologo --verbosity quiet
test ! -f "$WORK_DIR/good/bin/Release/net10.0/Pal.Analyzers.dll"
test ! -f "$WORK_DIR/good/bin/Release/net10.0/Pal.Compiler.dll"

# This unannotated method is still checked because it is in the same compilation.
make_project invalid "$ROOT/test/diagnostics/cases/DecimalArithmetic.cs"
if dotnet build "$WORK_DIR/invalid/Consumer.csproj" --no-restore --nologo --verbosity quiet \
    > "$WORK_DIR/invalid.log" 2>&1; then
    echo "analyzer package: an unsupported program unexpectedly built" >&2
    exit 1
fi
grep -q 'PALCS0624' "$WORK_DIR/invalid.log"
if grep -qE 'CS8032|AD0001' "$WORK_DIR/invalid.log"; then
    cat "$WORK_DIR/invalid.log" >&2
    exit 1
fi

make_project verification "$ROOT/test/counter_class/Counter.cs"
dotnet build "$WORK_DIR/verification/Consumer.csproj" --no-restore --nologo --verbosity quiet
mkdir -p "$WORK_DIR/verification/out"
printf 'PALCS0600\tCase.cs\t1\t1\t1\t6\tError\tcould not prove the invariant\n' \
    > "$WORK_DIR/verification/out/verification.txt"
if dotnet build "$WORK_DIR/verification/Consumer.csproj" --no-restore --nologo --verbosity quiet \
    > "$WORK_DIR/verification.log" 2>&1; then
    echo "analyzer package: a recorded verification error was not reported" >&2
    exit 1
fi
grep -q 'PALCS0600.*could not prove the invariant' "$WORK_DIR/verification.log"
printf '# no verification errors\n' > "$WORK_DIR/verification/out/verification.txt"
dotnet build "$WORK_DIR/verification/Consumer.csproj" --no-restore --nologo --verbosity quiet
echo "analyzer package: OK"
