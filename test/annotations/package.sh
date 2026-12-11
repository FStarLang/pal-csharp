#!/usr/bin/env bash
# Build the annotation package and exercise it from a project outside the repository.
set -euo pipefail

TEST_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT="$(cd "$TEST_DIR/../.." && pwd)"
WORK_DIR="$(mktemp -d "${TMPDIR:-/tmp}/pal-annotations-package.XXXXXXXX")"
trap 'rm -rf "$WORK_DIR"' EXIT

PACKAGE_ID=FStarLang.PalCSharp.Annotations
PACKAGE_VERSION=0.0.0-test.1
FEED="$WORK_DIR/feed"
CONSUMER="$WORK_DIR/consumer"
mkdir -p "$FEED" "$CONSUMER"

# Other acceptance tests build the same project in parallel under this lock.
mkdir -p "$ROOT/src/Pal.Annotations/obj"
flock --close "$ROOT/src/Pal.Annotations/obj/pal-tests.lock" \
    dotnet pack "$ROOT/src/Pal.Annotations/Pal.Annotations.csproj" \
    --configuration Release --output "$FEED" \
    -p:PackageVersion="$PACKAGE_VERSION" --nologo --verbosity quiet

# Inspect both frameworks and their dependency groups. The consumer below targets net10.0,
# so it would otherwise miss a broken netstandard2.0 asset or dependency.
python3 - "$FEED/$PACKAGE_ID.$PACKAGE_VERSION.nupkg" <<'PY'
import sys
from xml.etree import ElementTree
from zipfile import ZipFile

with ZipFile(sys.argv[1]) as package:
    names = set(package.namelist())
    for framework in ("netstandard2.0", "net10.0"):
        for extension in ("dll", "xml"):
            assert f"lib/{framework}/Pal.Annotations.{extension}" in names

    nuspec = ElementTree.fromstring(package.read("FStarLang.PalCSharp.Annotations.nuspec"))
    metadata = nuspec.find("{*}metadata")
    assert metadata is not None
    assert metadata.findtext("{*}id") == "FStarLang.PalCSharp.Annotations"
    assert metadata.findtext("{*}version") == "0.0.0-test.1"
    assert metadata.findtext("{*}authors") == "FStarLang"
    assert metadata.findtext("{*}license") == "Apache-2.0"
    assert metadata.findtext("{*}projectUrl") == "https://github.com/FStarLang/pal-csharp"
    repository = metadata.find("{*}repository")
    assert repository is not None
    assert repository.get("type") == "git"
    assert repository.get("url") == "https://github.com/FStarLang/pal-csharp"

    groups = {group.get("targetFramework"): group for group in metadata.findall("{*}dependencies/{*}group")}
    standard = groups[".NETStandard2.0"]
    assert any(dependency.get("id") == "System.Memory" and dependency.get("version") == "4.5.5"
               for dependency in standard.findall("{*}dependency"))
    assert not groups["net10.0"].findall("{*}dependency")
PY

cp "$TEST_DIR/Annotated.cs" "$TEST_DIR/Program.cs" "$CONSUMER/"
# Preserve the relative path of the snapshot fixture linked by Erasure.csproj.
mkdir -p "$WORK_DIR/collections_hashing"
cp "$TEST_DIR/../collections_hashing/Search.cs" "$WORK_DIR/collections_hashing/"
PROJECT_REFERENCE='<ProjectReference Include="../../src/Pal.Annotations/Pal.Annotations.csproj" />'
PACKAGE_REFERENCE="<PackageReference Include=\"$PACKAGE_ID\" Version=\"$PACKAGE_VERSION\" />"
sed "s|$PROJECT_REFERENCE|$PACKAGE_REFERENCE|" \
    "$TEST_DIR/Erasure.csproj" > "$CONSUMER/Erasure.csproj"

# A private package cache and local-only restore prove that this run consumes the package
# just built, even when another run has used the same test version.
export NUGET_PACKAGES="$WORK_DIR/packages"
dotnet restore "$CONSUMER/Erasure.csproj" --source "$FEED" --nologo --verbosity quiet
dotnet run --project "$CONSUMER/Erasure.csproj" --no-restore --configuration Release --nologo --verbosity quiet
echo "annotations package: OK"
