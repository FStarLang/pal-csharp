#!/usr/bin/env bash
# Exercise the packaged tool from a project outside the repository.
set -euo pipefail

TEST_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT="$(cd "$TEST_DIR/../.." && pwd)"
WORK_DIR="$(mktemp -d "${TMPDIR:-/tmp}/pal-tool-package.XXXXXXXX")"
trap 'rm -rf "$WORK_DIR"' EXIT

PACKAGE_ID=FStarLang.PalCSharp.Tool
PACKAGE_VERSION="${PACKAGE_VERSION:-0.0.0-test.1}"
FEED="$WORK_DIR/feed"
CONSUMER="$WORK_DIR/consumer"
analyzer=
mkdir -p "$FEED" "$CONSUMER"

# Separate build outputs avoid races with the other tests that build Pal.Tool.
pack() {
    dotnet pack "$ROOT/src/$1/$1.csproj" --configuration Release \
        --artifacts-path "$WORK_DIR/artifacts" --output "$FEED" \
        -p:PackageVersion="$PACKAGE_VERSION" --nologo --verbosity quiet
}
pack Pal.Tool
if [[ "${1:-}" == --all-packages ]]; then
    annotations=FStarLang.PalCSharp.Annotations
    analyzer=FStarLang.PalCSharp.Analyzers
    for pair in "$annotations:Pal.Annotations" "$analyzer:Pal.Analyzers"; do
        id=${pair%:*}
        project=${pair#*:}
        if [[ -n "${STAGED_FEED:-}" ]]; then
            cp "$STAGED_FEED/$id.$PACKAGE_VERSION.nupkg" "$FEED/"
        else
            pack "$project"
        fi
        if [[ ! -f "$FEED/$id.$PACKAGE_VERSION.nupkg" ]]; then
            echo "Missing staged $id; see test/tool_package/README.md" >&2
            exit 1
        fi
    done
else
    # Main can already pack annotations under its SDK-default ID; do not
    # manufacture the release metadata here or require an unmerged PR.
    pack Pal.Annotations
    annotations="$(dotnet msbuild "$ROOT/src/Pal.Annotations/Pal.Annotations.csproj" -getProperty:PackageId)"
fi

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

cp "$ROOT/test/abs_max/AbsMax.cs" "$ROOT/test/pulse_refusals/cases/PostconditionFalse.cs" .
cat > Consumer.csproj <<'EOF'
<Project Sdk="Microsoft.NET.Sdk">
  <PropertyGroup>
    <TargetFramework>net10.0</TargetFramework>
    <TreatWarningsAsErrors>true</TreatWarningsAsErrors>
  </PropertyGroup>
  <ItemGroup>
    <AdditionalFiles Include="out/verification.txt" Condition="Exists('out/verification.txt')" />
  </ItemGroup>
</Project>
EOF
dotnet add Consumer.csproj package "$annotations" --version "$PACKAGE_VERSION" --no-restore
if [[ -n "${analyzer:-}" ]]; then
    dotnet add Consumer.csproj package "$analyzer" --version "$PACKAGE_VERSION" --no-restore
fi
dotnet restore Consumer.csproj --configfile "$WORK_DIR/NuGet.Config" --source "$FEED"
# A false postcondition is still legal C#: a plain build must not run F*.
dotnet build Consumer.csproj --no-restore

dotnet palcs -o translated AbsMax.cs
test -f translated/Func_Arithmetic_Abs.fst
test -f translated/TranslationErrors.fst

export PALCS_FSTAR="$ROOT/tools/fstar/bin/fstar.exe"
[[ -x "$PALCS_FSTAR" ]] || { echo "run 'make tools' first" >&2; exit 1; }
dotnet palcs setup
dotnet palcs verify -o out AbsMax.cs
test -f out/verification.txt
cat > "$WORK_DIR/count-deps" <<'EOF'
#!/usr/bin/env bash
echo "$*" >> "$DEP_CALLS.all"
for arg in "$@"; do
    if [[ $arg == --dep ]]; then echo "$*" >> "$DEP_CALLS"; fi
done
exec "$REAL_FSTAR" "$@"
EOF
chmod +x "$WORK_DIR/count-deps"
export DEP_CALLS="$WORK_DIR/dep-calls" REAL_FSTAR="$PALCS_FSTAR"
PALCS_FSTAR="$WORK_DIR/count-deps" dotnet palcs make -j2 -o parallel AbsMax.cs
test "$(wc -l < "$DEP_CALLS")" -eq 1
grep -q -- '-o .depend' "$DEP_CALLS"
cmp out/verification.txt parallel/verification.txt
successful_run=(parallel/runs/*)
test -s "${successful_run[0]}/Makefile"
test -s "${successful_run[0]}/cache/Func_Arithmetic_Abs.fst.checked"
test -s "${successful_run[0]}/generated/Func_Arithmetic_Abs.fst"
test ! -e "${successful_run[0]}/cache/Pulse.Lib.CSharp.RegionClone.fst.checked"
test -s out/runs/*/cache/Func_Arithmetic_Abs.fst.checked
inc_make() {
    PALCS_FSTAR="$WORK_DIR/count-deps" dotnet palcs make -j8 -o parallel "$@" AbsMax.cs > "$WORK_DIR/inc.log" 2>&1 ||
        { cat "$WORK_DIR/inc.log" >&2; return 1; }
    sed -n 's/^palcs: audit directory: //p' "$WORK_DIR/inc.log"
}
: > "$DEP_CALLS.all"
warm_run=$(inc_make)
test ! -s "$DEP_CALLS.all"
grep -Fqx $'reused\tcache/Func_Arithmetic_Max.fst.checked' "$warm_run/targets.tsv"
sed -i 's/if (x < y)/if (x <= y)/' AbsMax.cs
edit_run=$(inc_make)
test "$(grep -c -- '--message_format json' "$DEP_CALLS.all")" -eq 1
grep -Fqx $'rebuilt\tcache/Func_Arithmetic_Max.fst.checked' "$edit_run/targets.tsv"
grep -Fqx $'reused\tcache/Func_Arithmetic_Abs.fst.checked' "$edit_run/targets.tsv"
cmp "$ROOT/test/abs_max/AbsMax.cs" "${successful_run[0]}/inputs/0-AbsMax.cs.txt"
cmp AbsMax.cs "$edit_run/inputs/0-AbsMax.cs.txt"
cold_run=$(inc_make --fresh)
if grep -q '^reused' "$cold_run/targets.tsv"; then exit 1; fi
grep -Fqx $'rebuilt\tcache/Func_Arithmetic_Abs.fst.checked' "$cold_run/targets.tsv"
echo '# different verifier binary at the same path' >> "$WORK_DIR/count-deps"
changed_tool_run=$(inc_make)
grep -Fqx $'rebuilt\tcache/Func_Arithmetic_Abs.fst.checked' "$changed_tool_run/targets.tsv"
(
    cd "${successful_run[0]}"
    make -q verify
    before=$(stat -c %y cache/TranslationErrors.fst.checked)
    casts=$(stat -c %y cache/Pulse.Lib.CSharp.Casts.fst.checked)
    touch pulse/Pulse.Lib.CSharp.Casts.fsti
    make -j2 verify > rebuild.log
    test "$(stat -c %y cache/Pulse.Lib.CSharp.Casts.fst.checked)" != "$casts"
    test "$(stat -c %y cache/TranslationErrors.fst.checked)" = "$before"
    make -q verify
)

expect_failure() {
    local pattern=$1
    shift
    if "$@" > "$WORK_DIR/failure.log" 2>&1; then
        echo "Unexpected success: $*" >&2
        exit 1
    fi
    if ! grep -Eq "$pattern" "$WORK_DIR/failure.log"; then
        cat "$WORK_DIR/failure.log" >&2
        echo "Missing expected diagnostic: $pattern" >&2
        exit 1
    fi
}

marker=$(awk '/MARKER/{print NR + 1}' PostconditionFalse.cs)
expect_failure 'positive job count' dotnet palcs make -j0 AbsMax.cs
expect_failure 'without successfully checking every module' env MAKEFLAGS=-n dotnet palcs make -o dry-run AbsMax.cs
sed -i 's/Result >= x \&\& Result >= y/Result < x/' AbsMax.cs
expect_failure 'error PALCS0600:' env PALCS_FSTAR="$WORK_DIR/count-deps" dotnet palcs make -j8 -o parallel AbsMax.cs
test ! -e parallel/work/cache/Func_Arithmetic_Max.fst.checked
cp "$ROOT/test/abs_max/AbsMax.cs" AbsMax.cs
: > "$DEP_CALLS.all"
repair_run=$(inc_make)
test "$(grep -c -- '--message_format json' "$DEP_CALLS.all")" -eq 1
grep -Fqx $'rebuilt\tcache/Func_Arithmetic_Max.fst.checked' "$repair_run/targets.tsv"
grep -Fqx $'reused\tcache/Func_Arithmetic_Abs.fst.checked' "$repair_run/targets.tsv"
expect_failure "PostconditionFalse\\.cs\\($marker,[0-9]+\\): error PALCS0600:" \
    dotnet palcs make -j2 -o parallel PostconditionFalse.cs
grep -q 'PALCS0600' parallel/verification.txt
failed_run=$(sed -n 's/^palcs: audit directory: //p' "$WORK_DIR/failure.log")
cmp "$failed_run/verification.txt" parallel/verification.txt
cmp "${successful_run[0]}/verification.txt" out/verification.txt
expect_failure "PostconditionFalse\\.cs\\($marker,[0-9]+\\): error PALCS0600:" \
    dotnet palcs verify -o out PostconditionFalse.cs
grep -q 'PALCS0600' out/verification.txt
if [[ -n "${analyzer:-}" ]]; then
    expect_failure "PostconditionFalse\\.cs\\($marker,[0-9]+\\): error PALCS0600:" \
        dotnet build Consumer.csproj --no-restore
fi

cp "$ROOT/test/diagnostics/cases/DecimalArithmetic.cs" .
expect_failure 'error PALCS0624:' dotnet palcs verify DecimalArithmetic.cs
if [[ -n "${analyzer:-}" ]]; then
    # A clean build alone would also pass if NuGet failed to load the analyzer.
    expect_failure 'DecimalArithmetic\.cs\([0-9]+,[0-9]+\): error PALCS0624:' \
        dotnet build Consumer.csproj --no-restore
fi

# The client imports the interface. An unprovable implementation in this private
# package installation must still fail verification, even after a successful run.
printf '\nlet broken_package_proof : unit = assert False\n' >> "$PULSE_DIR/Pulse.Lib.CSharp.Casts.fst"
expect_failure 'Pulse.Lib.CSharp.Casts.fst.*error' dotnet palcs verify AbsMax.cs
expect_failure 'Pulse.Lib.CSharp.Casts.fst.*error' dotnet palcs make -j2 AbsMax.cs
echo "tool package: OK"
