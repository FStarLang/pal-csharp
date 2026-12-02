#!/usr/bin/env bash
# Check TotalVirtualLendFacts.fst against Pulse with stt-strictly-positive.patch
# applied, and confirm that it is rejected by today's Pulse.
#
# The patch marks `stt`'s result type and postcondition strictly positive. F* checks
# the annotation against the definitions in PulseCore.InstantiatedSemantics and
# Pulse.Lib.Core, which are re-verified here with full SMT. Do not pass
# --admit_smt_queries: with it, F* 2026.10.25 accepts non-positive inductives.
set -euo pipefail

HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO="$(cd "$HERE/../../.." && pwd)"
FSTAR="$REPO/tools/fstar/bin/fstar.exe"
LIB="$REPO/tools/fstar/lib/fstar"
SRC="$REPO/tools/fstar-src/pulse/lib"
WORK="$(mktemp -d)"
trap 'rm -rf "$WORK"' EXIT

mkdir -p "$WORK/pulse/lib" "$WORK/cache"
cp -r "$SRC/core" "$SRC/common" "$WORK/pulse/lib/"
patch -s -d "$WORK" -p1 < "$HERE/stt-strictly-positive.patch"

patched=("$FSTAR" --no_default_includes --include "$LIB/ulib" --include "$LIB/ulib.checked"
         --include "$WORK/pulse/lib/core" --include "$WORK/pulse/lib/common"
         --cache_checked_modules --cache_dir "$WORK/cache" --warn_error -241-247)
for f in core/PulseCore.InstantiatedSemantics.fst core/Pulse.Lib.Core.fst; do
  "${patched[@]}" "$WORK/pulse/lib/$f" >/dev/null
  echo "ok: patched $f"
done
"${patched[@]}" "$HERE/TotalVirtualLendFacts.fst" >/dev/null
echo "ok: TotalVirtualLendFacts.fst with the patch"

if out="$("$FSTAR" "$HERE/TotalVirtualLendFacts.fst" 2>&1)"; then
  echo "error: TotalVirtualLendFacts.fst was accepted without the patch" >&2
  exit 1
fi
grep -q "slots does not satisfy the strict positivity condition" <<<"$out"
echo "ok: rejected without the patch (strict positivity)"

"$FSTAR" "$HERE/NoDvSttPositivity.fst" >/dev/null
echo "ok: NoDvSttPositivity.fst (Dv-free stt candidates)"

"$FSTAR" "$HERE/ParamActionTree.fst" >/dev/null
echo "ok: ParamActionTree.fst (Dv-free action tree with Par)"

"$FSTAR" "$HERE/ForkJoinTree.fst" >/dev/null
echo "ok: ForkJoinTree.fst (fork-join threads with results and posts)"
