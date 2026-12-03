#!/usr/bin/env python3
"""Recheck generated contracts and reject false generic override/client claims."""
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
SOURCE = (HERE / "Cells.cs").read_text()
RESOURCES = (HERE / "Resources.cs").read_text()
INHERITED = (HERE / "Inherited.cs").read_text()
CONSTRUCTION = (HERE / "Construction.cs").read_text()

for module in ("Class_ArraySlot", "Func_ArraySlotClients_Snapshot",
               "Class_DefaultSlot", "Func_DefaultClients_Snapshot",
               "Class_OpenCell", "Func_OpenCellClients_Snapshot",
               "Func_OpenCellClients_SnapshotOrThrow"):
    if "has_default" in (HERE / "out" / f"{module}.fst").read_text():
        raise SystemExit(f"implementation default evidence leaked into {module}")


def run(command):
    return subprocess.run(command, text=True, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, timeout=120)


def replace_once(before, after, source=SOURCE):
    if before not in source:
        raise SystemExit(f"missing mutation site: {before}")
    return source.replace(before, after, 1)


(HERE / "obj").mkdir(exist_ok=True)
cases = [
    ("Positive", SOURCE, "Func_DirectCell_Replace", True, None),
    ("WrongOldValue", replace_once("return previous;", "return value;"),
     "Func_DirectCell_Replace", False, None),
    ("WrongClientValue", replace_once("Pal.Assert(Pal.Same(current, value));",
                                     "Pal.Assert(Pal.Same(current, previous));"),
     "Func_CellClients_Update", False, None),
    ("WrongArrayContents", replace_once("buffer[0] = old;", "buffer[0] = stored;", RESOURCES),
     "Func_ArrayLeaf_Exchange", False, None),
    ("WrongSnapshot", replace_once(
        "V[] result = new V[1];\n        result[0] = stored;",
        "V[] result = new V[1];", RESOURCES),
     "Func_ArrayLeaf_Snapshot", False, None),
    ("WriteBorrowedArray", replace_once(
        "public override V ReadFirst(V[] source) => source[0];",
        "public override V ReadFirst(V[] source) { source[0] = stored; return source[0]; }",
        RESOURCES), "Func_ArrayLeaf_ReadFirst", False, "PALCS0305"),
    ("WrongThrowDomain", replace_once(
        "if (fail) throw new InvalidOperationException();",
        "if (!fail) throw new InvalidOperationException();", RESOURCES),
     "Func_ArrayLeaf_ReplaceOrThrow", False, None),
    ("WrongOwnedResult", replace_once(
        "MakeToken(V value) => new SlotToken<V>(value);",
        "MakeToken(V value) => new SlotToken<V>(stored);", RESOURCES),
     "Func_ArrayLeaf_MakeToken", False, None),
    ("WrongRefUpdate", replace_once("value = old;", "value = stored;", RESOURCES),
     "Func_ArrayLeaf_SwapRef", False, None),
    ("BrokenInvariantAtSelfCall", replace_once(
        "return base.Replace(value);", "ready = false;\n        return base.Replace(value);", INHERITED),
     "Func_InheritedChild_Replace", False, None),
    ("TypeTestPassedArmSkipped", replace_once("            cell.Replace(value);", "            cell.Read();"),
     "Func_TypeTestClients_SetLeaf", False, None),
    ("TypeTestFailedArmSkipped", replace_once(
        "        else\n        {\n            slot.Replace(value);\n        }\n    }\n\n    [Divergent]\n    [Ensures(\"Pal.Same(slot.Item, value)\")]\n    public static void SetMiddle",
        "        else\n        {\n            slot.Read();\n        }\n    }\n\n    [Divergent]\n    [Ensures(\"Pal.Same(slot.Item, value)\")]\n    public static void SetMiddle"),
     "Func_TypeTestClients_SetLeaf", False, None),
    ("TypeTestDeepArmChanges", replace_once("            T seen = deep.Read();", "            T seen = deep.Replace(deep.Read());"),
     "Func_TypeTestClients_IsDeep", False, None),
    ("WrongConstructorInitialization", replace_once("private int tag = 7;", "private int tag = 9;", CONSTRUCTION),
     "Func_ConstructionLeaf__ctor", False, None),
]
for label, text, module, positive, diagnostic in cases:
    with tempfile.TemporaryDirectory(prefix="dispatch-", dir=HERE / "obj") as work:
        work = Path(work)
        source, out, cache = work / "Cells.cs", work / "out", work / "_cache"
        source.write_text(text)
        cache.mkdir()
        translated = run([ROOT / "src/Pal.Tool/bin/Debug/net10.0/palcs", "-o", out, source])
        if diagnostic:
            if translated.returncode == 0 or diagnostic not in translated.stdout:
                raise SystemExit(translated.stdout or f"{label} was not rejected by {diagnostic}")
            print(f"rejected: {label}")
            continue
        if translated.returncode:
            raise SystemExit(translated.stdout)
        name = f"DispatchProbe_{label}"
        fresh = work / f"{name}.fst"
        fresh.write_text((out / f"{module}.fst").read_text().replace(
            f"module {module}\n", f"module {name}\n", 1))
        checked = run([
            ROOT / "tools/run-fstar.sh", "--force", "--cache_checked_modules",
            "--cache_dir", cache, "--include", work,
            "--include", HERE / "out", "--include", HERE / "_cache",
            "--include", ROOT / "pulse", "--include", ROOT / "pulse/_cache",
            "--already_cached", "Prims,FStar,Pulse,Pulse.Main,Pulse.Nolib,Pulse.Class,Pulse.Lib,PulseCore",
            fresh,
        ])
        errors = set(re.findall(r"\* Error (\d+)", checked.stdout))
        artifact = cache / f"{name}.fst.checked"
        if positive:
            if checked.returncode or not artifact.exists():
                raise SystemExit(checked.stdout or "positive control was not checked")
        elif checked.returncode == 0 or not errors or not errors <= {"19", "228"} or artifact.exists():
            raise SystemExit(checked.stdout or f"{label} was not rejected by a proof obligation")
        print(f"{'verified' if positive else 'rejected'}: {label}")

with tempfile.TemporaryDirectory(prefix="dispatch-", dir=HERE / "obj") as work:
    work = Path(work)
    source = work / "Cells.cs"
    source.write_text(replace_once("public override T Read()",
                                  '[Requires("false")]\n    public override T Read()'))
    translated = run([ROOT / "src/Pal.Tool/bin/Debug/net10.0/palcs", "-o", work / "out", source])
    if translated.returncode == 0 or "PALCS0544" not in translated.stdout:
        raise SystemExit(translated.stdout or "stronger override precondition was accepted")
    print("rejected: StrongerOverridePrecondition")
