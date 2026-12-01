#!/usr/bin/env python3
"""Recheck generated contracts and reject false generic override/client claims."""
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
SOURCE = (HERE / "Cells.cs").read_text()


def run(command):
    return subprocess.run(command, text=True, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, timeout=120)


def replace_once(before, after):
    if before not in SOURCE:
        raise SystemExit(f"missing mutation site: {before}")
    return SOURCE.replace(before, after, 1)


(HERE / "obj").mkdir(exist_ok=True)
cases = [
    ("Positive", SOURCE, "Func_DirectCell_Replace", True),
    ("WrongOldValue", replace_once("return previous;", "return value;"),
     "Func_DirectCell_Replace", False),
    ("WrongClientValue", replace_once("Pal.Assert(Pal.Same(current, value));",
                                     "Pal.Assert(Pal.Same(current, previous));"),
     "Func_CellClients_Update", False),
]
for label, text, module, positive in cases:
    with tempfile.TemporaryDirectory(prefix="dispatch-", dir=HERE / "obj") as work:
        work = Path(work)
        source, out, cache = work / "Cells.cs", work / "out", work / "_cache"
        source.write_text(text)
        cache.mkdir()
        translated = run([ROOT / "src/Pal.Tool/bin/Debug/net10.0/palcs", "-o", out, source])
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
