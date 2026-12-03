#!/usr/bin/env python3
"""Recheck the public-contract client and reject false content/return claims."""
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]


def run(args):
    return subprocess.run(list(map(str, args)), cwd=HERE, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, text=True)


def closure(mode):
    result = run(["python3", ROOT / "test/unit-closure.py", mode, HERE / "out"])
    assert result.returncode == 0, result.stdout
    return result.stdout.strip()


def replace_assertion(text, marker, before, after):
    lines = [line for line in text.splitlines()
             if line.lstrip().startswith("assert (pure ") and marker in line]
    assert len(lines) == 1, (marker, lines)
    line = lines[0]
    assert line.count(before) == 1, line
    return text.replace(line, line.replace(before, after))


def main():
    stamp = HERE / "_cache/.verified"
    assert stamp.is_file(), "Run make verify first"
    assert not any(path.stat().st_mtime > stamp.stat().st_mtime
                   for path in (HERE / "out").iterdir() if path.is_file()), \
        "The positive implementation closure is stale"

    original = "Func_SortedSetClientRegression_RemoveMiddle"
    text = (HERE / "out" / f"{original}.fst").read_text()
    cases = (
        ("Positive", text, True),
        ("WrongContents",
         replace_assertion(text, "(t2 /\\", "== 3", "== 2"), False),
        ("DuplicateSucceeded",
         replace_assertion(text, "~ t0", "~ t0", "t0"), False),
    )
    modules = closure("--modules")
    options = [
        ROOT / "tools/run-fstar.sh",
        "--cache_checked_modules",
        "--already_cached", "Prims,FStar,Pulse,Pulse.Main,Pulse.Nolib,Pulse.Class,"
                            f"Pulse.Lib,PulseCore,{modules}",
        "--include", ROOT / "pulse",
        "--include", ROOT / "pulse/_cache",
    ]
    for directory in closure("--dirs").splitlines():
        out = Path(directory)
        options += ["--include", out.parent / "_cache", "--include", out]
    options += ["--include", HERE]

    (HERE / "obj").mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="client-checks-", dir=HERE / "obj") as work:
        work = Path(work)
        for suffix, source, success in cases:
            name = "SortedSetClientCheck" + suffix
            source = source.replace(f"module {original}\n", f"module {name}\n", 1)
            path = work / f"{name}.fst"
            path.write_text(source)
            cache = work / suffix
            cache.mkdir()
            checked = run(options + ["--include", work, "--cache_dir", cache, path])
            if success:
                assert checked.returncode == 0, checked.stdout
                assert f"Verified module: {name}" in checked.stdout, checked.stdout
            else:
                assert checked.returncode != 0, (suffix, checked.stdout)
                assert "Failed to prove" in checked.stdout, checked.stdout
                assert re.search(r"~?t[02]", checked.stdout), checked.stdout
            print(("verified" if success else "rejected") + ": " + suffix, flush=True)


if __name__ == "__main__":
    main()
