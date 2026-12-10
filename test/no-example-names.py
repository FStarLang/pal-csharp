#!/usr/bin/env python3
"""Reject references to acceptance programs in the translator."""

import os
from pathlib import Path
import re
import sys

root = Path(__file__).resolve().parents[1]


def sources(tree):
    def fail(error):
        raise error

    for directory, dirs, files in os.walk(root / tree, onerror=fail):
        dirs[:] = [d for d in dirs if d not in {"bin", "obj", "out"}]
        for name in files:
            if name.endswith(".cs") or name == "Makefile":
                yield Path(directory, name)


directories = set()
methods = set()
qualified = set()
for tree in ("test", "examples"):
    for path in sources(tree):
        text = path.read_text()
        if path.name == "Makefile":
            if "verify.mk" in text:
                directories.add(path.parent.name)
            continue
        names = set(re.findall(r"\bstatic\s+(?:void|int|bool|uint|long|byte)\s+(\w+)\s*\(", text))
        methods.update(names)
        for owner in re.findall(r"\b(?:class|struct|record)\s+(\w+)", text):
            for name in names:
                qualified.update((f"{owner}.{name}", f"Func_{owner}_{name}", f"func_{owner}_{name}"))

if not methods or not directories:
    sys.exit("no-example-names: no fixture methods or directories found")

# These bare words already occur in both the fixtures and ordinary compiler code
# (e.g. LINQ's First, a local named F, or "Wrap" at the start of a sentence).
# Never exempt a qualified example name, or a string dispatch just because its
# spelling is an ordinary word.
shared_words = set("""
Abs Add Ambiguous And At AtMiddle Check Checked Clear Close Complement Cons Copy Count
Depth Dequeue Doubled Enqueue Eq Equal Exchange F Fill Find First Fresh Get Has Head Id
Identity IndexOf IsInt IsOpen KindOf Length Lookup Make Max Named Nested Open Or Pair
Pass Peek Plain Pop Push Raised Read Reverse Rotate Same Set Shift Size Slot Sorted Step
Tail ThrowIfNegative Unfold Update Width Wrap
""".split())
# Names the frontend actually recognizes on BCL or PAL types and attributes.
surface_literals = set("At Clear Cons Copy Count Head IndexOf Length Max Reverse Tail ThrowIfNegative".split())


def alternatives(names):
    return "|".join(re.escape(n) for n in sorted(names)) or "(?!)"


directory_ref = re.compile(alternatives(directories), re.IGNORECASE)
forbidden = (methods - shared_words) | qualified
identifier = re.compile(r"\b\w+\b")
member = re.compile(r"(?=\b(\w+\.\w+)\b)")
literal_ref = re.compile(r'"(?:' + alternatives((methods & shared_words) - surface_literals) + r')"')
failed = False
for path in sources("src/Pal.Compiler"):
    if path.suffix != ".cs":
        continue
    for n, line in enumerate(path.read_text().splitlines(), 1):
        match = directory_ref.search(line)
        bad = next((name for name in identifier.findall(line) + member.findall(line)
                    if name in forbidden), None)
        if not match and not line.lstrip().startswith("//"):
            match = literal_ref.search(line)
        if match or bad:
            print(f"{path.relative_to(root)}:{n}: reference to example name {(bad or match[0])!r}", file=sys.stderr)
            failed = True
if failed:
    sys.exit(1)
print("no-example-names: OK")
