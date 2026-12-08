#!/usr/bin/env python3
"""check_sync.py — the self-contained comparator files mirror Statement.v.

Locates the DEFINITION region of each file (first `From mathcomp` import
line through the `Definition dst1` line, inclusive), drops Solution.v's
bridge import line (`From Bunkbed ...` — not a definition), strips Coq
comments (nesting-aware) and blank lines, right-strips the survivors, and
asserts the resulting text of theories/Statement.v, theories/Challenge.v
and theories/Solution.v is IDENTICAL.

Exit 0 + PASS on equality; exit 1 and diff the first mismatch otherwise.
"""
import pathlib, sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
FILES = ["Statement.v", "Challenge.v", "Solution.v"]


def strip_comments(text: str) -> str:
    """Remove Coq comments (nesting-aware); strings in these files hold no
    comment markers, so a plain scanner suffices."""
    out, depth, i = [], 0, 0
    while i < len(text):
        if text.startswith("(*", i):
            depth += 1
            i += 2
        elif text.startswith("*)", i) and depth:
            depth -= 1
            i += 2
        elif depth:
            i += 1
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


def region(path: pathlib.Path) -> list[str]:
    lines = path.read_text().splitlines()
    start = next(i for i, l in enumerate(lines) if l.startswith("From mathcomp"))
    end = next(i for i, l in enumerate(lines) if l.startswith("Definition dst1"))
    body = "\n".join(lines[start:end + 1])
    body = strip_comments(body)
    return [l.rstrip() for l in body.splitlines()
            if l.strip() and not l.startswith("From Bunkbed")]


regions = {f: region(ROOT / "theories" / f) for f in FILES}
base = regions["Statement.v"]
ok = True
for f in FILES[1:]:
    if regions[f] != base:
        ok = False
        print(f"FAIL: {f}'s definition region differs from Statement.v's")
        for n, (a, b) in enumerate(zip(base, regions[f])):
            if a != b:
                print(f"  first mismatch at stripped line {n}:")
                print(f"    Statement.v: {a!r}")
                print(f"    {f}: {b!r}")
                break
        if len(base) != len(regions[f]):
            print(f"  line counts differ: {len(base)} vs {len(regions[f])}")
    else:
        print(f"{f}: definition region == Statement.v's ({len(base)} stripped lines)")

if not ok:
    sys.exit(1)
print(f"PASS: all {len(FILES)} definition regions byte-identical modulo comments/blank lines")
