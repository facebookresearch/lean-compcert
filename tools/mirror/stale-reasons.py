#!/usr/bin/env python3
# Copyright (c) Meta Platforms, Inc. and affiliates.
#
# Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).

"""Stale "not mirrored yet" reasons (report-only lint, port-fix2; review2 lesson (e)).

usage:
  python3 -I tools/mirror/stale-reasons.py [--status FILE] [--strict]

Flags every line of docs/mirror/EXCEPTIONS.md, docs/mirror/ADAPTATIONS.md and of the Lean sources
under CompCert/ that contains one of the phrases

    not yet mirrored | not mirrored yet | pending | until ... merged | being mirrored

and names a Rocq file whose status is `ported` in docs/mirror/STATUS.md (default; `--status`
gives another STATUS file). A Rocq file `<dir>/<F>.v` is named by `<dir>/<F>`, `<F>.v`, `<F>.vp`
or the bare word `<F>` (case-sensitive). The check is a heuristic: a flagged line may be right
(e.g. it names a ported file for another reason); read it and fix or ignore.

Output: `path:line: [<ported files named>] <line>`; exit 0, or 1 with `--strict` when something
is flagged.
"""
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
PORT = os.path.dirname(os.path.dirname(HERE))
PHRASES = re.compile(r"not yet mirrored|not mirrored yet|pending|until\b.*\bmerged|being mirrored",
                     re.IGNORECASE)
STATUS_ROW = re.compile(r"^\|\s*`([a-z0-9_]+/[A-Za-z0-9_]+\.vp?)`\s*\|\s*([a-z-]+)\s*\|")


def ported_files(status_path):
    res = []
    for line in open(status_path, encoding="utf-8"):
        m = STATUS_ROW.match(line)
        if m and m.group(2) == "ported":
            res.append(m.group(1))
    return res


def main(argv):
    status = os.path.join(PORT, "docs", "mirror", "STATUS.md")
    strict = False
    i = 0
    while i < len(argv):
        if argv[i] == "--status":
            status = argv[i + 1]; i += 2
        elif argv[i] == "--strict":
            strict = True; i += 1
        else:
            sys.exit(f"stale-reasons: unknown argument {argv[i]}")
    ported = ported_files(status)
    pats = []
    for rf in ported:
        d, f = rf.split("/")
        stem = os.path.splitext(f)[0]
        pats.append((rf, re.compile(
            rf"(?<![A-Za-z0-9_.]){re.escape(d)}/{re.escape(stem)}(?![A-Za-z0-9_])"
            rf"|(?<![A-Za-z0-9_/.]){re.escape(stem)}(?:\.vp?)?(?![A-Za-z0-9_])")))
    sources = [os.path.join(PORT, "docs", "mirror", n) for n in ("EXCEPTIONS.md", "ADAPTATIONS.md")]
    for d, _, fs in os.walk(os.path.join(PORT, "CompCert")):
        sources += sorted(os.path.join(d, f) for f in fs if f.endswith(".lean"))
    hits = 0
    for path in sources:
        if not os.path.exists(path):
            continue
        for ln, line in enumerate(open(path, encoding="utf-8", errors="replace"), 1):
            if not PHRASES.search(line):
                continue
            named = [rf for rf, p in pats if p.search(line)]
            if named:
                hits += 1
                rel = os.path.relpath(path, PORT)
                print(f"{rel}:{ln}: [{', '.join(named)}] {line.strip()[:200]}")
    print(f"stale-reasons: {hits} line(s) flagged ({len(ported)} ported Rocq files in "
          f"{os.path.relpath(status, PORT)})")
    return 1 if (strict and hits) else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
