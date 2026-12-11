#!/usr/bin/env python3
# Copyright (c) Meta Platforms, Inc. and affiliates.
#
# Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).

"""Rocq-named lemmas stated over Lean-only stand-ins (report-only lint, port-fix2; review2
lesson (a): a Rocq-named lemma must be about the Rocq-named definition).

usage:
  python3 -I tools/mirror/standin-lint.py [-v] [ROCQ_FILE...]      (default: every mapping.tsv row)

Heuristic:
1. stand-ins: the Lean-only `def`/`abbrev`/`inductive`/`structure`/`class`/`opaque` declarations
   of the mirror files (as `coverage.py` computes them) whose normalized short name (lowercase,
   underscores removed) equals that of a Rocq-named definition of some mirror file (e.g. the
   Lean-only `Val.Inject` next to Rocq's `Val.inject`, `recordBranches` next to `record_branches`);
   `mirror_alias` names are not declarations, so aliases are never stand-ins;
2. each Rocq-named `theorem`/`lemma` of a mirror file whose statement (its text up to the first
   `:=`) mentions a stand-in by its short name or a dotted suffix is reported, with the stand-in and
   its Rocq twin.

A report is a candidate, not a proof of a problem (a statement may need the stand-in for a recorded
reason, e.g. a compatibility wrapper); `-v` also lists the stand-ins. Exit status: always 0.
"""
import importlib.util
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
_spec = importlib.util.spec_from_file_location("ccport_coverage", os.path.join(HERE, "coverage.py"))
cov = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(cov)

DEF_KINDS = {"def", "abbrev", "inductive", "coinductive", "structure", "class", "opaque"}
THM_KINDS = {"theorem", "lemma"}
IDENT = re.compile(r"[A-Za-z_][A-Za-z0-9_'!?]*(?:\.[A-Za-z_][A-Za-z0-9_'!?]*)*")


def normk(name):
    return name.split(".")[-1].replace("«", "").replace("»", "").replace("_", "").lower()


def statement(lines, ln):
    """Text of the declaration starting at line ln (1-based) up to its first `:=`."""
    out = []
    for line in lines[ln - 1:ln + 60]:
        k = line.find(":=")
        if k >= 0:
            out.append(line[:k]); break
        out.append(line)
    return "\n".join(out)


def main(argv):
    verbose = "-v" in argv
    files = [a for a in argv if not a.startswith("-")]
    results = cov.run_all(files=files or None)
    rocq_defs = {}       # normalized short name -> [(full Rocq-named def, file)]
    lean_only = []       # (full, kind, ln, priv, file)
    matched_decls = []   # (full, kind, ln, file)
    for r in results:
        only = {d[0] for d in r["lean_only_list"]}
        lean_only += r["lean_only_list"]
        if not os.path.exists(os.path.join(cov.PORT, r["mirror"])):
            continue
        ex = cov.read_exceptions(os.path.join(cov.PORT, "docs", "mirror", "EXCEPTIONS.md")).get(
            r["rocq"], cov.empty_exc())
        for f in cov.mirror_files(cov.PORT, r["mirror"], ex["extra-file"]):
            for fn, kind, ln, priv in cov.lean_decls(f):
                if fn in only:
                    continue
                matched_decls.append((fn, kind, ln, f))
                if kind in DEF_KINDS:
                    rocq_defs.setdefault(normk(fn), []).append((fn, f))
    def parent(n):
        ps = n.split(".")
        return ps[-2] if len(ps) >= 2 else ""

    standins = {}
    for fn, kind, ln, priv, f in lean_only:
        if kind not in DEF_KINDS or priv:
            continue
        for twin, tf in rocq_defs.get(normk(fn), []):
            # a twin: another spelling of the same short name, in the same file or under a
            # namespace with the same last component (`Val.Inject` ~ `Values.Val.inject`)
            if twin.split(".")[-1] != fn.split(".")[-1] and (tf == f or parent(twin) == parent(fn)):
                standins[fn] = (twin, f, ln)
                break
    if verbose:
        for fn, (twin, f, ln) in sorted(standins.items()):
            print(f"stand-in {fn} ({os.path.relpath(f, cov.PORT)}:{ln}) ~ Rocq {twin}")
    # index the stand-ins by their dotted suffixes (`Val.Inject`, `Inject`)
    by_suffix = {}
    for fn in standins:
        parts = fn.split(".")
        for i in range(len(parts) - 1, len(parts) - 3, -1):
            if i >= 1:
                by_suffix.setdefault(".".join(parts[i:]), set()).add(fn)
    cache, hits = {}, 0
    for fn, kind, ln, f in matched_decls:
        if kind not in THM_KINDS:
            continue
        if f not in cache:
            cache[f] = cov.strip_lean_comments(open(f, encoding="utf-8", errors="replace").read()).split("\n")
        st = statement(cache[f], ln)
        found = set()
        for m in IDENT.finditer(st):
            tok = m.group(0)
            parts = tok.split(".")
            for i in range(len(parts)):
                found |= by_suffix.get(".".join(parts[i:]), set()) if len(parts) - i <= 2 else set()
        # a short-name hit is weak when the stand-in's namespace differs: keep dotted hits, and
        # bare hits only for stand-ins in the theorem's own namespace prefix
        keep = sorted(s for s in found
                      if any(tok in st for tok in (".".join(s.split(".")[-2:]),))
                      or s.rsplit(".", 1)[0] in fn)
        if keep:
            hits += 1
            desc = ", ".join(f"{s} (Rocq: {standins[s][0]})" for s in keep)
            print(f"{os.path.relpath(f, cov.PORT)}:{ln}: {fn}: {desc}")
    print(f"standin-lint: {hits} Rocq-named theorem(s) mention a stand-in "
          f"({len(standins)} stand-ins)")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
