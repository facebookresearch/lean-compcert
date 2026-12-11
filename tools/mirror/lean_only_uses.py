#!/usr/bin/env python3
# Copyright (c) Meta Platforms, Inc. and affiliates.
#
# Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).

"""Wave D inventory: Lean-only top-level declarations of the mirror files and their use sites outside
their file (read-only, text level).

usage: python3 -I tools/mirror/lean_only_uses.py [COVERAGE_V_OUTPUT] [--root COMPCERT_PORT_DIR] > lean_only_uses.tsv
COVERAGE_V_OUTPUT: the output of `python3 -I tools/mirror/coverage.py -v` (all files); without it,
coverage.py -v is run on the tree (--root: default the compcert-port directory containing this script).
Fields, constructors and notations are skipped. A use is a token whose components are a suffix of the
declaration's full name (at least the last component), outside the declaring file, comments stripped
(same scanner as alias_uses.py). Columns: file line kind name private interleaved uses_outside n_files files.
"""
import os, re, subprocess, sys, importlib.util
sys_ = __import__("sys"); sys_.dont_write_bytecode = True  # read-only on the port tree
from collections import defaultdict
here = os.path.dirname(os.path.abspath(__file__))
root = os.path.dirname(os.path.dirname(here))   # compcert-port/
args = sys.argv[1:]
if "--root" in args:
    i = args.index("--root")
    root = args[i + 1]
    del args[i:i + 2]
if args:
    cov_lines = open(args[0]).read().splitlines()
else:
    cov_lines = subprocess.run([sys.executable, "-I", os.path.join(root, "tools/mirror/coverage.py"), "-v"],
                               cwd=root, check=True, capture_output=True, text=True).stdout.splitlines()
spec = importlib.util.spec_from_file_location("a", os.path.join(root, "tools/mirror/aliases.py"))
A = importlib.util.module_from_spec(spec); spec.loader.exec_module(A)
spec2 = importlib.util.spec_from_file_location("u", os.path.join(here, "alias_uses.py"))
U = importlib.util.module_from_spec(spec2); spec2.loader.exec_module(U)
inter, decls = set(), []
L = re.compile(r"^    (interleaved|lean-only)\s+(\S+)\s+(\S+)\s+\((\S+?):(\d+)")
for l in cov_lines:
    m = L.match(l)
    if not m:
        continue
    k, kind, name, f, ln = m.groups()
    if k == "interleaved":
        inter.add(name); continue
    if kind in ("field", "constructor", "notation", "ctor"):
        continue
    decls.append((f, int(ln), kind, name))
srcs = {}
def src(f):
    if f not in srcs:
        srcs[f] = open(os.path.join(root, f), encoding="utf-8", errors="replace").read().split("\n")
    return srcs[f]
index = defaultdict(list)
for p in U.lean_files(root):
    rf = os.path.relpath(p, root)
    text = A.strip_comments(open(p, encoding="utf-8", errors="replace").read())
    for i, line in enumerate(text.split("\n"), 1):
        for t in U.TOK.finditer(line):
            tok = t.group(2)
            if t.start() > 0 and line[t.start() - 1] == ".":
                continue
            index[tok.rsplit(".", 1)[-1]].append((rf, tok))
print("#file\tline\tkind\tname\tprivate\tinterleaved\tuses_outside\tn_files\tfiles")
for f, ln, kind, name in decls:
    line = src(f)[ln - 1] if ln - 1 < len(src(f)) else ""
    priv = 1 if re.search(r"\bprivate\b", line) else 0
    fc = name.split(".")
    uses = defaultdict(int)
    for uf, tok in index.get(fc[-1], ()):
        if uf == f:
            continue
        tc = tok.split(".")
        if len(tc) <= len(fc) and fc[-len(tc):] == tc:
            uses[uf] += 1
    top = sorted(uses.items(), key=lambda x: -x[1])
    print(f"{f}\t{ln}\t{kind}\t{name}\t{priv}\t{1 if name in inter else 0}\t{sum(uses.values())}\t{len(uses)}\t"
          + " ".join(f"{u}:{n}" for u, n in top[:5]))
