#!/usr/bin/env python3
# Copyright (c) Meta Platforms, Inc. and affiliates.
#
# Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).

"""Wave D: for every Lean file of the port, the number of identifier tokens that name a declaration
(not an alias) of each compatibility module (read-only, text level; suffix match as in alias_uses.py,
only qualified-or-unique names: a token counts for a compat declaration when it is a suffix of the
declaration's full name and no non-compat declaration has the same suffix).
usage: python3 -I tools/mirror/compat_matrix.py [--root COMPCERT_PORT_DIR] > compat_matrix.tsv
(rows: user_file compat_module tokens distinct_names; --root: default the compcert-port directory
containing this script).  COMPAT below is the list of compatibility modules of the wave D plan
(2026-12-06); edit it when the list changes."""
import os, re, sys, importlib.util
sys_ = __import__("sys"); sys_.dont_write_bytecode = True  # read-only on the port tree
from collections import defaultdict
here = os.path.dirname(os.path.abspath(__file__))
root = os.path.dirname(os.path.dirname(here))   # compcert-port/
if "--root" in sys.argv:
    root = sys.argv[sys.argv.index("--root") + 1]
def load(n, p):
    s = importlib.util.spec_from_file_location(n, p); m = importlib.util.module_from_spec(s); s.loader.exec_module(m); return m
A = load("a", os.path.join(root, "tools/mirror/aliases.py"))
U = load("u", os.path.join(here, "alias_uses.py"))
COMPAT = re.compile(r"CompCert/(Backend|Cfrontend)/|lean/support/(MemoryCompat/|Events(?!DeterminacyWitness)|ValuesCompat|OpCompat|GlobalenvsCompat|LinkingCompat|SmallstepCompat|SmallstepEventually|InitMemInject|MemInjectBridge|CminorInjectProof|CminorValueProof|ValueAnalysisCompat|ValueAnalysisProps|BuiltinsCompat|BehaviorsCompat|IntegersPort|KildallCertified|NeedDomainKildall|UnionFindFun|LinearizeIsTail|PostorderSupport|MapsPositive|CopFacts|ValuesMemInject)")
owner = {}
alls = defaultdict(set)
for d, _, fs in os.walk(os.path.join(root, "CompCert")):
    for f in fs:
        if not f.endswith(".lean"): continue
        p = os.path.join(d, f); rf = os.path.relpath(p, root)
        for kind, data in A.scan(p):
            if kind != "decl": continue
            cs = data.split(".")
            for k in range(1, len(cs) + 1):
                alls[".".join(cs[-k:])].add(rf)
            if COMPAT.search(rf):
                owner[data] = rf
# suffix -> compat module, only when unambiguous across all files
suf = {}
for d, rf in owner.items():
    cs = d.split(".")
    for k in range(1, len(cs) + 1):
        s = ".".join(cs[-k:])
        if alls[s] != {rf}:
            continue
        # skip short or plain lowercase single components (binders and fields picked up by the scanner)
        if "." not in s and (len(s) < 5 or not re.search(r"[A-Z_]", s)):
            continue
        suf[s] = rf
cnt = defaultdict(int); names = defaultdict(set)
for p in U.lean_files(root):
    rf = os.path.relpath(p, root)
    text = A.strip_comments(open(p, encoding="utf-8", errors="replace").read())
    for line in text.split("\n"):
        if line.lstrip().startswith("import "): continue
        for t in U.TOK.finditer(line):
            tok = t.group(2)
            m = suf.get(tok)
            if m and m != rf:
                cnt[(rf, m)] += 1; names[(rf, m)].add(tok)
print("#user_file\tcompat_module\ttokens\tdistinct_names")
for (u, m), n in sorted(cnt.items(), key=lambda x: (x[0][0], -x[1])):
    print(f"{u}\t{m}\t{n}\t{len(names[(u, m)])}")
