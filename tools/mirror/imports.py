#!/usr/bin/env python3
# Copyright (c) Meta Platforms, Inc. and affiliates.
#
# Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).

"""Wave D: import graph of the ccport tree (read-only).
usage: python3 -I tools/mirror/imports.py [COMPCERT_PORT_DIR] > imports.tsv   (default: the compcert-port
directory containing this script)
Rows: module, lines, n_direct_importers, direct importers (space separated), for every module under
CompCert/lean/, CompCert/Backend/, CompCert/Cfrontend/ (the candidates for removal or documentation)."""
import os, re, sys
root = sys.argv[1] if len(sys.argv) > 1 else os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
mods, imps = {}, {}
for sub in ("CompCert", "Test", "tools", "tests", "."):
    base = os.path.join(root, sub)
    for d, ds, fs in os.walk(base):
        if ".lake" in d or (sub == "." and d != base):
            ds[:] = [] if sub == "." else ds
            continue
        for f in fs:
            if not (f.endswith(".lean") or f.endswith(".lean.in")):
                continue
            p = os.path.join(d, f)
            r = os.path.relpath(p, root)
            m = r.replace(".lean.in", "").replace(".lean", "").replace("/", ".")
            txt = open(p, encoding="utf-8", errors="replace").read()
            mods[m] = (r, txt.count("\n"))
            imps[m] = re.findall(r"^\s*import\s+([\w.]+)", txt, re.M)
rev = {}
for m, l in imps.items():
    for i in l:
        rev.setdefault(i, []).append(m)
for m in sorted(mods):
    if m.startswith(("CompCert.lean.", "CompCert.Backend.", "CompCert.Cfrontend.")):
        r = sorted(rev.get(m, []))
        print(f"{m}\t{mods[m][1]}\t{len(r)}\t{' '.join(r)}")
