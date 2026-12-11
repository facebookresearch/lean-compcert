#!/usr/bin/env python3
# Copyright (c) Meta Platforms, Inc. and affiliates.
#
# Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).

"""Wave D inventory: use sites of every compatibility alias of the ccport tree (read-only, text level).

usage: python3 -I tools/mirror/alias_uses.py [--root COMPCERT_PORT_DIR] [--out PREFIX]

(--root: default the compcert-port directory containing this script; --out: default
$TMPDIR/port-mirror/alias_uses, so that nothing is written into the tree.)

Aliases scanned (with tools/mirror/aliases.py's parser: namespaces tracked, comments stripped):
  - `mirror_alias old => new`                      kind mirror_alias
  - `@[deprecated new ...] def/abbrev/theorem old`  kind deprecated
  - `export N (x ...)` whose `N.x` is a declaration and whose current namespace differs from N
    kind export (a constructor/field export `export T (C1 ...)` is reported too, as kind export-ctor:
    Rocq-style convenience, normally kept)

Use sites: every qualified identifier token of the Lean sources of the port (CompCert/, Test/, the
executables' roots, tools/**/*.lean*, tests/**/*.lean), comments stripped, the alias line itself
excluded. For alias full name F = NS.old (old as written, k components) a token t is
  - a strong use when t's components are a suffix of F's components with at least k components;
  - a weak use when t ends with old's components but is not a suffix of F (dot notation `h.old`,
    or another namespace);
  - ambiguous (column amb=1) when some real declaration other than the alias also ends with the
    strong token text (e.g. the new name of a namespace move, or a Rocq name `add`): a text scan
    cannot tell which one Lean resolves.
Text scan only: lower bound on removability = rows with strong_out = weak_out = 0.

Outputs: PREFIX.tsv (one row per alias) and PREFIX-files.tsv (per defining file), summary on stdout.
"""
import importlib.util, os, re, sys, tempfile
sys_ = __import__("sys"); sys_.dont_write_bytecode = True  # read-only on the port tree
from collections import defaultdict

HERE = os.path.dirname(os.path.abspath(__file__))
PORT = os.path.dirname(os.path.dirname(HERE))   # compcert-port/ (this file is tools/mirror/alias_uses.py)


def load_aliases_module(root):
    p = os.path.join(root, "tools", "mirror", "aliases.py")
    spec = importlib.util.spec_from_file_location("ccport_aliases", p)
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


TOK = re.compile(r"(?<![A-Za-z0-9_'!?₀-₉«»])(@?)((?:[A-Za-z_][A-Za-z0-9_'!?₀-₉]*|«[^»]*»)"
                 r"(?:\.(?:[A-Za-z_][A-Za-z0-9_'!?₀-₉]*|«[^»]*»))*)")


def lean_files(root):
    out = []
    for sub in ("CompCert", "Test", "tools", "tests"):
        for d, _, fs in os.walk(os.path.join(root, sub)):
            if "/.lake" in d:
                continue
            for f in fs:
                if f.endswith(".lean") or f.endswith(".lean.in"):
                    out.append(os.path.join(d, f))
    for f in os.listdir(root):
        if f.endswith(".lean"):
            out.append(os.path.join(root, f))
    return sorted(out)


def main(argv):
    root = PORT
    out = os.path.join(tempfile.gettempdir(), "port-mirror", "alias_uses")
    it = iter(argv)
    for a in it:
        if a == "--root":
            root = next(it)
        elif a == "--out":
            out = next(it)
        else:
            print(__doc__, file=sys.stderr)
            return 2
    os.makedirs(os.path.dirname(os.path.abspath(out)), exist_ok=True)
    A = load_aliases_module(root)
    files = lean_files(root)
    rel = lambda p: os.path.relpath(p, root)

    # 1. declarations and aliases (with their file and line)
    decls = set()
    aliases = []  # (file, line, kind, full_old, written_old, new_written, ns)
    for f in files:
        if not rel(f).startswith("CompCert/"):
            continue
        for kind, data in A.scan(f):
            if kind == "decl":
                decls.add(data)
        # second pass with line numbers (scan() does not give them)
        text = A.strip_comments(open(f, encoding="utf-8", errors="replace").read())
        stack, pending = [], None
        for i, line in enumerate(text.split("\n"), 1):
            m = A.NS.match(line)
            if m:
                stack.append(("ns", m.group(1))); continue
            m = A.SECTION.match(line)
            if m:
                stack.append(("sec", m.group(1) or "")); continue
            m = A.END.match(line)
            if m and stack:
                stack.pop(); continue
            ns = ".".join(n for k, n in stack if k == "ns")
            m = re.match(rf"^\s*mirror_alias\s+({A.QUAL})\s*=>\s*({A.QUAL})", line)
            if m:
                aliases.append((rel(f), i, "mirror_alias", f"{ns}.{m.group(1)}" if ns else m.group(1),
                                m.group(1), m.group(2), ns))
                continue
            m = A.EXPORT.match(line)
            if m:
                for x in m.group(2).split():
                    aliases.append((rel(f), i, "export", f"{ns}.{x}" if ns else x, x,
                                    f"{m.group(1)}.{x}", ns))
                continue
            for a in A.ATTR.finditer(line):
                d = A.DEPR.search(a.group(1))
                if d:
                    pending = d.group(1)
            m = A.DECL.match(line)
            if m and pending:
                aliases.append((rel(f), i, "deprecated", f"{ns}.{m.group(2)}" if ns else m.group(2),
                                m.group(2), pending, ns))
                pending = None

    # resolve new names; classify exports
    def resolve(new, ns):
        parts = ns.split(".") if ns else []
        for i in range(len(parts), -1, -1):
            c = ".".join(parts[:i] + [new])
            if c in decls:
                return c
        return None

    containers = {d.rsplit(".", 1)[0] for d in decls if "." in d}
    rows = []
    for f, ln, kind, full, written, new, ns in aliases:
        newfull = resolve(new, ns) or new
        if kind == "export":
            parent = newfull.rsplit(".", 1)[0]
            # constructor/field export: parent is a declared type (has a declaration of its own)
            if parent in decls:
                kind = "export-ctor"
        rows.append([f, ln, kind, full, written, newfull])

    # 2. suffix index of real declarations (for ambiguity)
    suffix_owner = defaultdict(set)
    for d in decls | {r[3] for r in rows}:
        cs = d.split(".")
        for k in range(1, len(cs) + 1):
            suffix_owner[".".join(cs[-k:])].add(d)

    # 3. token index by last component
    index = defaultdict(list)  # last -> [(file, line, token)]
    alias_lines = defaultdict(set)
    for r in rows:
        alias_lines[r[0]].add(r[1])
    for f in files:
        rf = rel(f)
        text = A.strip_comments(open(f, encoding="utf-8", errors="replace").read())
        for i, line in enumerate(text.split("\n"), 1):
            lhs_end = 0
            m = re.match(rf"^\s*mirror_alias\s+({A.QUAL})", line)
            if m:
                lhs_end = m.end()
            if A.EXPORT.match(line) or "deprecated" in line:
                continue
            for t in TOK.finditer(line):
                if t.start() < lhs_end:
                    continue
                tok = t.group(2)
                if t.start() > 0 and line[t.start() - 1] == ".":
                    tok = "." + tok
                last = tok.rsplit(".", 1)[-1]
                index[last].append((rf, i, tok))

    out_rows = []
    real_suffix = defaultdict(set)  # suffixes of real (non-alias) declarations
    alias_set = {r[3] for r in rows}
    for d in decls - alias_set:
        cs = d.split(".")
        for k in range(1, len(cs) + 1):
            real_suffix[".".join(cs[-k:])].add(d)
    # use file -> {(line, token): class}; class u = unambiguous strong use of a mirror_alias/deprecated
    # name, w = weak use (dot notation) not matching any real declaration, a = ambiguous, e = export move
    RANK = {"u": 0, "w": 1, "a": 2, "e": 3}
    hit_tokens = defaultdict(dict)

    def note(uf, ul, tok, cls):
        k = (ul, tok)
        old = hit_tokens[uf].get(k)
        if old is None or RANK[cls] < RANK[old]:
            hit_tokens[uf][k] = cls

    for f, ln, kind, full, written, newfull in rows:
        wc = written.split(".")
        fc = full.split(".")
        last = wc[-1]
        so_in = so_out = so_unamb = we_out = 0
        amb = 0
        use_files = defaultdict(int)
        for uf, ul, tok in index.get(last, ()):
            if uf == f and ul == ln:
                continue
            dot = tok.startswith(".")
            tc = tok.lstrip(".").split(".")
            if len(tc) > len(fc):
                continue
            if not dot and fc[-len(tc):] == tc and len(tc) >= len(wc):
                if uf == f:
                    so_in += 1
                    continue
                so_out += 1
                use_files[uf] += 1
                others = suffix_owner.get(".".join(tc), set()) - {full}
                if others:
                    amb = 1
                else:
                    so_unamb += 1
                if kind in ("mirror_alias", "deprecated"):
                    note(uf, ul, tok, "a" if others else "u")
                elif kind == "export":
                    note(uf, ul, tok, "e")
            elif tc[-len(wc):] == wc:
                if uf != f:
                    we_out += 1
                    use_files[uf] += 1
                    if kind in ("mirror_alias", "deprecated"):
                        note(uf, ul, tok, "a" if real_suffix.get(".".join(wc)) else "w")
                    elif kind == "export":
                        note(uf, ul, tok, "e")
        top = sorted(use_files.items(), key=lambda x: -x[1])
        out_rows.append([f, ln, kind, full, newfull, so_out, so_unamb, we_out, so_in, amb, len(use_files),
                         " ".join(f"{u}:{n}" for u, n in top[:6])])

    with open(out + ".tsv", "w") as o:
        o.write("# def_file\tline\tkind\talias_full\tnew_full\tstrong_out\tstrong_out_unambiguous\tweak_out\tuses_in_def_file"
                "\tamb\tn_use_files\ttop_use_files\n")
        for r in out_rows:
            o.write("\t".join(map(str, r)) + "\n")

    per = defaultdict(lambda: defaultdict(int))
    for r in out_rows:
        f, kind = r[0], r[2]
        p = per[(f, kind)]
        p["n"] += 1
        if r[5] == 0 and r[7] == 0:
            p["unused_out"] += 1
            if r[8] == 0:
                p["unused_all"] += 1
        elif r[5] > 0 and not r[9]:
            p["strong_unamb"] += 1
        elif r[5] > 0:
            p["strong_amb"] += 1
        else:
            p["weak_only"] += 1
    with open(out + "-files.tsv", "w") as o:
        o.write("# def_file\tkind\tn\tunused_outside\tunused_anywhere\tused_strong_unambiguous"
                "\tused_strong_ambiguous\tused_weak_only\n")
        for (f, kind), p in sorted(per.items(), key=lambda x: (-x[1]["n"], x[0])):
            o.write(f"{f}\t{kind}\t{p['n']}\t{p['unused_out']}\t{p['unused_all']}\t{p['strong_unamb']}"
                    f"\t{p['strong_amb']}\t{p['weak_only']}\n")
    with open(out + "-usefiles.tsv", "w") as o:
        o.write("# use_file\tu_unambiguous_alias_tokens\tw_weak_dot_tokens\ta_ambiguous_tokens"
                "\te_export_move_tokens\tlines_with_u_or_w\n")
        def cnt(d, c):
            return sum(1 for v in d.values() if v == c)
        for uf, d in sorted(hit_tokens.items(), key=lambda x: -(cnt(x[1], "u") + cnt(x[1], "w"))):
            lines = len({k[0] for k, v in d.items() if v in "uw"})
            o.write(f"{uf}\t{cnt(d, 'u')}\t{cnt(d, 'w')}\t{cnt(d, 'a')}\t{cnt(d, 'e')}\t{lines}\n")
    tot = defaultdict(lambda: defaultdict(int))
    for (f, kind), p in per.items():
        for k, v in p.items():
            tot[kind][k] += v
        tot[kind]["files"] += 1
    for kind, p in sorted(tot.items()):
        print(f"{kind}: {p['n']} aliases in {p['files']} files; unused outside def file {p['unused_out']}"
              f" (unused anywhere {p['unused_all']}); strong unambiguous {p['strong_unamb']};"
              f" strong ambiguous {p['strong_amb']}; weak only {p['weak_only']}")
    print(f"written: {out}.tsv, {out}-files.tsv, {out}-usefiles.tsv")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
