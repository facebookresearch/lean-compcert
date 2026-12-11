#!/usr/bin/env python3
# Copyright (c) Meta Platforms, Inc. and affiliates.
#
# Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).

"""Filter two declhashes dumps before tools/declhashes-diff.py compares them (helper of
tools/tiers/declhashes-check.sh): drop the generated auxiliaries, the ignored base prefixes and the
accepted differences of the allow files.

usage: python3 -I tools/tiers/declhashes-filter.py BASE NEW BASE_OUT NEW_OUT ALLNAMES "IGNORES" [ALLOW...]
       python3 -I tools/tiers/declhashes-filter.py --self-test

Dumps: `module<TAB>kind<TAB>name<TAB>type hash<TAB>value hash` (tools/mirror/declhashes.lean).
ALLNAMES: 1 keeps the Lean-generated auxiliaries (`_proof_N`, `eq_N`, `match_N`, `casesOn`, ...),
0 drops them on both sides.  IGNORES: blank-separated prefixes; base constants equal to or below one
are dropped.

Allow file format (`#` starts a comment; blank lines ignored):

    NAME                  a full constant name: any difference of NAME is accepted (removed, added,
                          type or value changed); dropped from both dumps
    @prefix P             every constant named P or P.x... (name components; a private name
                          `_private.<module>.N` is matched on N): any difference accepted, as for a
                          NAME line
    @removed-prefix P     every constant named P or P.x... that is REMOVED (in the base, not in the
                          new dump): only the removal is accepted; a constant still present is
                          compared as usual
    @module M             every constant of module M in the base that is REMOVED (the module column
                          of the base dump; `M.*`: M and the modules below it); only the removal is
                          accepted (a constant that moved to another module and kept its name is
                          compared as usual, so a bulk module deletion cannot hide a changed
                          statement)

A group line that accepts nothing is reported (`unused`), so stale groups are visible.  The accepted
counts per group are printed on standard output (lines `allow: ...`).
"""
import re
import sys

GEN = re.compile(r"\.(eq_\d+|eq_def|match_\d+|splitter|casesOn|rec|recOn|below|brecOn|noConfusion|"
                 r"noConfusionType|ctorIdx|toCtorIdx|ofNat|ctorElim|ctorElimType|elim|inj|injEq|sizeOf_spec)$")
PRIV = re.compile(r"^_private\.(.*?)\.\d+\.(.*)$")


def unprivate(name):
    """`_private.<Module components>.<n>.<Name>` -> Name; any other `_private.` name: the rest."""
    if not name.startswith("_private."):
        return name
    m = PRIV.match(name)
    return m.group(2) if m else name[len("_private."):]


def under(name, prefix):
    return name == prefix or name.startswith(prefix + ".")


class Allow:
    def __init__(self):
        self.names = set()
        self.groups = []   # (kind, arg, source "file:line", [count])

    def read(self, path):
        for i, line in enumerate(open(path), 1):
            line = line.split("#")[0].strip()
            if not line:
                continue
            if line.startswith("@"):
                parts = line.split()
                if len(parts) != 2 or parts[0] not in ("@prefix", "@removed-prefix", "@module"):
                    sys.exit(f"declhashes-filter: {path}:{i}: bad group line {line!r} "
                             "(expected `@prefix P`, `@removed-prefix P` or `@module M`)")
                self.groups.append([parts[0][1:], parts[1], f"{path}:{i}", 0])
            else:
                self.names.add(line)

    def accepts(self, name, module, removed):
        """Whether the difference of `name` (base module `module`, or None for a new constant) is
        accepted; counts the first group that accepts it."""
        if name in self.names:
            return True
        short = unprivate(name)
        for g in self.groups:
            kind, arg = g[0], g[1]
            if kind == "prefix":
                ok = under(short, arg) or under(name, arg)
            elif kind == "removed-prefix":
                ok = removed and (under(short, arg) or under(name, arg))
            else:   # module
                ok = removed and module is not None and (
                    module == arg or (arg.endswith(".*") and under(module, arg[:-2])))
            if ok:
                g[3] += 1
                return True
        return False


def load(path):
    rows = []
    for l in open(path):
        f = l.rstrip("\n").split("\t")
        rows.append((f[2], f[0], l))
    return rows


def run(base, new, bout, nout, allnames, ignores, allows):
    allow = Allow()
    for a in allows:
        allow.read(a)
    brows, nrows = load(base), load(new)
    bnames, nnames = {r[0] for r in brows}, {r[0] for r in nrows}

    def generated(name):
        if allnames == "1":
            return False
        n = name[len("_private."):] if name.startswith("_private.") else name
        return any(c.startswith("_") for c in n.split(".")) or GEN.search(n) is not None

    with open(bout, "w") as out:
        for name, module, line in brows:
            if any(under(name, p) for p in ignores) or generated(name):
                continue
            if allow.accepts(name, module, name not in nnames):
                continue
            out.write(line)
    with open(nout, "w") as out:
        for name, module, line in nrows:
            if generated(name):
                continue
            # a NAME or @prefix line accepts an added constant too; removal-only groups never do
            if name in allow.names or any(
                    g[0] == "prefix" and (under(unprivate(name), g[1]) or under(name, g[1]))
                    for g in allow.groups):
                continue
            out.write(line)
    for kind, arg, src, n in allow.groups:
        what = "removed constants" if kind in ("module", "removed-prefix") else "constants (any difference)"
        print(f"allow: @{kind} {arg} ({src}): {n} {what} accepted" + ("" if n else "  [unused]"))
    return allow


def self_test():
    import os
    import tempfile
    d = tempfile.mkdtemp(prefix="declhashes-filter-")
    def w(name, text):
        p = os.path.join(d, name)
        open(p, "w").write(text)
        return p
    base = w("base.tsv", "".join(f"{m}\t{k}\t{n}\t{t}\t-\n" for m, k, n, t in [
        ("Old.Mod", "theorem", "Old.Mod.a", "1"),
        ("Old.Mod", "theorem", "Old.Mod.b", "2"),
        ("Old.Mod", "theorem", "Old.Mod.moved", "3"),
        ("Old.Mod.Sub", "theorem", "Old.Sub.c", "4"),
        ("Old.Other", "theorem", "Pre.x", "5"),
        ("Old.Other", "theorem", "Pre.y", "6"),
        ("Old.Other", "theorem", "Pre.yz", "7"),
        ("Old.Other", "def", "_private.Old.Other.0.Pre.p", "8"),
        ("Keep", "theorem", "Keep.t", "9"),
        ("Keep", "theorem", "Rem.r", "10"),
        ("Keep", "theorem", "Rem.s", "11"),
        ("Keep", "theorem", "Named.n", "12"),
    ]))
    new = w("new.tsv", "".join(f"{m}\t{k}\t{n}\t{t}\t-\n" for m, k, n, t in [
        ("New.Mod", "theorem", "Old.Mod.moved", "33"),   # moved and changed: must stay compared
        ("Keep", "theorem", "Pre.y", "66"),              # changed under @prefix: accepted
        ("Keep", "theorem", "Pre.added", "0"),           # added under @prefix: accepted
        ("Keep", "theorem", "Keep.t", "9"),
        ("Keep", "theorem", "Rem.s", "111"),             # changed under @removed-prefix: compared
    ]))
    allow = w("allow.txt", "# test\n@module Old.Mod\n@module Old.Mod.*  # c\n@prefix Pre\n"
              "@removed-prefix Rem\nNamed.n\n@module Nothing.Here\n")
    bout, nout = os.path.join(d, "b"), os.path.join(d, "n")
    import io, contextlib
    buf = io.StringIO()
    with contextlib.redirect_stdout(buf):
        run(base, new, bout, nout, "0", [], [allow])
    got_b = sorted(l.split("\t")[2] for l in open(bout))
    got_n = sorted(l.split("\t")[2] for l in open(nout))
    want_b = ["Keep.t", "Old.Mod.moved", "Rem.s"]
    want_n = ["Keep.t", "Old.Mod.moved", "Rem.s"]
    out = buf.getvalue()
    bad = []
    if got_b != want_b:
        bad.append(f"base kept {got_b}, expected {want_b}")
    if got_n != want_n:
        bad.append(f"new kept {got_n}, expected {want_n}")
    for frag in ["@module Old.Mod (", ": 2 removed constants accepted",
                 "@module Old.Mod.* (", ": 1 removed constants accepted",
                 "@prefix Pre (", ": 4 constants (any difference) accepted",
                 "@removed-prefix Rem (", "@module Nothing.Here (", "[unused]"]:
        if frag not in out:
            bad.append(f"report lacks {frag!r}:\n{out}")
    # a malformed group line is rejected
    bad_allow = w("bad.txt", "@modules X\n")
    try:
        with contextlib.redirect_stdout(io.StringIO()):
            run(base, new, bout, nout, "0", [], [bad_allow])
        bad.append("a malformed group line was accepted")
    except SystemExit as e:
        if "bad group line" not in str(e):
            bad.append(f"unexpected error {e}")
    if bad:
        print("declhashes-filter self-test FAILED:\n  " + "\n  ".join(bad))
        sys.exit(1)
    print("declhashes-filter self-test: per-name, @prefix, @removed-prefix and @module (exact and M.*) "
          "groups accept exactly the expected differences; a moved-and-changed constant and a changed "
          "constant under a removal-only group stay compared; unused groups are reported; a malformed "
          "group line is rejected")


if __name__ == "__main__":
    if sys.argv[1:] == ["--self-test"]:
        self_test()
    else:
        a = sys.argv[1:]
        if len(a) < 6:
            print(__doc__, file=sys.stderr)
            sys.exit(2)
        run(a[0], a[1], a[2], a[3], a[4], a[5].split(), a[6:])
