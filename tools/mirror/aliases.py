#!/usr/bin/env python3
# Copyright (c) Meta Platforms, Inc. and affiliates.
#
# Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).

"""List the deprecation aliases of the port as a rename map (old<TAB>new).

usage: python3 -I tools/mirror/aliases.py [--env] [--base DUMP.tsv] [--append MAP.tsv] [--root DIR]

The renaming tracks leave an alias for every renamed or moved declaration used outside their
files: a name-resolution alias (`mirror_alias old => new`, or `export N (x ...)` for a move to the
per-file namespace; CONVENTIONS amendment P1) or a deprecated wrapper
(`@[deprecated new (since := "ccport")] abbrev old := @new`). This script lists them as
`old<TAB>new` lines with full names, sorted, on stdout:

- default: from the sources under CompCert/ (no build needed). Namespaces (`namespace`/`end`) are
  tracked; `old` is the full name of the declaration that carries the attribute; `new` is resolved
  like Lean does for a name written inside the current namespaces (innermost first) against the
  declarations of the port, and kept as written (with a warning on stderr) when no declaration
  matches;
- `--env`: from the built environment, through the Lean helper
  (`lake env lean --run tools/mirror/declhashes.lean aliases`), which reads the deprecation
  attribute itself (exact, but needs `lake build`).

`--base DUMP.tsv` keeps only the rows whose old name is a constant of DUMP (a declhashes dump of
the base) and whose new name is not: the renames, without the convenience exports
(`export T (C1 C2)` of constructors). With `--append`, the canonical base dump
($DECLHASHES_BASE or the newest declhashes-canon-*.tsv of $DECLHASHES_CANON_DIR, default
~/.cache/compcertlean/declhashes) is used by
default when it exists.

`--append MAP.tsv` merges the result into MAP.tsv (union, sorted, comments kept at the top) instead
of printing it: a track runs `python3 -I tools/mirror/aliases.py --append tools/mirror/renames.tsv`
before committing its renames, so that the cumulative map survives the removal of the aliases in
wave D. `tools/tiers/declhashes-check.sh` uses renames.tsv plus the aliases of the current tree.
"""
import glob, os
import re
import subprocess
import sys
import tempfile

IDENT = r"(?:«[^»]*»|[A-Za-z_][A-Za-z0-9_'!?₀-₉]*)"
QUAL = rf"{IDENT}(?:\.{IDENT})*"
DECL_KW = r"(?:def|theorem|abbrev|instance|opaque|structure|inductive|class|axiom)"
MODS = r"(?:(?:private|protected|noncomputable|partial|unsafe|nonrec|public|meta)\s+)*"
ATTR = re.compile(r"@\[([^\]]*)\]")
DEPR = re.compile(rf"(?:^|,)\s*deprecated\s+({QUAL})")
DECL = re.compile(rf"^\s*(?:@\[[^\]]*\]\s*)*{MODS}({DECL_KW})\s+({QUAL})")
FIELD = re.compile(rf"^\s+\(?({IDENT}(?:\s+{IDENT})*)\s*:[^=]")
CTOR = re.compile(rf"^\s*\|\s*({IDENT})")
MKCTOR = re.compile(rf"^\s+({IDENT})\s*::")
NS = re.compile(rf"^\s*namespace\s+({QUAL})")
SECTION = re.compile(rf"^\s*(?:noncomputable\s+)?section(?:\s+({QUAL}))?\s*$")
END = re.compile(rf"^\s*end(?:\s+({QUAL}))?\s*$")
MIRROR_ALIAS = re.compile(rf"^\s*mirror_alias\s+({QUAL})\s*=>\s*({QUAL})")
EXPORT = re.compile(rf"^\s*export\s+({QUAL})\s*\(([^)]*)\)")


def strip_comments(text):
    out, depth, i, n = [], 0, 0, len(text)
    while i < n:
        if text.startswith("/-", i):
            depth += 1; i += 2; continue
        if depth > 0 and text.startswith("-/", i):
            depth -= 1; i += 2; continue
        if depth == 0 and text.startswith("--", i):
            j = text.find("\n", i)
            if j < 0:
                break
            i = j; continue
        if depth == 0 or text[i] == "\n":
            out.append(text[i])
        i += 1
    return "".join(out)


def scan(path):
    """Yield (kind, data) events: ('decl', fullname), ('alias', (old_full, new_written, nsstack))."""
    lines = strip_comments(open(path, encoding="utf-8", errors="replace").read()).split("\n")
    stack = []  # list of (kind, name): kind 'ns' or 'sec'
    pending = None  # deprecated target waiting for its declaration
    container = None  # (kind, fullname) of the structure/inductive whose body follows
    for line in lines:
        if container and line.strip():
            if not line[0].isspace() and not line.lstrip().startswith("|"):
                container = None
            else:
                kind, cname = container
                if kind == "inductive":
                    for c in re.finditer(rf"\|\s*({IDENT})", line):
                        yield "decl", f"{cname}.{c.group(1)}"
                    continue
                m = MKCTOR.match(line)
                if m:
                    yield "decl", f"{cname}.{m.group(1)}"; continue
                m = FIELD.match(line)
                if m:
                    for fld in m.group(1).split():
                        yield "decl", f"{cname}.{fld}"
                    continue
        m = NS.match(line)
        if m:
            stack.append(("ns", m.group(1))); continue
        m = SECTION.match(line)
        if m:
            stack.append(("sec", m.group(1) or "")); continue
        m = END.match(line)
        if m and stack:
            stack.pop(); continue
        m = MIRROR_ALIAS.match(line)
        if m:
            ns = ".".join(n for k, n in stack if k == "ns")
            yield "alias", ((f"{ns}.{m.group(1)}" if ns else m.group(1)), m.group(2), ns)
            continue
        m = EXPORT.match(line)
        if m:
            ns = ".".join(n for k, n in stack if k == "ns")
            for x in m.group(2).split():
                yield "alias", ((f"{ns}.{x}" if ns else x), f"{m.group(1)}.{x}", ns)
            continue
        for a in ATTR.finditer(line):
            d = DEPR.search(a.group(1))
            if d:
                pending = d.group(1)
        m = DECL.match(line)
        if m:
            ns = ".".join(n for k, n in stack if k == "ns")
            name = m.group(2)
            full = name[len("_root_."):] if name.startswith("_root_.") else (f"{ns}.{name}" if ns else name)
            yield "decl", full
            if m.group(1) in ("structure", "class", "inductive"):
                container = ("inductive" if m.group(1) == "inductive" else "structure", full)
                rest = line[m.end():]
                for c in re.finditer(rf"\|\s*({IDENT})", rest) if m.group(1) == "inductive" else []:
                    yield "decl", f"{full}.{c.group(1)}"
            if pending:
                yield "alias", (full, pending, ns)
                pending = None


def from_sources(root):
    decls, aliases = set(), []
    for d, _, files in os.walk(os.path.join(root, "CompCert")):
        for f in sorted(files):
            if f.endswith(".lean"):
                for kind, data in scan(os.path.join(d, f)):
                    if kind == "decl":
                        decls.add(data)
                    else:
                        aliases.append(data)
    out = set()
    for old, new, ns in aliases:
        parts = ns.split(".") if ns else []
        cands = [".".join(parts[:i] + [new]) for i in range(len(parts), -1, -1)]
        hit = next((c for c in cands if c in decls), None)
        if hit is None:
            print(f"aliases.py: cannot resolve `{new}` (alias {old}); kept as written", file=sys.stderr)
            hit = new
        out.add((old, hit))
    return sorted(out)


def from_env(root):
    with tempfile.TemporaryDirectory() as t:
        out = os.path.join(t, "aliases.tsv")
        subprocess.run(["lake", "env", "lean", "--run", "tools/mirror/declhashes.lean", "aliases", out],
                       cwd=root, check=True, stdout=sys.stderr)
        return sorted(tuple(l.rstrip("\n").split("\t")[:2]) for l in open(out) if l.strip())


def main(argv):
    root = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
    env, append, base = False, None, None
    it = iter(argv)
    for a in it:
        if a == "--env":
            env = True
        elif a == "--append":
            append = next(it)
        elif a == "--base":
            base = next(it)
        elif a == "--root":
            root = next(it)
        else:
            print(__doc__, file=sys.stderr); return 2
    rows = from_env(root) if env else from_sources(root)
    if append and base is None:
        canon = sorted(glob.glob(os.path.join(os.path.expanduser(os.environ.get(
            "DECLHASHES_CANON_DIR") or "~/.cache/compcertlean/declhashes"), "declhashes-canon-*.tsv")), key=os.path.getmtime)
        d = os.environ.get("DECLHASHES_BASE") or (canon[-1] if canon else "")
        if os.path.exists(d):
            base = d
            print(f"aliases.py: filtering with the base dump {d}", file=sys.stderr)
    if base:
        names = {l.split("\t")[2] for l in open(base) if l.count("\t") >= 2}
        rows = [(o, n) for o, n in rows if o in names and n not in names]
    if append:
        head, old = [], set()
        if os.path.exists(append):
            for l in open(append):
                if l.startswith("#") or not l.strip():
                    head.append(l)
                else:
                    old.add(tuple(l.rstrip("\n").split("\t")[:2]))
        allrows = sorted(old | set(rows))
        with open(append, "w") as f:
            f.writelines(head)
            f.writelines(f"{o}\t{n}\n" for o, n in allrows)
        print(f"aliases.py: {len(rows)} aliases, {len(allrows) - len(old)} new rows in {append}", file=sys.stderr)
    else:
        sys.stdout.writelines(f"{o}\t{n}\n" for o, n in rows)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
