#!/usr/bin/env python3
# Copyright (c) Meta Platforms, Inc. and affiliates.
#
# Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).

"""Mirror fidelity metrics: each Rocq file of CompCert 3.17 against its Lean mirror file.

usage:
  python3 -I tools/mirror/coverage.py [options] [ROCQ_FILE...]     (default: every row of mapping.tsv)
    -v               per file: the missing Rocq names, the private Rocq-named declarations, the
                     interleaved public Lean-only declarations, all Lean-only declarations, the
                     order breaks
    --tsv OUT        write the per-file table (columns below) to OUT ('-' = stdout)
    --old            also compute the old-style coverage (below) for every file, not only todo ones
    --lean-root DIR  the port checkout to measure (default: the one containing this script)
    --rocq DIR       the extracted CompCert-3.17 tree (default: $CCPORT_ROCQ, else
                     ${XDG_CACHE_HOME:-~/.cache}/ccport/CompCert-3.17, extracted on first use from
                     v3.17.tar.gz (CompCert's release archive, at the root): only the .v/.vp files of the seven directories,
                     regular files only; nothing from it is ever executed)
    --compare BASE.tsv NEW.tsv   non-regression check between two --tsv tables: exit 1 if a file's
                     matched count or number of names in order (in_order: the length of the longest
                     increasing subsequence; the ratio itself may drop when newly matched names are
                     out of place) decreased, or a mirror file disappeared
                     (--allow FILE... exempts files, each with a reason in the journal)

ROCQ_FILE is a path relative to CompCert-3.17 (backend/RTLgen.v).

What is measured (docs/mirror/CONVENTIONS.md §9, tools/mirror/README.md "Metrics"):
- Rocq names of a file: every Definition/Fixpoint/Inductive/Record/Lemma/Theorem/Axiom/... name
  (including inside Modules and Module Types, mutual `with` names and every name of a
  `Scheme A := ... with B := ...`), the constructors of each inductive (a `match ... with | ... end`
  inside a constructor's premise neither ends the list nor adds constructors), the fields of each
  record/class/structure and an explicit record constructor name.
- Mirror files: CompCert/<dir>/<F>.lean plus every CompCert/<dir>/<F>/**.lean sub-module, plus the
  `extra-file` exceptions, concatenated in that order (sub-modules sorted by path).
- A Rocq name `M.x` (module path M inside the file, possibly empty) is matched by the Lean
  declaration `CompCert.<F>.M.x`; a constructor `C` of `M.T` by `CompCert.<F>.M.T.C`, a field `f` of
  record `M.R` by `CompCert.<F>.M.R.f`. Exact names: no case or underscore normalization. Accepted
  variants: the core-name clash rule (modules Int, Int64, Byte, Ptrofs, Float, Float32 at
  `CompCert.<Module>`, CONVENTIONS §2), a trailing `_` for a Rocq name that is a Lean keyword
  (CONVENTIONS §3), and the `lean-name` and `namespace` exceptions.
- matched counts only public (non-`private`) Lean declarations, except for a Rocq section `Let`
  (section-local in Rocq: `private def`, CONVENTIONS P9): any other Rocq name declared `private` in
  Lean cannot be used as Rocq's and is counted in private_rocq instead (review3 Z8).
- coverage = matched / (Rocq names - `omitted` exceptions); the printed headline is
  `matched/rocq_names (omitted k)`, so the omitted names stay visible; order = longest increasing
  subsequence of the Lean positions of the matched names taken in Rocq order / matched (1.00 = same
  order); lean_only = Lean declarations (constructors and fields included) matching no Rocq name, of
  which lean_private are `private`; interleaved = public Lean-only top-level declarations (not
  constructors, fields or notations) placed between the first and the last matched declaration;
  lead_lean_only = Lean-only top-level declarations before the first matched declaration (an old
  block at the top of the file).
- status: `todo` (no mirror file), `stub` (mirror file without declarations), `ported` (coverage
  100 % of the non-omitted Rocq names, no `/-ROCQ` placeholder and no `BODY:` row left),
  `ported-body` (the same, but EXCEPTIONS.md has `BODY:` rows for the file), else `in-progress`;
  `-x` is appended when EXCEPTIONS.md declares the file a stub (`*` row with action `stub`).
- placeholders: the `/-ROCQ ... -/` blocks of tools/mirror/rocq_skel.py still in the mirror files;
  body: the declarations named in EXCEPTIONS.md rows whose reason starts with `BODY:` (CONVENTIONS
  C1: definitions that keep a non-Rocq body, to be revisited).
- old-style coverage (column old_cov, for the files not yet mirrored, or all with --old): the
  survey's normalized metric (lowercase, underscores removed, any dotted suffix of a Lean name)
  over the old modules still listed in mapping.tsv: the starting point of each track.

Columns of --tsv: rocq, mirror, status, rocq_names, matched, omitted, coverage, order, in_order, lean_decls,
lean_only, lean_private, placeholders, body, old_modules, old_cov, private_rocq, interleaved,
lead_lean_only. (--compare reads only matched, in_order and status: compare tables made by the same
version of this script; check-gates.sh measures the base sources with the HEAD script.)

Module Type fields: a Rocq `Module Type S` contributes its `Parameter`/`Axiom` names (`S.x`), which
the fields of the Lean `structure S`/`class S` match (`CompCert.<F>.S.x`, CONVENTIONS §5), like
record fields.

Lean sources are parsed as text (no build needed): `namespace`/`section`/`mutual`/`end` are
tracked, declarations are recognised at the start of a line after attributes and modifiers,
constructors as `| C` lines of an inductive at the indentation of its first constructor (deeper
`|` lines are `match` alternatives; a line `| a | b | c` gives three constructors), fields as the lines of a structure body at the
indentation of its first field. Declarations generated by commands (`deriving`, macros) are not
seen.
"""
import os
import re
import sys
import tarfile
from bisect import bisect_left

HERE = os.path.dirname(os.path.abspath(__file__))
PORT = os.path.dirname(os.path.dirname(HERE))
DIRS = ("lib", "common", "cfrontend", "backend", "x86", "x86_64", "driver")
CLASH_MODULES = {"Int", "Int64", "Byte", "Ptrofs", "Float", "Float32"}
LEAN_KEYWORDS = {
    "fun", "end", "at", "from", "have", "show", "let", "in", "do", "then", "else", "if", "match",
    "with", "by", "where", "deriving", "open", "export", "namespace", "section", "variable",
    "universe", "theorem", "def", "structure", "class", "instance", "inductive", "example", "for",
    "unless", "return", "try", "catch", "finally", "mut", "import", "macro", "syntax", "notation",
    "calc", "suffices", "obtain", "fix", "Type", "Sort", "Prop", "forall", "exists", "abbrev",
    "axiom", "opaque", "private", "protected", "partial", "unsafe", "local", "scoped", "attribute",
    "set_option", "mutual", "nomatch", "nofun", "this", "omit", "include", "extends", "λ",
}

# ---------------------------------------------------------------- Rocq side

ROCQ_KINDS = ("Definition|Fixpoint|CoFixpoint|Inductive|CoInductive|Record|Structure|Variant|Class|"
              "Instance|Function|Let|Nondetfunction|Parameter|Axiom|Lemma|Theorem|Remark|Corollary|"
              "Fact|Proposition|Scheme")
ROCQ_DECL = re.compile(
    r"^\s*(?:#\[[^\]]*\]\s*)?(?:(?:Local|Global|Polymorphic|Monomorphic|Program|Private|Combined)\s+)*"
    rf"({ROCQ_KINDS})\s+([A-Za-z_][A-Za-z0-9_']*)")
ROCQ_WITH = re.compile(r"^\s*with\s+([A-Za-z_][A-Za-z0-9_']*)\s*(?::|\(|\{|$)")
# `Module X.`, `Module X <: S.`, `Module X: S.`, `Module Type X.`, `Module Import X.` open a body;
# `Module X := F(Y).` and `Declare Module X: S.` do not.
ROCQ_MODULE = re.compile(r"^\s*Module\s+(?:Type\s+|Import\s+|Export\s+)?([A-Za-z_][A-Za-z0-9_']*)(?![A-Za-z0-9_'])(.*)$")
ROCQ_END = re.compile(r"^\s*End\s+([A-Za-z_][A-Za-z0-9_']*)\s*\.")
RID = re.compile(r"[A-Za-z_][A-Za-z0-9_']*")


def strip_rocq_comments(text):
    out, depth, i, n, in_str = [], 0, 0, len(text), False
    while i < n:
        c = text[i]
        if depth == 0 and c == '"':
            in_str = not in_str
            out.append(c); i += 1; continue
        if not in_str and text.startswith("(*", i):
            depth += 1; i += 2; continue
        if depth > 0 and text.startswith("*)", i):
            depth -= 1; i += 2; continue
        if depth == 0 or c == "\n":
            out.append(c)
        i += 1
    return "".join(out)


def sentence_from(text, start):
    """The Rocq sentence starting at offset `start` (up to a `.` followed by blank or EOF)."""
    m = re.compile(r"\.(\s|$)").search(text, start)
    return text[start:m.start()] if m else text[start:]


def split_depth0(s, seps, match_end=False):
    """Split s at the given single-character separators occurring at bracket depth 0. With
    `match_end`, a Rocq `match ... end` also counts as a bracket pair, so that the `|` of a match
    inside a constructor's premises does not split the constructor list."""
    parts, depth, cur = [], 0, []
    i, n = 0, len(s)
    while i < n:
        c = s[i]
        if match_end and (c.isalpha() or c == "_") and (i == 0 or not (s[i - 1].isalnum() or s[i - 1] in "_'.")):
            m = RID.match(s, i)
            w = m.group(0)
            if w == "match":
                depth += 1
            elif w == "end" and depth > 0:
                depth -= 1
            cur.append(w); i = m.end(); continue
        if c in "([{":
            depth += 1
        elif c in ")]}":
            depth -= 1
        if depth == 0 and c in seps:
            parts.append("".join(cur)); cur = []
        else:
            cur.append(c)
        i += 1
    parts.append("".join(cur))
    return parts


WORD = re.compile(r"[A-Za-z_][A-Za-z0-9_']*")


def top_level_spans(s):
    """Yield (i, c) for each character of s at depth 0, where both brackets and `match ... end`
    blocks count as nesting (an inner `match x with | A => .. | B => .. end` in a constructor
    premise is not split; review3 A10/E9/G11)."""
    depth, i, n = 0, 0, len(s)
    while i < n:
        c = s[i]
        if c.isalpha() or c == "_":
            m = WORD.match(s, i)
            w = m.group(0)
            if i > 0 and (s[i - 1].isalnum() or s[i - 1] in "_'."):
                i = m.end(); continue
            if w == "match":
                depth += 1
            elif w == "end" and depth > 0:
                depth -= 1
            elif depth == 0:
                yield i, w
            i = m.end(); continue
        if c in "([{":
            depth += 1
        elif c in ")]}":
            depth -= 1
        elif depth == 0:
            yield i, c
        i += 1


def split_top(s, sep):
    """Split s at the top-level occurrences of `sep` (a single character or a word)."""
    parts, last = [], 0
    for i, tok in top_level_spans(s):
        if tok == sep:
            parts.append(s[last:i]); last = i + len(sep)
    parts.append(s[last:])
    return parts


def inductive_ctors(body):
    """Constructor names of the parts of an Inductive sentence: list of (type_name, [ctors])."""
    # cut the trailing `where "notation" := ...` clauses
    body = re.split(r"\swhere\s+\"", body)[0]
    res = []
    for part in split_top(body, "with"):
        m = re.match(r"\s*([A-Za-z_][A-Za-z0-9_']*)", part)
        if not m or ":=" not in part:
            continue
        name = m.group(1)
        # the constructors follow the first `:=` at depth 0
        k = next((i + 2 for i, tok in top_level_spans(part)
                  if tok == ":" and part.startswith(":=", i)), None)
        if k is None:
            continue
        ctors = []
        for alt in split_top(part[k:], "|"):
            mm = RID.match(alt.strip())
            if mm:
                ctors.append(mm.group(0))
        res.append((name, ctors))
    return res


def record_fields(body):
    """(constructor or None, [fields]) of a Record/Structure/Class sentence."""
    k = body.find(":=")
    if k < 0:
        return None, []
    rest = body[k + 2:].strip()
    ctor = None
    m = re.match(r"([A-Za-z_][A-Za-z0-9_']*)\s*\{", rest)
    if m:
        ctor = m.group(1); rest = rest[m.end() - 1:]
    if not rest.startswith("{"):
        # single-method class `Class C := m : T`
        mm = re.match(r"([A-Za-z_][A-Za-z0-9_']*)\s*:", rest)
        return ctor, ([mm.group(1)] if mm else [])
    depth, j = 0, 0
    for j, c in enumerate(rest):
        if c in "([{":
            depth += 1
        elif c in ")]}":
            depth -= 1
            if depth == 0:
                break
    inner = rest[1:j]
    fields = []
    for f in split_depth0(inner, ";"):
        mm = RID.match(f.strip())
        if mm:
            fields.append(mm.group(0))
    return ctor, fields


def rocq_names(path):
    """[(qualified_name, kind, line, parent_or_None)] in file order; constructors and fields have
    kind 'ctor'/'field' and parent the qualified type name."""
    text = strip_rocq_comments(open(path, encoding="utf-8", errors="replace").read())
    lines = text.split("\n")
    offs, o = [], 0
    for line in lines:
        offs.append(o); o += len(line) + 1
    res, modstack, in_decl_kind, seen = [], [], None, set()

    def add(qn, kind, ln, parent=None):
        if qn not in seen:
            seen.add(qn); res.append((qn, kind, ln, parent))

    for ln, line in enumerate(lines, 1):
        m = ROCQ_MODULE.match(line)
        # `Module F (X: S) : T with Definition t := X.t.` opens a body: only a `:=` before `with`
        # makes a module alias (`Module X := F(Y).`).
        if m and ":=" not in re.split(r"\bwith\b", m.group(2))[0]:
            modstack.append(m.group(1)); continue
        m = ROCQ_END.match(line)
        if m and modstack and modstack[-1] == m.group(1):
            modstack.pop(); continue
        m = ROCQ_DECL.match(line)
        if m:
            kind, name = m.group(1), m.group(2)
            in_decl_kind = kind
            qual = ".".join(modstack + [name])
            add(qual, kind, ln)
            if kind in ("Inductive", "CoInductive", "Variant"):
                sent = sentence_from(text, offs[ln - 1] + m.start(2))
                for tname, ctors in inductive_ctors(sent):
                    tq = ".".join(modstack + [tname])
                    if tname != name:
                        add(tq, kind + "-with", ln)
                    for c in ctors:
                        add(f"{tq}.{c}", "ctor", ln, tq)
            elif kind == "Scheme":
                # `Scheme a := Induction for T Sort Prop with b := Induction for U Sort Prop.`
                sent = sentence_from(text, offs[ln - 1] + m.start(2))
                for w in re.finditer(r"\bwith\s+([A-Za-z_][A-Za-z0-9_']*)\s*:=", sent):
                    add(".".join(modstack + [w.group(1)]), "Scheme-with", ln)
                continue
            elif kind in ("Record", "Structure", "Class"):
                sent = sentence_from(text, offs[ln - 1] + m.start(2))
                ctor, fields = record_fields(sent)
                if ctor:
                    add(f"{qual}.{ctor}", "ctor", ln, qual)
                for f in fields:
                    add(f"{qual}.{f}", "field", ln, qual)
            elif kind == "Scheme":
                # `Scheme A := Minimality for T Sort Prop with B := ... with C := ...`
                sent = sentence_from(text, offs[ln - 1] + m.start(2))
                for w in re.finditer(r"\bwith\s+([A-Za-z_][A-Za-z0-9_']*)\s*:=", sent):
                    add(".".join(modstack + [w.group(1)]), "Scheme-with", ln)
            continue
        m = ROCQ_WITH.match(line)
        if m and in_decl_kind in ("Fixpoint", "CoFixpoint", "Lemma", "Theorem", "Function"):
            add(".".join(modstack + [m.group(1)]), in_decl_kind + "-with", ln)
    return res


def rocq_module_types(path):
    """Qualified names of the `Module Type`s of a Rocq file. They are not Rocq names of the metric
    (their `Parameter`s are), but the Lean `structure`/`class` that mirrors one (CONVENTIONS §5) is
    not Lean-only either."""
    text = strip_rocq_comments(open(path, encoding="utf-8", errors="replace").read())
    res, modstack = set(), []
    for line in text.split("\n"):
        m = ROCQ_MODULE.match(line)
        if m and ":=" not in re.split(r"\bwith\b", m.group(2))[0]:
            if re.match(r"^\s*Module\s+Type\s", line):
                res.add(".".join(modstack + [m.group(1)]))
            modstack.append(m.group(1)); continue
        m = ROCQ_END.match(line)
        if m and modstack and modstack[-1] == m.group(1):
            modstack.pop()
    return res


def expected_lean(stem, qn, kind):
    """Lean full names that match the Rocq name qn of file stem."""
    base = f"CompCert.{stem}.{qn}"
    cands = [base]
    first = qn.split(".")[0]
    if "." in qn and first in CLASH_MODULES:
        cands.append(f"CompCert.{qn}")
    last = qn.split(".")[-1]
    if last in LEAN_KEYWORDS:
        cands += [c + "_" for c in cands]
    return cands


def ensure_rocq(rocq_dir):
    marker = os.path.join(rocq_dir, "lib", "Coqlib.v")
    if os.path.exists(marker):
        return rocq_dir
    tar = os.path.join(PORT, "v3.17.tar.gz")
    if not os.path.exists(tar):
        sys.exit(f"coverage.py: no Rocq sources at {rocq_dir} and no {tar}")
    os.makedirs(rocq_dir, exist_ok=True)
    pat = re.compile(r"^CompCert-3\.17/(%s)/[A-Za-z0-9_]+\.vp?$" % "|".join(DIRS))
    with tarfile.open(tar) as t:
        for mem in t.getmembers():
            if mem.isfile() and pat.match(mem.name):
                rel = mem.name[len("CompCert-3.17/"):]
                dst = os.path.join(rocq_dir, rel)
                os.makedirs(os.path.dirname(dst), exist_ok=True)
                with t.extractfile(mem) as src, open(dst, "wb") as out:
                    out.write(src.read())
    return rocq_dir

# ---------------------------------------------------------------- Lean side

LIDENT = r"(?:«[^»]*»|[A-Za-z_][A-Za-z0-9_'!?₀-₉]*)"
LQUAL = rf"{LIDENT}(?:\.{LIDENT})*"
LMODS = r"(?:(?:private|protected|noncomputable|partial|unsafe|nonrec|scoped|local|public|meta)\s+)*"
LEAN_DECL = re.compile(
    rf"^(\s*)(?:@\[[^\]]*\]\s*)*({LMODS})"
    r"(def|theorem|lemma|abbrev|inductive|coinductive|structure|class\s+inductive|class|instance|opaque|axiom)"
    rf"\s+(?:\(priority\s*:=\s*[^)]*\)\s+)?({LQUAL})(?=[\s:({{\[]|$)")
LEAN_NOTATION = re.compile(rf"^\s*(?:local\s+|scoped\s+)?notation\s+(?:\([^)]*\)\s+)?\"({LIDENT})\"")
LEAN_NS = re.compile(rf"^\s*namespace\s+({LQUAL})\s*$")
LEAN_SECTION = re.compile(rf"^\s*(?:(?:noncomputable|public)\s+)*section(?:\s+({LQUAL}))?\s*$")
LEAN_MUTUAL = re.compile(r"^\s*mutual\s*$")
LEAN_END = re.compile(rf"^\s*end(?:\s+({LQUAL}))?\s*$")
LEAN_CTOR = re.compile(rf"\|\s*({LIDENT})")
LEAN_CTOR_ALT = re.compile(rf"\|\s*({LIDENT})\s*(?=\||$)")
LEAN_MK = re.compile(rf"^\s+({LIDENT})\s*::")
LEAN_FIELD = re.compile(rf"^(\s+)\(?((?:{LIDENT}\s+)*{LIDENT})\s*(?:\([^)]*\)\s*|\{{[^}}]*\}}\s*|\[[^\]]*\]\s*)*:(?!=)")


def strip_lean_comments(text):
    out, depth, i, n = [], 0, 0, len(text)
    in_str = False
    while i < n:
        c = text[i]
        if depth == 0 and in_str:
            out.append(c)
            if c == "\\" and i + 1 < n:
                out.append(text[i + 1]); i += 2; continue
            if c == '"':
                in_str = False
            i += 1; continue
        if depth == 0 and c == '"':
            in_str = True; out.append(c); i += 1; continue
        if text.startswith("/-", i):
            depth += 1; i += 2; continue
        if depth > 0 and text.startswith("-/", i):
            depth -= 1; i += 2; continue
        if depth == 0 and text.startswith("--", i):
            j = text.find("\n", i)
            if j < 0:
                break
            i = j; continue
        if depth == 0 or c == "\n":
            out.append(c)
        i += 1
    return "".join(out)


def lean_decls(path):
    """[(full_name, kind, line, private)] in file order, constructors and fields included."""
    text = strip_lean_comments(open(path, encoding="utf-8", errors="replace").read())
    res, stack = [], []
    container = None   # [kind, fullname, field_indent]

    def ns():
        return ".".join(n for k, n in stack if k == "ns" and n)

    def full(name):
        if name.startswith("_root_."):
            return name[len("_root_."):]
        n = ns()
        return f"{n}.{name}" if n else name

    for ln, line in enumerate(text.split("\n"), 1):
        if container and line.strip():
            kind, cname, ind = container
            lead = len(line) - len(line.lstrip())
            if lead == 0 and not line.lstrip().startswith("|"):
                container = None
            elif kind == "inductive":
                # a constructor line starts with `|` at the indentation of the first constructor;
                # deeper `|` lines are the alternatives of a `match` in a premise (review3 A10)
                if line.lstrip().startswith("|") and (ind is None or lead == ind):
                    container[2] = lead
                    alts = LEAN_CTOR_ALT.findall(line.strip())
                    if alts and "".join(LEAN_CTOR_ALT.sub("", line.strip()).split()) == "":
                        names = alts            # `| a | b | c`: several bare constructors
                    else:
                        names = [LEAN_CTOR.search(line).group(1)]
                    for c in names:
                        res.append((f"{cname}.{c}", "ctor", ln, False))
                continue
            else:
                m = LEAN_MK.match(line)
                if m and (ind is None or lead == ind):
                    res.append((f"{cname}.{m.group(1)}", "ctor", ln, False)); continue
                m = LEAN_FIELD.match(line)
                if m and (ind is None or lead == ind):
                    container[2] = lead
                    for f in m.group(2).split():
                        res.append((f"{cname}.{f}", "field", ln, False))
                continue
        m = LEAN_NS.match(line)
        if m:
            stack.append(("ns", m.group(1))); continue
        m = LEAN_SECTION.match(line)
        if m:
            stack.append(("sec", m.group(1) or "")); continue
        if LEAN_MUTUAL.match(line):
            stack.append(("mutual", "")); continue
        m = LEAN_END.match(line)
        if m:
            if stack:
                stack.pop()
            continue
        m = LEAN_DECL.match(line)
        if m:
            mods, kw, name = m.group(2), m.group(3), m.group(4)
            kw = "class" if kw.startswith("class") and "inductive" not in kw else kw
            fn = full(name)
            res.append((fn, kw.split()[-1], ln, "private" in mods.split()))
            if kw in ("inductive", "coinductive") or kw.startswith("class") and "inductive" in kw:
                container = ["inductive", fn, None]
                rest = line[m.end():]
                for c in LEAN_CTOR.finditer(rest):
                    res.append((f"{fn}.{c.group(1)}", "ctor", ln, False))
            elif kw in ("structure", "class"):
                container = ["structure", fn, None]
            continue
        m = LEAN_NOTATION.match(line)
        if m:
            res.append((full(m.group(1)), "notation", ln, False))
    return res


def lis_len(seq):
    tails = []
    for x in seq:
        k = bisect_left(tails, x)
        if k == len(tails):
            tails.append(x)
        else:
            tails[k] = x
    return len(tails)

# ---------------------------------------------------------------- tables

def read_mapping(path=os.path.join(HERE, "mapping.tsv")):
    rows = []
    for line in open(path, encoding="utf-8"):
        if line.startswith("#") or not line.strip():
            continue
        c = line.rstrip("\n").split("\t")
        c += [""] * (4 - len(c))
        if c[0] == "rocq":
            continue
        rows.append({"rocq": c[0], "mirror": c[1], "status": c[2],
                     "old": [m for m in c[3].split() if m]})
    return rows


def empty_exc():
    return {"omitted": set(), "lean-name": {}, "stub": False, "extra-file": [], "namespace": {},
            "body": set()}


def base_status(status):
    """`ported`, `ported-body`, `in-progress`, `stub` or `todo` (without the `-x` suffix)."""
    return status[:-2] if status.endswith("-x") else status


PLACEHOLDER = re.compile(r"/-ROCQ\b")


def read_exceptions(path):
    """EXCEPTIONS.md table rows: | rocq file | declaration | action | reason |.
    Returns {rocq: {"omitted": set, "lean-name": {qn: [names]}, "stub": bool, "extra-file": [..],
    "namespace": {rocq module path: Lean namespace}}} (format: tools/mirror/README.md)."""
    ex = {}
    if not os.path.exists(path):
        return ex
    for line in open(path, encoding="utf-8"):
        if not line.lstrip().startswith("|"):
            continue
        cells = [c.strip().strip("`") for c in line.strip().strip("|").split("|")]
        if len(cells) < 3 or not re.search(r"\.vp?$", cells[0]):
            continue
        rocq, decl, action = cells[0], cells[1], cells[2]
        e = ex.setdefault(rocq, empty_exc())
        # CONVENTIONS C1: a definition that keeps a non-Rocq body has a row whose reason starts
        # with `BODY:` (any action; port-int uses the action `body`)
        if len(cells) > 3 and cells[3].startswith("BODY:"):
            e["body"].update(d.strip() for d in decl.split(",") if d.strip())
        words = action.split()
        if not words:
            continue
        if words[0] == "omitted":
            e["omitted"].update(d.strip() for d in decl.split(","))
        elif words[0] == "lean-name" and len(words) > 1:
            e["lean-name"].setdefault(decl, []).append(words[1])
        elif words[0] == "stub" and decl == "*":
            e["stub"] = True
        elif words[0] == "extra-file" and len(words) > 1:
            e["extra-file"].append(words[1])
        elif words[0] == "namespace" and len(words) > 1:
            e["namespace"][decl] = words[1]
    return ex


def mirror_files(root, mirror, extra):
    files = []
    p = os.path.join(root, mirror)
    if os.path.exists(p):
        files.append(p)
    sub = p[:-len(".lean")]
    if os.path.isdir(sub):
        for d, _, fs in os.walk(sub):
            files += sorted(os.path.join(d, f) for f in fs if f.endswith(".lean"))
    for x in extra:
        q = os.path.join(root, x)
        if os.path.exists(q):
            files.append(q)
    return files


def norm(name):
    return name.replace("«", "").replace("»", "").split(".")[-1].replace("_", "").lower()


def norm_keys(name):
    parts = name.replace("«", "").replace("»", "").split(".")
    return {"".join(parts[i:]).replace("_", "").lower() for i in range(len(parts))}


def old_coverage(rnames, root, old_modules):
    keys = set()
    present = 0
    for m in old_modules:
        p = os.path.join(root, m.replace(".", "/") + ".lean")
        if not os.path.exists(p):
            continue
        present += 1
        for fn, kind, ln, priv in lean_decls(p):
            keys |= norm_keys(fn)
    tops = [qn for qn, kind, ln, parent in rnames if kind not in ("ctor", "field")]
    if not tops or not present:
        return None
    hit = sum(1 for qn in tops if norm(qn) in keys)
    return hit / len(tops)


def measure(root, rocq_dir, row, exceptions, want_old=False):
    rocq = row["rocq"]
    stem = os.path.splitext(os.path.basename(rocq))[0]
    rnames = rocq_names(os.path.join(rocq_dir, rocq))
    ex = exceptions.get(rocq, empty_exc())
    files = mirror_files(root, row["mirror"], ex["extra-file"])
    ldecls = []
    for f in files:
        ldecls += [(fn, kind, ln, priv, f) for fn, kind, ln, priv in lean_decls(f)]
    pos, pos_priv = {}, {}
    for i, d in enumerate(ldecls):
        (pos_priv if d[3] else pos).setdefault(d[0], i)
    matched, missing, positions, used = [], [], [], set()
    private_rocq = []   # Rocq names declared `private` in Lean: not usable as Rocq's (review3 Z8/Z9)
    omitted = 0
    for qn, kind, ln, parent in rnames:
        if qn in ex["omitted"]:
            omitted += 1; continue
        cands = expected_lean(stem, qn, kind) + ex["lean-name"].get(qn, [])
        parts = qn.split(".")
        for i in range(len(parts) - 1, 0, -1):
            target = ex["namespace"].get(".".join(parts[:i]))
            if target:
                target = f"CompCert.{stem}" if target == "-" else target
                cands.append(".".join([target] + parts[i:]))
                break
        hit = next((c for c in cands if c in pos), None)
        phit = None if hit else next((c for c in cands if c in pos_priv), None)
        if phit is not None and kind == "Let":
            hit = phit          # a section `Let` is section-local in Rocq: `private def` (P9)
            positions.append(pos_priv[hit]); matched.append(qn); used.add(hit)
            continue
        if phit is not None:
            private_rocq.append((qn, kind, ln, pos_priv[phit])); used.add(phit)
        elif hit is None:
            missing.append((qn, kind, ln))
        else:
            matched.append(qn); positions.append(pos[hit]); used.add(hit)
    for mt in rocq_module_types(os.path.join(rocq_dir, rocq)):
        for c in expected_lean(stem, mt, "Module Type"):
            if c in pos:
                used.add(c)
    lean_only = [d for d in ldecls if d[0] not in used]
    n = len(rnames) - omitted
    exists = os.path.exists(os.path.join(root, row["mirror"]))
    placeholders = sum(len(PLACEHOLDER.findall(open(f, encoding="utf-8", errors="replace").read()))
                       for f in files)
    complete = len(matched) == n and placeholders == 0
    status = "todo" if not exists else (
        "stub" if not ldecls and not placeholders else (
            ("ported-body" if ex["body"] else "ported") if complete else "in-progress"))
    if ex["stub"]:
        status += "-x"
    order = lis_len(positions) / len(positions) if positions else 0.0
    # Lean-only declarations around the Rocq text (review3 Z9e, G11): public top-level ones placed
    # between the first and the last matched declaration, and all top-level ones before the first
    top = [(i, d) for i, d in enumerate(ldecls)
           if d[0] not in used and d[1] not in ("ctor", "field", "notation")]
    lo, hi = (min(positions), max(positions)) if positions else (0, -1)
    interleaved = [d for i, d in top if lo < i < hi and not d[3]]
    lead = [d for i, d in top if positions and i < lo]
    oldc = old_coverage(rnames, root, row["old"]) if (want_old or status.startswith("todo")) else None
    # order breaks: matched names not in the LIS, for -v
    return {
        "rocq": rocq, "mirror": row["mirror"], "status": status, "rocq_names": len(rnames),
        "matched": len(matched), "omitted": omitted, "coverage": (len(matched) / n if n else 1.0),
        "order": order, "in_order": lis_len(positions), "lean_decls": len(ldecls), "lean_only": len(lean_only),
        "lean_private": sum(1 for d in lean_only if d[3]),
        "placeholders": placeholders, "body": len(ex["body"]),
        "private_rocq": len(private_rocq), "interleaved": len(interleaved), "lead_lean_only": len(lead),
        "private_rocq_list": private_rocq, "interleaved_list": interleaved,
        "old_modules": len([m for m in row["old"]
                            if os.path.exists(os.path.join(root, m.replace(".", "/") + ".lean"))]),
        "old_cov": oldc, "missing": missing, "lean_only_list": lean_only,
        "matched_list": list(zip(matched, positions)), "ldecls": ldecls,
    }


COLUMNS = ["rocq", "mirror", "status", "rocq_names", "matched", "omitted", "coverage", "order",
           "in_order", "lean_decls", "lean_only", "lean_private", "placeholders", "body", "old_modules",
           "old_cov", "private_rocq", "interleaved", "lead_lean_only"]


def fmt(r, c):
    v = r[c]
    if c in ("coverage", "order"):
        return f"{v:.3f}"
    if c == "old_cov":
        return "-" if v is None else f"{v:.3f}"
    return str(v)


def run_all(root=PORT, rocq_dir=None, files=None, want_old=False):
    rocq_dir = ensure_rocq(rocq_dir or os.environ.get("CCPORT_ROCQ") or os.path.join(
        os.environ.get("XDG_CACHE_HOME", os.path.expanduser("~/.cache")), "ccport", "CompCert-3.17"))
    rows = read_mapping()
    if files:
        rows = [r for r in rows if r["rocq"] in files]
        missing = set(files) - {r["rocq"] for r in rows}
        if missing:
            sys.exit(f"coverage.py: not in mapping.tsv: {' '.join(sorted(missing))}")
    exceptions = read_exceptions(os.path.join(root, "docs", "mirror", "EXCEPTIONS.md"))
    return [measure(root, rocq_dir, r, exceptions, want_old) for r in rows]


def read_tsv(path):
    out = {}
    for line in open(path):
        c = line.rstrip("\n").split("\t")
        if c[0] == "rocq":
            hdr = c; continue
        out[c[0]] = dict(zip(hdr, c))
    return out


def compare(base, new, allow):
    b, n = read_tsv(base), read_tsv(new)
    bad = []
    for f, r in b.items():
        if f in allow:
            continue
        if f not in n:
            bad.append(f"{f}: missing from the new table"); continue
        s = n[f]
        if base_status(r["status"]) != "todo" and base_status(s["status"]) == "todo":
            bad.append(f"{f}: mirror file disappeared ({r['mirror']})")
        if int(s["matched"]) < int(r["matched"]):
            bad.append(f"{f}: matched {r['matched']} -> {s['matched']}")
        # order: the number of names in Rocq order (the longest increasing subsequence) must not
        # decrease; the ratio may drop when newly matched names are out of place
        if int(s.get("in_order", 0)) < int(r.get("in_order", 0)):
            bad.append(f"{f}: names in order {r['in_order']} -> {s['in_order']} (order {r['order']} -> {s['order']})")
    for x in bad:
        print("REGRESSION", x)
    up = [f for f in n if f in b and (int(n[f]["matched"]) > int(b[f]["matched"]))]
    print(f"metrics: {len(b)} files compared, {len(bad)} regressions, {len(up)} files improved")
    return 1 if bad else 0


def main(argv):
    verbose, tsv, want_old, root, rocq_dir, files = False, None, False, PORT, None, []
    it = iter(argv)
    for a in it:
        if a == "-v":
            verbose = True
        elif a == "--tsv":
            tsv = next(it)
        elif a == "--old":
            want_old = True
        elif a == "--lean-root":
            root = os.path.abspath(next(it))
        elif a == "--rocq":
            rocq_dir = next(it)
        elif a == "--compare":
            base, new = next(it), next(it)
            allow = set()
            rest = list(it)
            if rest and rest[0] == "--allow":
                allow = set(rest[1:])
            return compare(base, new, allow)
        elif a in ("-h", "--help"):
            print(__doc__); return 0
        else:
            files.append(a)
    res = run_all(root, rocq_dir, files or None, want_old)
    if tsv:
        out = sys.stdout if tsv == "-" else open(tsv, "w")
        out.write("\t".join(COLUMNS) + "\n")
        for r in res:
            out.write("\t".join(fmt(r, c) for c in COLUMNS) + "\n")
        if out is not sys.stdout:
            out.close()
    if not tsv or tsv != "-":
        for r in res:
            om = f" (omitted {r['omitted']})" if r["omitted"] else ""
            print(f"{r['rocq']:32} {r['status']:11} {r['matched']:4}/{r['rocq_names']}{om:<14} "
                  f"{100 * r['coverage']:5.1f}%  order {r['order']:.2f}  lean-only {r['lean_only']}"
                  f" (private {r['lean_private']})"
                  + (f"  private-rocq {r['private_rocq']}" if r["private_rocq"] else "")
                  + (f"  interleaved {r['interleaved']}" if r["interleaved"] else "")
                  + (f"  lead {r['lead_lean_only']}" if r["lead_lean_only"] else "")
                  + (f"  placeholders {r['placeholders']}" if r["placeholders"] else "")
                  + (f"  body {r['body']}" if r["body"] else "")
                  + ("" if r["old_cov"] is None else f"  old-style {100 * r['old_cov']:.0f}%"
                     f" over {r['old_modules']} old modules"))
            if verbose:
                for qn, kind, ln in r["missing"]:
                    print(f"    missing   {kind:12} {qn}  (Rocq line {ln})")
                for qn, kind, ln, i in r["private_rocq_list"]:
                    d = r["ldecls"][i]
                    print(f"    private   {kind:12} {qn}  ({os.path.relpath(d[4], root)}:{d[2]}; Rocq line {ln})")
                for fn, kind, ln, priv, f in r["interleaved_list"]:
                    print(f"    interleaved {kind:10} {fn}  ({os.path.relpath(f, root)}:{ln}, public Lean-only"
                          " between Rocq declarations)")
                for fn, kind, ln, priv, f in r["lean_only_list"]:
                    print(f"    lean-only {kind:12} {fn}  ({os.path.relpath(f, root)}:{ln}"
                          f"{', private' if priv else ''})")
                ps = [p for _, p in r["matched_list"]]
                prev = -1
                for qn, p in r["matched_list"]:
                    if p < prev:
                        print(f"    order     {qn} comes before the previous matched name in Lean")
                    prev = max(prev, p)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
