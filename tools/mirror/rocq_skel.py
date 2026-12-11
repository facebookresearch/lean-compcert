#!/usr/bin/env python3
# Copyright (c) Meta Platforms, Inc. and affiliates.
#
# Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).

"""Generate a Lean mirror-file skeleton from a CompCert Rocq file.

Usage:
  python3 -I tools/mirror/rocq_skel.py <rocq-root> <dir>/<F>.v [-o out.lean]

  <rocq-root> is the extracted CompCert-3.17 directory (used to resolve `Require Import`
  names to their directory).

What it does (CONVENTIONS.md §2, §4, §6):
  - transcribes every Rocq comment at its place:
      (** * T *)   -> /-! # T -/        (** ** T *) -> /-! ## T -/   (** *** T *) -> /-! ### T -/
      (** text *)  -> /-- text -/ when a declaration follows, else /-! text -/
      (* text *)   -> /- text -/        (**r text *) -> -- text (right-of-code comment)
    with coqdoc code spans `[x]` turned into `` `x` `` (nested brackets kept);
  - `Require Import A B.` -> `import CompCert.<dir>.A ...` (at the top) and `open CompCert.A ...`;
  - `Section S.`/`End S.` -> `section S`/`end S`; `Module M.`/`End M.` -> `namespace M`/`end M`;
  - `Hint`, `Ltac`, `Local/Global Opaque|Transparent`, `Arguments`, `Set/Unset` lines ->
    `-- Rocq: ...` comments (convention §4);
  - every other vernacular sentence (Definition, Lemma, Inductive, Variable, ...) becomes a
    placeholder block `/-ROCQ <sentence> -/`, to be replaced by its Lean translation; proofs
    (`Proof. ... Qed.`, tactic scripts, `Next Obligation`) are dropped.
  The whole content is wrapped in `namespace CompCert.<F>` ... `end CompCert.<F>`.

`grep -n '/-ROCQ' <file>` lists the placeholders still to translate.
"""
import os
import re
import sys

PROOF_END = re.compile(r"^(Qed|Defined|Admitted|Save|Abort)\b")
GOAL_KINDS = {"Lemma", "Theorem", "Remark", "Corollary", "Fact", "Proposition", "Example"}
DEF_KINDS = {"Definition", "Fixpoint", "Let", "Instance", "Function", "CoFixpoint", "Program"}
COMMENT_LIKE = re.compile(
    r"^(?:#\[[^\]]*\]\s*)?(?:(?:Local|Global|Export)\s+)*"
    r"(Hint|Ltac|Opaque|Transparent|Arguments|Set|Unset|Declare|Create|Obligation|Tactic|"
    r"Generalizable|Implicit|Typeclasses|Scheme|Open|Close|Bind|Delimit|Coercion|Existing)\b")


def tokenize(text):
    """Yield ('comment', text) and ('sentence', text) items in order."""
    i, n = 0, len(text)
    buf = []
    while i < n:
        if text.startswith("(*", i):
            if "".join(buf).strip():
                pass
            depth, j = 1, i + 2
            while j < n and depth:
                if text.startswith("(*", j):
                    depth += 1; j += 2
                elif text.startswith("*)", j):
                    depth -= 1; j += 2
                else:
                    j += 1
            if "".join(buf).strip():
                # comment inside a sentence: keep it in the sentence text
                buf.append(text[i:j])
            else:
                buf = []
                yield ("comment", text[i:j])
            i = j
            continue
        c = text[i]
        if c == '"':
            j = text.find('"', i + 1)
            j = n - 1 if j < 0 else j
            buf.append(text[i:j + 1]); i = j + 1; continue
        if c == "." and (i + 1 == n or text[i + 1].isspace()) and not (i > 0 and text[i - 1] == "."):
            buf.append(".")
            s = "".join(buf).strip()
            if s:
                yield ("sentence", s)
            buf = []
            i += 1
            continue
        buf.append(c)
        i += 1
    if "".join(buf).strip():
        yield ("sentence", "".join(buf).strip())


def coqdoc_spans(s):
    """[x] -> `x` (outermost brackets only)."""
    out, depth, cur = [], 0, []
    for ch in s:
        if ch == "[":
            if depth == 0:
                cur = []
            else:
                cur.append(ch)
            depth += 1
        elif ch == "]" and depth > 0:
            depth -= 1
            if depth == 0:
                out.append("`" + "".join(cur) + "`")
            else:
                cur.append(ch)
        elif depth > 0:
            cur.append(ch)
        else:
            out.append(ch)
    if depth > 0:
        out.append("[" + "".join(cur))
    return "".join(out)


def lean_comment(c, next_is_decl):
    body = c[2:-2]
    if re.match(r"^\*r\s", body):
        # coqdoc's `(**r text *)`: a comment at the right of the code line; Lean: `-- text`
        return "-- " + " ".join(coqdoc_spans(body[2:]).split())
    if body.startswith("*") and not body.startswith("**"):
        inner = body[1:]
        m = re.match(r"^\s*(\*+)\s+(.*?)\s*$", inner, re.S)
        if m:
            return "/-! " + "#" * len(m.group(1)) + " " + coqdoc_spans(m.group(2)) + " -/"
        txt = coqdoc_spans(inner.strip("\n"))
        txt = txt.strip()
        return ("/-- " if next_is_decl else "/-! ") + txt + " -/"
    # plain comment (including the header boxes): keep the text verbatim, swap delimiters
    return "/-" + coqdoc_spans(body).replace("-/", "- /") + "-/"


def first_word(s):
    s = re.sub(r"^#\[[^\]]*\]\s*", "", s)
    s = re.sub(r"^(?:(?:Local|Global|Polymorphic|Program|Private)\s+)+", "", s)
    m = re.match(r"([A-Za-z_]+)", s)
    return m.group(1) if m else ""


def is_decl_sentence(s):
    w = first_word(s)
    return w in GOAL_KINDS or w in DEF_KINDS or w in {
        "Inductive", "CoInductive", "Record", "Structure", "Variant", "Class", "Parameter",
        "Axiom", "Nondetfunction", "Variable", "Variables", "Hypothesis", "Hypotheses",
        "Context", "Notation", "Infix"}


def opens_goal(s):
    w = first_word(s)
    if w in GOAL_KINDS:
        return True
    if w in DEF_KINDS or w == "Instance":
        # Definition without body: proof mode
        body = re.sub(r"\(\*.*?\*\)", "", s, flags=re.S)
        return ":=" not in body
    if w == "Next":  # Next Obligation.
        return True
    return False


def rocq_index(root):
    idx = {}
    for d in ["lib", "common", "cfrontend", "backend", "x86", "x86_64", "driver", "flocq", "MenhirLib"]:
        p = os.path.join(root, d)
        if not os.path.isdir(p):
            continue
        for dirpath, _, files in os.walk(p):
            for f in files:
                if f.endswith(".v") or f.endswith(".vp"):
                    stem = f.rsplit(".", 1)[0]
                    rel = os.path.relpath(dirpath, root)
                    idx.setdefault(stem, rel)
    return idx


def main(argv):
    out = None
    args = []
    it = iter(argv)
    for a in it:
        if a == "-o":
            out = next(it)
        else:
            args.append(a)
    if len(args) != 2:
        print(__doc__); return 2
    root, rel = args
    path = os.path.join(root, rel)
    stem = os.path.basename(rel).rsplit(".", 1)[0]
    rdir = os.path.dirname(rel)
    idx = rocq_index(root)
    text = open(path, encoding="utf-8").read()
    items = list(tokenize(text))
    imports, body = [], []
    in_proof = False
    pending_goal = False
    for k, (kind, s) in enumerate(items):
        if kind == "sentence":
            w = first_word(s)
            if in_proof:
                if PROOF_END.match(s):
                    in_proof = False
                continue
            if pending_goal:
                pending_goal = False
                if PROOF_END.match(s):
                    continue
                if w == "Proof":
                    if s.startswith("Proof ") and not s.startswith("Proof with") \
                            and not s.startswith("Proof using"):
                        continue  # Proof (term).
                    in_proof = True
                    continue
                # tactic script without Proof.
                in_proof = True
                continue
            m = re.match(r"^(?:From\s+\S+\s+)?Require\s+(Import|Export)?\s*(.*)\.$", s, re.S)
            if m:
                names = m.group(2).split()
                if "Coq" in s.split()[:2] or "Rocq" in s.split()[:2] or s.startswith("From"):
                    body.append("-- Rocq: " + " ".join(s.split()))
                    continue
                for nm in names:
                    d = idx.get(nm)
                    if d:
                        imports.append(f"import CompCert.{d}.{nm}")
                    else:
                        imports.append(f"-- import ? {nm}")
                if m.group(1):
                    body.append("open " + " ".join(f"CompCert.{nm}" for nm in names))
                continue
            ms = re.match(r"^Section\s+(\S+)\.$", s)
            if ms:
                body.append(f"section {ms.group(1)}"); continue
            me = re.match(r"^End\s+(\S+)\.$", s)
            if me:
                body.append(f"end {me.group(1)}"); continue
            mm = re.match(r"^Module\s+(?!Type)(\w+)\s*\.$", s)
            if mm:
                body.append(f"namespace {mm.group(1)}"); continue
            if COMMENT_LIKE.match(s):
                body.append("-- Rocq: " + " ".join(s.split()))
                continue
            if w == "Proof":
                in_proof = True
                continue
            if opens_goal(s):
                pending_goal = True
            body.append("/-ROCQ " + s.replace("-/", "- /") + " -/")
        else:
            nxt = next((x for x in items[k + 1:]), None)
            next_is_decl = nxt is not None and nxt[0] == "sentence" and is_decl_sentence(nxt[1])
            if in_proof:
                continue
            body.append(lean_comment(s, next_is_decl))
    res = []
    # header: leading plain comments
    while body and body[0].startswith("/-") and not body[0].startswith("/-!") \
            and not body[0].startswith("/--") and not body[0].startswith("/-ROCQ"):
        res.append(body.pop(0))
    res += sorted(set(imports), key=imports.index)
    res.append("")
    res.append(f"-- Lean port of CompCert 3.17 {rel}; differences: see docs/mirror/ADAPTATIONS.md")
    res.append("")
    res.append(f"namespace CompCert.{stem}")
    res.append("")
    for b in body:
        res.append(b)
        res.append("")
    res.append(f"end CompCert.{stem}")
    s = "\n".join(res) + "\n"
    s = re.sub(r"\n{3,}", "\n\n", s)
    if out:
        open(out, "w", encoding="utf-8").write(s)
    else:
        sys.stdout.write(s)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
