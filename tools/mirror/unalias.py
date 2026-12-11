#!/usr/bin/env python3
# Copyright (c) Meta Platforms, Inc. and affiliates.
#
# Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).

"""Drive tools/mirror/unalias.lean over the port's Lean files and apply its edits (ccport wave D).

usage (from compcert-port/, after `lake build CompCert interp x86c Test`):
    python3 -I tools/mirror/unalias.py run   [-j N] [--out DIR] [--report-only FILE...] [FILE...]
    python3 -I tools/mirror/unalias.py apply [--out DIR] [--kinds id,dot] [FILE...]
    python3 -I tools/mirror/unalias.py summary [--out DIR]
    python3 -I tools/mirror/unalias.py wrappers [--out DIR] [--dry] [FILE...]
    python3 -I tools/mirror/unalias.py prune [--out DIR] --aliases=ALIASES.tsv [--dry] [--keep=KEY...]

`run` elaborates each file with `lake env lean --run tools/mirror/unalias.lean FILE DIR/<FILE>.tsv`
(N processes in parallel, default 12; every process uses LEAN_NUM_THREADS, default 1 here) and
writes one TSV per file (columns: start stop line kind old new constant note; see unalias.lean).
Default FILE list: every .lean file under CompCert/ and Test/, tools/*.lean and the root files,
minus the files given with `--report-only` (and the default skip list SKIP below), which are
run with `--report` (rows recorded, never applied).

`apply` rewrites the files in place from their TSVs: rows of the given kinds (default `id,dot,dotapp`)
are applied right to left after checking that the text at [start, stop) is still `old`. Nothing
else is touched. `summary` prints the counts per kind, the `manual`/`skip` rows and the alias
targets still used by the report-only files.

`wrappers` rewrites the uses of the deprecated wrapper theorems of lean/support/MapsPositive and
PostorderSupport (rows of kind `deprecated`) to their Rocq-named targets with the explicit
arguments reordered (table WRAPPERS; missing arguments become `_`). `prune` deletes the
`mirror_alias` lines and the `export` items whose alias entries (ALIASES.tsv, written by
`lake env lean --run tools/mirror/unalias.lean --aliases ALIASES.tsv`) are all removed ones and
not used by a report-only file (rows of kind `report` in DIR); `--keep=KEY` keeps more.

The files of the parallel tracks in wave D round 0 (driver, g1) are in SKIP: wd-sweep runs
`python3 -I tools/mirror/unalias.py run --no-skip <files>` then `apply` on them.
"""
import concurrent.futures as cf
import os
import subprocess
import sys

SKIP = [
    "CompCert/driver/Compiler.lean",
    "CompCert/driver/Complements.lean",
    "CompCert/driver/Compopts.lean",
    "CompCert/lean/exec/X86Certificate.lean",
    "CompCert/backend/Selectionproof.lean",
]
# never elaborated: the tool itself and the Lean-API-only helpers
EXCLUDE = {"tools/mirror/unalias.lean", "tools/mirror/declhashes.lean",
           "tools/mirror/declhashes-inspect.lean"}


def all_files():
    out = []
    for sub in ("CompCert", "Test"):
        for d, _, fs in os.walk(sub):
            for f in fs:
                if f.endswith(".lean"):
                    out.append(os.path.join(d, f))
    for f in os.listdir("tools"):
        if f.endswith(".lean"):
            out.append(os.path.join("tools", f))
    for f in os.listdir("."):
        if f.endswith(".lean"):
            out.append(f)
    return sorted(p for p in out if p not in EXCLUDE)


def tsv_of(outdir, f):
    return os.path.join(outdir, f.replace("/", "__") + ".tsv")


def run_one(f, outdir, report):
    out = tsv_of(outdir, f)
    cmd = ["lake", "env", "lean", "--run", "tools/mirror/unalias.lean", f, out]
    if report:
        cmd.append("--report")
    env = dict(os.environ)
    env.setdefault("LEAN_NUM_THREADS", "1")
    p = subprocess.run(cmd, capture_output=True, text=True, env=env)
    return f, p.returncode, (p.stdout + p.stderr).strip()


IDCH = set("abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789_'!?")
CLOSE = {b")": b"(", b"]": b"[", "⟩".encode(): "⟨".encode(), b"}": b"{"}


def is_idch(data, i):
    c = data[i]
    if c >= 0x80:  # part of a multi-byte character: Greek letters, subscripts, ...
        return True
    return chr(c) in IDCH


def receiver_start(data, dot):
    """Start of the receiver expression that ends right before data[dot] == '.'."""
    i = dot  # exclusive end of the receiver
    while True:
        j = i - 1
        if j < 0:
            return None
        if data[j:j + 1] in (b")", b"]", b"}") or data[max(0, j - 2):j + 1] == "⟩".encode():
            # matching opener
            if data[j:j + 1] in (b")", b"]", b"}"):
                close, k = data[j:j + 1], j
            else:
                close, k = "⟩".encode(), j - 2
            opener = CLOSE[close]
            depth, m = 0, k
            while m >= 0:
                if data[m:m + len(close)] == close:
                    depth += 1
                elif data[m:m + len(opener)] == opener:
                    depth -= 1
                    if depth == 0:
                        break
                m -= 1
            if m < 0:
                return None
            i = m
        elif is_idch(data, j):
            while j >= 0 and is_idch(data, j):
                j -= 1
            # skip back over a «» name? (not needed in practice)
            i = j + 1
        else:
            return None
        # continue over `.` chains (`(e).b.old`, `x.y.old`)
        if i > 0 and data[i - 1:i] == b"." and i - 1 > 0 and (is_idch(data, i - 2) or data[i - 2:i - 1] in (b")", b"]", b"}") or data[max(0, i - 4):i - 1] == "⟩".encode()):
            i = i - 1
            continue
        return i


def apply_rows(f, data, rows):
    """Apply id/dot rows (replace [start, stop)) and dotapp rows (`recv.old` -> `(F recv)`),
    composing nested edits. Returns (new bytes, number of rows applied)."""
    spans = []
    for r in rows:
        s, e = r["start"], r["stop"]
        if data[s:e].decode("utf-8") != r["old"]:
            print(f"{f}:{r['line']}: text changed ({data[s:e]!r} != {r['old']!r}), skipped", file=sys.stderr)
            continue
        if r["kind"] == "manual" and r["note"].endswith("receiver is explicit argument (some 1)") and r["new"]:
            r = dict(r, kind="dotapp1")
        if r["kind"] in ("dotapp", "dotapp1"):
            rs = receiver_start(data, s - 1) if s > 0 and data[s - 1:s] == b"." else None
            if rs is None:
                print(f"{f}:{r['line']}: no receiver for .{r['old']}, skipped", file=sys.stderr)
                continue
            if r["kind"] == "dotapp1":
                txt = data.decode("utf-8")
                ce = len(data[:e].decode("utf-8"))
                args, cend = parse_args(txt, ce, 1)
                pos = [a for k, a in args if k == "pos"]
                if len(pos) != 1 or len(args) != 1:
                    print(f"{f}:{r['line']}: no argument after .{r['old']}, skipped", file=sys.stderr)
                    continue
                e = len(txt[:cend].encode("utf-8"))
                r = dict(r, arg1=pos[0])
            spans.append((rs, e, r))
        else:
            spans.append((s, e, r))
    spans.sort(key=lambda t: (t[0], -t[1]))
    count = [0]

    def render(lo, hi, items):
        # items: spans inside [lo, hi), sorted; top-level ones are applied, nested ones recursively
        out, pos, i = [], lo, 0
        while i < len(items):
            s, e, r = items[i]
            inner, j = [], i + 1
            while j < len(items) and items[j][0] < e:
                if items[j][1] <= e:
                    inner.append(items[j])
                else:
                    print(f"{f}:{items[j][2]['line']}: overlapping edit skipped", file=sys.stderr)
                j += 1
            out.append(data[pos:s])
            if r["kind"] == "dotapp":
                recv = render(s, r["start"] - 1, inner)
                out.append(b"(" + r["new"].encode() + b" " + recv + b")")
            elif r["kind"] == "dotapp1":
                recv = render(s, r["start"] - 1, [t for t in inner if t[1] <= r["start"]])
                out.append(b"(" + r["new"].encode() + b" " + r["arg1"].encode() + b" " + recv + b")")
            else:
                if inner:
                    print(f"{f}:{r['line']}: nested edit inside an identifier skipped", file=sys.stderr)
                out.append(r["new"].encode())
            count[0] += 1 + 0
            pos, i = e, j
        out.append(data[pos:hi])
        return b"".join(out)

    return render(0, len(data), spans), count[0]


def read_rows(path):
    rows = []
    with open(path, encoding="utf-8") as fh:
        for line in fh:
            parts = line.rstrip("\n").split("\t")
            if len(parts) < 8:
                parts += [""] * (8 - len(parts))
            s, e, ln, kind, old, new, const, note = parts[:8]
            rows.append(dict(start=int(s), stop=int(e), line=int(ln), kind=kind, old=old, new=new,
                             const=const, note=note))
    return rows


# ---------------------------------------------------------------------------------------------
# prune: delete the removed aliases that nothing uses any more

def comment_mask(text):
    """mask[i] is True when text[i] is inside a comment."""
    mask = [False] * len(text)
    i, n, depth = 0, len(text), 0
    while i < n:
        if text.startswith("/-", i):
            depth += 1
            mask[i] = mask[i + 1] = True
            i += 2
            continue
        if depth > 0:
            if text.startswith("-/", i):
                depth -= 1
                mask[i] = mask[i + 1] = True
                i += 2
                continue
            mask[i] = True
            i += 1
            continue
        if text.startswith("--", i):
            j = text.find("\n", i)
            j = n if j < 0 else j
            for k in range(i, j):
                mask[k] = True
            i = j
            continue
        if text[i] == '"':
            j = i + 1
            while j < n and text[j] != '"':
                j += 2 if text[j] == "\\" else 1
            i = j + 1
            continue
        i += 1
    return mask


def comps(name):
    out, cur, i = [], "", 0
    while i < len(name):
        c = name[i]
        if c == "«":
            j = name.index("»", i)
            cur += name[i + 1:j]
            i = j + 1
            continue
        if c == ".":
            out.append(cur)
            cur = ""
        else:
            cur += c
        i += 1
    out.append(cur)
    if out and out[0] == "_root_":
        out = out[1:]
    return out


def ends_with(full, suffix):
    f, s = comps(full), comps(suffix)
    return len(s) <= len(f) and f[len(f) - len(s):] == s


def prune(outdir, aliases_tsv, dry, extra_keep):
    import re
    entries = {}  # module -> list of (key, target, cls)
    by_target = {}
    for line in open(aliases_tsv, encoding="utf-8"):
        mod, key, target, cls = line.rstrip("\n").split("\t")[:4]
        entries.setdefault(mod, []).append((key, target, cls))
        by_target.setdefault(target, []).append((mod, key, cls))
    # keys still used by the report-only files
    used = set(extra_keep)
    for p in sorted(os.listdir(outdir)):
        for r in read_rows(os.path.join(outdir, p)):
            if r["kind"] not in ("report",) or r["note"] == "deprecated wrapper":
                continue
            for mod, key, cls in by_target.get(r["const"], []):
                if cls == "remove" and ends_with(key, r["old"]):
                    used.add(key)
    QUAL = r"(?:«[^»]*»|[^\s().,«»\[\]]+)(?:\.(?:«[^»]*»|[^\s().,«»\[\]]+))*"
    MA = re.compile(rf"^([ \t]*)mirror_alias\s+({QUAL})\s*=>\s*({QUAL})[ \t]*$")
    EX = re.compile(rf"^([ \t]*)export\s+({QUAL})\s*\(")
    stats = dict(ma_del=0, ma_keep_used=0, ma_keep_cls=0, ma_nomatch=0, ex_del=0, ex_keep=0, ex_nomatch=0)
    kept_used = []
    for mod, ents in sorted(entries.items()):
        f = mod.replace(".", "/") + ".lean"
        if not os.path.exists(f):
            continue
        text = open(f, encoding="utf-8").read()
        mask = comment_mask(text)
        lines = text.split("\n")
        offs, o = [], 0
        for l in lines:
            offs.append(o)
            o += len(l) + 1
        out = []
        i = 0
        changed = False
        while i < len(lines):
            l = lines[i]
            if l.strip() and mask[offs[i] + len(l) - len(l.lstrip())]:
                out.append(l); i += 1; continue
            m = MA.match(l)
            if m:
                old, new = m.group(2), m.group(3)
                ms = [(k, t, c) for k, t, c in ents if ends_with(k, old) and ends_with(t, new)]
                if not ms:
                    stats["ma_nomatch"] += 1
                    print(f"{f}:{i+1}: no alias entry for: {l.strip()}", file=sys.stderr)
                    out.append(l)
                elif any(c == "keep" for _, _, c in ms):
                    stats["ma_keep_cls"] += 1
                    out.append(l)
                elif any(k in used for k, _, _ in ms):
                    stats["ma_keep_used"] += 1
                    kept_used.append((f, i + 1, l.strip()))
                    out.append(l)
                else:
                    stats["ma_del"] += 1
                    changed = True
                i += 1
                continue
            m = EX.match(l)
            if m:
                # gather the whole parenthesised list
                j, buf = i, l
                while buf.count("(") > buf.count(")") and j + 1 < len(lines):
                    j += 1
                    buf += "\n" + lines[j]
                indent, ns = m.group(1), m.group(2)
                inner = buf[buf.index("(") + 1:buf.rindex(")")]
                tail = buf[buf.rindex(")") + 1:]
                items = inner.split()
                keep_items = []
                for x in items:
                    ms = [(k, t, c) for k, t, c in ents
                          if comps(k)[-1:] == comps(x)[-1:] and ends_with(t, ns + "." + x)]
                    if not ms:
                        stats["ex_nomatch"] += 1
                        keep_items.append(x)
                    elif any(c == "keep" for _, _, c in ms):
                        keep_items.append(x)
                    elif any(k in used for k, _, _ in ms):
                        stats["ex_keep"] += 1
                        kept_used.append((f, i + 1, f"export {ns} ({x})"))
                        keep_items.append(x)
                    else:
                        stats["ex_del"] += 1
                if keep_items == items:
                    out.extend(lines[i:j + 1])
                elif keep_items:
                    changed = True
                    head = f"{indent}export {ns} ("
                    cur, rows = head, []
                    for x in keep_items:
                        piece = x if cur.endswith("(") else " " + x
                        if len(cur) + len(piece) > 110 and not cur.endswith("("):
                            rows.append(cur)
                            cur = indent + "  " + x
                        else:
                            cur += piece
                    rows.append(cur + ")" + tail)
                    out.extend(rows)
                else:
                    changed = True
                i = j + 1
                continue
            out.append(l)
            i += 1
        if changed and not dry:
            open(f, "w", encoding="utf-8").write("\n".join(out))
    print(stats)
    for f, ln, t in kept_used:
        print(f"kept (used by a report-only file)\t{f}:{ln}\t{t}")
    return 0


# ---------------------------------------------------------------------------------------------
# wrappers: replace the uses of the deprecated wrapper theorems (MapsPositive, PostorderSupport) by
# their Rocq-named targets, reordering the explicit arguments ('_' for the target's extra binders)

WRAPPERS = {
    # const: (target, number of explicit args of the wrapper, map wrapper args -> target args)
    "CompCert.PTree.get_set_same": ("Maps.PTree.gss", 3, lambda a: ["_", a[0], a[1], a[2]]),
    "CompCert.PTree.get_set_ne": ("Maps.PTree.gso", 3, lambda a: ["_", "_", a[1], a[2], a[0]]),
    "CompCert.PTree.get_remove_same": ("Maps.PTree.grs", 2, lambda a: [a[0], a[1]]),
    "CompCert.PTree.get_remove_ne": ("Maps.PTree.gro", 2, lambda a: ["_", "_", a[1], a[0]]),
    "CompCert.PTree.getRemoveSame": ("Maps.PTree.grs", 1, lambda a: ["_", a[0]]),
    "CompCert.PTree.getRemoveNe": ("Maps.PTree.gro", 2, lambda a: ["_", "_", a[1], a[0]]),
    "CompCert.PTree.getRemove": ("Maps.PTree.grspec", 1, lambda a: ["_", "_", a[0]]),
}
KEYWORDS = {"at", "with", "using", "from", "then", "else", "do", "fun", "by", "in", "if", "generalizing",
            "only", "says", "deriving", "where", "termination_by", "decreasing_by", "show", "have", "let"}


def parse_args(text, i, maxn):
    """Parse up to maxn application arguments of text starting at i (no newline outside brackets).
    Returns (list of (kind, string), end index); kind is 'pos' or 'named'."""
    import re
    args = []
    n = len(text)
    ident = re.compile(r"(?:[A-Za-z_Ͱ-Ͽἀ-῿₀-ₜ℀-⅏ᵉ-ᵪ][A-Za-z0-9_'!?Ͱ-Ͽ₀-ₜᵉ-ᵪ]*|«[^»]*»)(?:\.(?:[A-Za-z0-9_'!?Ͱ-Ͽ₀-ₜ]+|«[^»]*»))*")
    pairs = {"(": ")", "⟨": "⟩", "[": "]", "{": "}"}
    while len([a for a in args if a[0] == "pos"]) < maxn:
        j = i
        while j < n and text[j] in " \t":
            j += 1
        if j >= n:
            break
        c = text[j]
        if c in pairs:
            depth, k = 0, j
            stack = []
            while k < n:
                ch = text[k]
                if ch in pairs:
                    stack.append(pairs[ch])
                elif stack and ch == stack[-1]:
                    stack.pop()
                    if not stack:
                        break
                k += 1
            if k >= n:
                break
            grp = text[j:k + 1]
            import re as _re
            kind = "named" if c == "(" and _re.match(r"\(\s*[A-Za-z_][A-Za-z0-9_]*\s*:=", grp) else "pos"
            if c == "{" or c == "[":
                break
            args.append((kind, grp))
            i = k + 1
            continue
        m = ident.match(text, j)
        if m and m.group(0) not in KEYWORDS:
            args.append(("pos", m.group(0)))
            i = m.end()
            continue
        m = re.match(r"\d+", text[j:])
        if m:
            args.append(("pos", m.group(0)))
            i = j + m.end()
            continue
        break
    return args, i


def wrappers(outdir, files, dry):
    total, manual = 0, []
    for f in files:
        pth = tsv_of(outdir, f)
        if not os.path.exists(pth):
            continue
        rows = [r for r in read_rows(pth) if r["kind"] == "deprecated"]
        if not rows:
            continue
        text = open(f, encoding="utf-8").read()
        b = text.encode("utf-8")
        # byte offsets -> character offsets
        rows.sort(key=lambda r: -r["start"])
        for r in rows:
            spec = WRAPPERS.get(r["const"])
            cs = len(b[:r["start"]].decode("utf-8"))
            ce = len(b[:r["stop"]].decode("utf-8"))
            if spec is None:
                if r["const"].startswith(("CompCert.", "PTree.", "Postorder.")):
                    manual.append((f, r["line"], r["old"], r["const"]))
                continue
            if text[cs:ce] != r["old"]:
                manual.append((f, r["line"], r["old"], "text changed"))
                continue
            target, nexp, remap = spec
            if cs > 0 and text[cs - 1] == "@":
                manual.append((f, r["line"], r["old"], "explicit @"))
                continue
            args, end = parse_args(text, ce, nexp)
            pos = [a for k, a in args if k == "pos"]
            named = [a for k, a in args if k == "named"]
            if not pos and not named:
                new = target
                end = ce
            else:
                full = pos + ["_"] * (nexp - len(pos))
                new = " ".join([target] + named + remap(full))
            text = text[:cs] + new + text[end:]
            b = text.encode("utf-8")
            total += 1
        if not dry:
            open(f, "w", encoding="utf-8").write(text)
    print(f"{total} wrapper uses rewritten")
    for m in manual:
        print("manual\t%s:%s\t%s\t%s" % m)
    return 0


def main(argv):
    if not argv:
        print(__doc__, file=sys.stderr)
        return 2
    cmd, args = argv[0], argv[1:]
    outdir = "/tmp/unalias"
    jobs = 12
    kinds = {"id", "dot", "dotapp"}
    report_only = list(SKIP)
    files = []
    it = iter(args)
    for a in it:
        if a == "--out":
            outdir = next(it)
        elif a == "-j":
            jobs = int(next(it))
        elif a == "--kinds":
            kinds = set(next(it).split(","))
        elif a == "--report-only":
            report_only.append(next(it))
        elif a == "--no-skip":
            report_only = []
        else:
            files.append(a)
    os.makedirs(outdir, exist_ok=True)
    if cmd == "run":
        if not files:
            files = all_files()
        work = [(f, f in report_only) for f in files]
        failed = []
        with cf.ThreadPoolExecutor(max_workers=jobs) as ex:
            futs = [ex.submit(run_one, f, outdir, r) for f, r in work]
            for fut in cf.as_completed(futs):
                f, rc, msg = fut.result()
                last = msg.splitlines()[-1] if msg else ""
                print(f"{'ok ' if rc == 0 else 'ERR'} {last if rc == 0 else f}", flush=True)
                if rc != 0:
                    failed.append((f, msg))
        for f, msg in failed:
            print(f"--- {f}\n{msg[-3000:]}", file=sys.stderr)
        print(f"{len(work) - len(failed)} files ok, {len(failed)} failed")
        return 1 if failed else 0
    if cmd == "apply":
        if not files:
            files = [f for f in all_files() if f not in report_only]
        total = 0
        for f in files:
            p = tsv_of(outdir, f)
            if not os.path.exists(p):
                continue
            rows = [r for r in read_rows(p) if (r["kind"] in kinds or
                    (r["kind"] == "manual" and "dotapp" in kinds)) and r["new"]]
            if not rows:
                continue
            data = open(f, "rb").read()
            new, n = apply_rows(f, data, rows)
            total += n
            open(f, "wb").write(new)
        print(f"{total} edits applied")
        return 0
    if cmd == "summary":
        from collections import Counter
        kc, consts = Counter(), Counter()
        for p in sorted(os.listdir(outdir)):
            f = p[:-4].replace("__", "/")
            for r in read_rows(os.path.join(outdir, p)):
                kc[r["kind"]] += 1
                if r["kind"] in ("manual", "skip", "deprecated"):
                    print(f"{r['kind']}\t{f}:{r['line']}\t{r['old']}\t{r['new']}\t{r['const']}\t{r['note']}")
                if r["kind"] == "report":
                    consts[r["const"]] += 1
        print("kinds:", dict(kc))
        print(f"report-only uses: {sum(consts.values())} tokens, {len(consts)} constants")
        return 0
    if cmd == "wrappers":
        dry = "--dry" in files
        files = [x for x in files if x != "--dry"] or [f for f in all_files() if f not in report_only]
        return wrappers(outdir, files, dry)
    if cmd == "prune":
        aliases = None
        dry = False
        extra = []
        for a in files:
            if a.startswith("--aliases="):
                aliases = a.split("=", 1)[1]
            elif a == "--dry":
                dry = True
            elif a.startswith("--keep="):
                extra.append(a.split("=", 1)[1])
        return prune(outdir, aliases, dry, extra)
    print(__doc__, file=sys.stderr)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
