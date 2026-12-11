#!/usr/bin/env python3
# Copyright (c) Meta Platforms, Inc. and affiliates.
#
# Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).

"""Stale `-- ccport:` markers and "not mirrored yet" comments (review3 X4, F13).

usage:
  python3 -I tools/mirror/stale_markers.py [-v] [--all] [--tsv OUT] [--fail] [FILE.lean...]
    (default: every .lean file under CompCert/)
    -v        list every marker with its class, the tracks and Rocq references found in it
    --all     with -v, also list the pending and unknown ones (default: only the stale ones)
    --tsv OUT one row per marker (file, line, kind, class, tracks, refs, text); '-' = stdout
    --fail    exit 1 when a stale marker is found (default: advisory, exit 0)

A marker is a comment block that starts with `-- ccport: switch|pending|needs|restate` (kind
`marker`; the following `--` comment lines that start no other tag belong to it, at most 6), or a
comment line that says "not (yet) mirrored/merged/ported" (kind `notyet`; its subject is the text
before the phrase, or the comment line before when the line has none). In it the script looks for:
- track names: the tracks merged into the checked-out history (merge commits "merge
  scm/port-<track> @ ..."), plus the rows of tools/mirror/tracks.tsv (tracks merged under another
  branch name; `running` rows: merged once but running again, or not merged yet: they override
  git). A track counts when written `port-<track>`, or as a word if its name contains a digit or is
  not an English word (allowlist below), or after `after`/`until`/`when`/`by`/`track`;
- qualified Rocq names (`Events.meminj_preserves_globals`, `Genv.find_funct_ptr_inversion`, or a
  backquoted name next to a Rocq file: `` `meminj_preserves_globals` (Events.v) ``); when there is
  none, Rocq files (`common/Events.v`, `Events.v`, or a bare file stem `Events`). Measured with
  tools/mirror/coverage.py: a file is available when its status is `ported`/`ported-body`, a name
  when coverage.py matches it.
Classes:
- `merged-track`: every track named is merged (stale: switch now, or name the real blocker);
- `available`: no track named, every Rocq file/name referenced is available (stale); for a
  `notyet` comment ("X, Y: not mirrored yet") one available file or name suffices;
- `pending`: a running/unmerged track is named, or a referenced file/name is not available;
- `unknown`: nothing recognisable (not counted as stale).
"""
import os
import re
import subprocess
import sys

sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import coverage as cov  # noqa: E402

MARKER = re.compile(r"^\s*--\s*ccport:\s*(switch|pending|needs|restate)\b")
TAG = re.compile(r"^\s*--\s*(ccport|Rocq|Lean)\s*:")
COMMENT = re.compile(r"^\s*--")
NOTYET = re.compile(r"\bnot\s+(?:yet\s+)?(?:mirrored|merged|ported)\b(?:\s+yet)?", re.I)
ROCQ_FILE = re.compile(r"(?<![A-Za-z0-9_/])(?:(lib|common|cfrontend|backend|x86|x86_64|driver)/)?"
                       r"([A-Z][A-Za-z0-9_]*)\.vp?\b")
QUAL = re.compile(r"(?<![A-Za-z0-9_.'])([A-Z][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_']*)+)")
STEM = re.compile(r"(?<![A-Za-z0-9_'])([A-Z][A-Za-z0-9_]*)(?![A-Za-z0-9_'])(?!\.[a-z_])")
# track names that are English words: only counted as `port-<name>` or after a cue word
WORDY = {"int", "mem", "common", "values", "tools", "driver", "floats", "pilot", "alloc"}
CUE = r"(?:after|until|when|by|track|tracks|from|in)\s+"


def git_merged_tracks(root):
    try:
        out = subprocess.run(["git", "log", "--merges", "--format=%s", "HEAD"], cwd=root,
                             capture_output=True, text=True, check=True).stdout
    except Exception:
        return set()
    return set(re.findall(r"merge scm/port-([A-Za-z0-9_-]+)\b", out))


def read_tracks(path=os.path.join(cov.HERE, "tracks.tsv")):
    rows = {}
    if os.path.exists(path):
        for line in open(path, encoding="utf-8"):
            c = line.rstrip("\n").split("\t")
            if line.startswith("#") or len(c) < 2 or c[0] == "track":
                continue
            rows[c[0]] = c[1]
    return rows


def track_states(root):
    st = {t: "merged" for t in git_merged_tracks(root)}
    st.update(read_tracks())
    return st


def blocks(path):
    """[(line, kind, text)] of the markers of a Lean file."""
    lines = open(path, encoding="utf-8", errors="replace").read().split("\n")
    res, i = [], 0
    while i < len(lines):
        if MARKER.match(lines[i]):
            j, text = i + 1, [lines[i]]
            while j < len(lines) and j - i < 6 and COMMENT.match(lines[j]) and not TAG.match(lines[j]):
                text.append(lines[j]); j += 1
            res.append((i + 1, "marker", "\n".join(t.strip() for t in text)))
            i = j; continue
        m = NOTYET.search(lines[i])
        if m and not MARKER.match(lines[i]):
            # the subject is written before the phrase: on the line, else on the comment line before
            subj = lines[i][:m.end()]
            if not re.search(r"[A-Z][A-Za-z0-9_]*", re.sub(r"^\s*--\s*(Lean|Rocq)?:?", "", subj[:m.start()])) \
                    and i > 0 and not TAG.match(lines[i]):
                subj = lines[i - 1].strip() + "\n" + subj
            res.append((i + 1, "notyet", subj.strip()))
        i += 1
    return res


def tracks_in(text, states):
    found = set()
    for t in states:
        if t in WORDY:
            pats = [rf"port-{re.escape(t)}\b", rf"\b{CUE}{re.escape(t)}\b(?!/)"]
        else:
            pats = [rf"(?<![A-Za-z0-9_/-])(?:port-)?{re.escape(t)}\b(?![/.])"]
        if any(re.search(p, text) for p in pats):
            found.add(t)
    return found


class Index:
    """What coverage.py says is available: Rocq files by path and stem, matched names."""

    def __init__(self, results):
        self.status = {r["rocq"]: cov.base_status(r["status"]) for r in results}
        self.by_stem = {}
        for r in results:
            self.by_stem.setdefault(os.path.splitext(os.path.basename(r["rocq"]))[0], []).append(r["rocq"])
        self.names = {}     # qualified Rocq name (Stem.qn and qn) -> set of available flags
        self.mirror = {}    # mirror .lean path (and sub-module dir) -> rocq file
        for r in results:
            stem = os.path.splitext(os.path.basename(r["rocq"]))[0]
            ok = {qn for qn, _ in r["matched_list"]}
            for qn, kind, ln in r["missing"]:
                self.names.setdefault(f"{stem}.{qn}", set()).add(False)
                if "." in qn:
                    self.names.setdefault(qn, set()).add(False)
            for qn in ok:
                self.names.setdefault(f"{stem}.{qn}", set()).add(True)
                if "." in qn:
                    self.names.setdefault(qn, set()).add(True)
            self.mirror[r["mirror"]] = r["rocq"]

    def file_ok(self, d, stem):
        cands = [f"{d}/{stem}.v", f"{d}/{stem}.vp"] if d else self.by_stem.get(stem, [])
        cands = [c for c in cands if c in self.status]
        if not cands:
            return None
        return all(self.status[c] in ("ported", "ported-body") for c in cands)

    def refs(self, text):
        """The qualified Rocq names referenced, else the Rocq files (`dir/F.v`, `F.v` or a bare
        stem `F`): [(text, available)]."""
        names, files = [], []
        for m in QUAL.finditer(text):
            q = m.group(1).rstrip(".")
            flags = self.names.get(q)
            if flags:
                names.append((q, all(flags)))
        stems = {m.group(2) for m in ROCQ_FILE.finditer(text)} | \
            {m.group(1) for m in STEM.finditer(ROCQ_FILE.sub(" ", text))}
        for m in re.finditer(r"`([A-Za-z_][A-Za-z0-9_'.]*)", text):
            for st in stems:
                flags = self.names.get(f"{st}.{m.group(1)}")
                if flags:
                    names.append((f"{st}.{m.group(1)}", all(flags)))
        if names:
            return names
        for m in ROCQ_FILE.finditer(text):
            ok = self.file_ok(m.group(1), m.group(2))
            if ok is not None:
                files.append((m.group(0), ok))
        for m in STEM.finditer(ROCQ_FILE.sub(" ", text)):
            ok = self.file_ok(None, m.group(1))
            if ok is not None:
                files.append((m.group(1), ok))
        return files

    def rocq_of(self, relpath):
        if relpath in self.mirror:
            return self.mirror[relpath]
        for m, r in self.mirror.items():
            if relpath.startswith(m[:-len(".lean")] + "/"):
                return r
        return None


def classify(text, states, index, kind="marker"):
    tr = tracks_in(text, states)
    refs = index.refs(text)
    if tr:
        cls = "merged-track" if all(states[t] == "merged" for t in tr) else "pending"
    elif refs and kind == "notyet":
        # "X, Y: not mirrored yet" is false as soon as one of them is available
        cls = "available" if any(ok for _, ok in refs) else "pending"
    elif refs:
        cls = "available" if all(ok for _, ok in refs) else "pending"
    else:
        cls = "unknown"
    return cls, tr, refs


STALE = ("merged-track", "available")


def scan(root=cov.PORT, files=None, results=None):
    """[(relpath, line, kind, class, tracks, refs, text)] for the given (or all) Lean files."""
    results = results if results is not None else cov.run_all(root)
    index, states = Index(results), track_states(root)
    if not files:
        files = []
        for d, _, fs in os.walk(os.path.join(root, "CompCert")):
            files += [os.path.join(d, f) for f in fs if f.endswith(".lean")]
    out = []
    for f in sorted(files):
        rel = os.path.relpath(os.path.abspath(f), root)
        for ln, kind, text in blocks(f):
            cls, tr, refs = classify(text, states, index, kind)
            out.append((rel, ln, kind, cls, sorted(tr), refs, text))
    return out, index


def per_rocq(rows, index):
    """{rocq file: number of stale markers in its mirror files} (status.py's column, F13)."""
    cnt = {}
    for rel, ln, kind, cls, tr, refs, text in rows:
        r = index.rocq_of(rel)
        if r and cls in STALE:
            cnt[r] = cnt.get(r, 0) + 1
    return cnt


def main(argv):
    verbose, show_all, tsv, fail, files = False, False, None, False, []
    it = iter(argv)
    for a in it:
        if a == "-v":
            verbose = True
        elif a == "--all":
            show_all = True
        elif a == "--tsv":
            tsv = next(it)
        elif a == "--fail":
            fail = True
        elif a in ("-h", "--help"):
            print(__doc__); return 0
        else:
            files.append(a)
    rows, index = scan(cov.PORT, files or None)
    if tsv:
        out = sys.stdout if tsv == "-" else open(tsv, "w")
        out.write("file\tline\tkind\tclass\ttracks\trefs\ttext\n")
        for rel, ln, kind, cls, tr, refs, text in rows:
            rs = " ".join(f"{n}{'' if ok else '(!)'}" for n, ok in refs)
            out.write(f"{rel}\t{ln}\t{kind}\t{cls}\t{' '.join(tr)}\t{rs}\t{' '.join(text.split())}\n")
        if out is not sys.stdout:
            out.close()
    by_file = {}
    for row in rows:
        by_file.setdefault(row[0], []).append(row)
    nstale = sum(1 for r in rows if r[3] in STALE)
    if tsv != "-":
        for f, rs in sorted(by_file.items()):
            st = [r for r in rs if r[3] in STALE]
            if not st and not (verbose and show_all):
                continue
            pend = sum(1 for r in rs if r[3] == "pending")
            print(f"{f:56} stale {len(st):3}  (marker {sum(1 for r in st if r[2] == 'marker')},"
                  f" notyet {sum(1 for r in st if r[2] == 'notyet')})  pending {pend}")
            if verbose:
                for rel, ln, kind, cls, tr, refs, text in rs:
                    if cls in STALE or show_all:
                        why = ", ".join(tr) if tr else " ".join(f"{n}{'' if ok else '(!)'}" for n, ok in refs)
                        first = text.split("\n")[0].strip()
                        print(f"    {ln:5} {kind:6} {cls:12} [{why}] {first[:110]}")
        pend = sum(1 for r in rows if r[3] == "pending")
        print(f"stale_markers: {nstale} stale ({sum(1 for r in rows if r[3] == 'merged-track')} merged-track,"
              f" {sum(1 for r in rows if r[3] == 'available')} available) in"
              f" {len({r[0] for r in rows if r[3] in STALE})} files; {pend} pending,"
              f" {sum(1 for r in rows if r[3] == 'unknown')} unknown; {len(rows)} markers scanned")
    return 1 if (fail and nstale) else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
