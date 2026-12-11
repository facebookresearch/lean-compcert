#!/bin/bash
# Copyright (c) Meta Platforms, Inc. and affiliates.
#
# Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).

# Statement-preservation check, up to renames: dump the canonical declaration fingerprints of the
# port (tools/mirror/declhashes.lean: module, kind, name, type hash, value hash of every CompCert.*
# constant, names mapped back through the rename map, private names without their module,
# deprecation aliases skipped, theorem values not hashed) and compare with a reference dump
# (tools/declhashes-diff.py: fails if the type of a theorem or definition changed or a public
# theorem disappeared).  A pure rename or move then shows no difference.
#
#   tools/tiers/declhashes-check.sh [--base BASE.tsv] [--map MAP.tsv]... [--no-aliases] [--keep OUT.tsv]
#                                   [--ignore PREFIX]... [--allow FILE]... [--all-names]
#   tools/tiers/declhashes-check.sh --dump OUT.tsv [--map MAP.tsv]... [--no-aliases]
#   tools/tiers/declhashes-check.sh --self-test      (the allow-file parser and filter; no build needed)
#
# Rename map (old<TAB>new lines; a name or a namespace prefix): tools/mirror/renames.tsv (the
# cumulative map that the tracks maintain with tools/mirror/aliases.py --append), every --map
# file, and, unless --no-aliases, the aliases of the current tree that rename a constant of the
# base (deprecated wrappers and name aliases such as `mirror_alias`/`export`, read from the built
# environment; rows whose old name is a base constant and whose new name is not).  Base: --base,
# else $DECLHASHES_BASE, else the newest canonical dump $DECLHASHES_CANON_DIR (default
# ~/.cache/compcertlean/declhashes)/declhashes-canon-<commit>.tsv (by modification time; kept outside the repository: 5 MB).  The
# coordinator writes a new canonical dump at the integration head after each integration (rolling
# base; the refactor's base f9f9abe60 was retired on 2026-12-06).  A base must be a canonical dump
# (this script's --dump at the base commit, after `lake build`); dumps of tools/declhashes.lean
# differ in their private names and theorem values.
# --keep OUT.tsv keeps the new dump.  Needs `lake build` first (the tier prelude does it).
#
# Compared names: by default the constants that Lean generates are left out on both sides (names
# with a component starting with `_`, such as `_proof_3`, `_simp_1`, `_sizeOf_1`, and the
# auxiliaries `eq_N`, `eq_def`, `match_N`, `splitter`, `casesOn`, `rec`, `recOn`, `below`,
# `brecOn`, `noConfusion`, `noConfusionType`, `ctorIdx`, `toCtorIdx`, `ofNat`, `ctorElim`,
# `ctorElimType`, `elim`, `inj`, `injEq`, `sizeOf_spec`): they follow their parent declaration,
# which is compared (--all-names keeps them).  --ignore PREFIX drops the base constants under
# PREFIX (e.g. CompCert.AArch64, dead code removed from the closure).  --allow FILE: accepted changes
# or removals, each justified in the track's journal (e.g. a statement now written with an
# abbreviation, a restated theorem with an equivalence proof): one full name per line (`#`
# comments), or a group line (tools/tiers/declhashes-filter.py): `@prefix P` (every constant P or
# P.x..., any difference), `@removed-prefix P` (the same, removals only), `@module M` (every removed
# constant of base module M; `M.*`: M and below).  Group lines print their accepted counts (lines
# `allow: ...`); a group that accepts nothing is reported as unused.  Default allow file:
# tools/mirror/declhashes-allow.txt when it exists.
set -uo pipefail
S=$(cd "$(dirname "$0")" && pwd)
source "$S/common.sh"
canon_dir=${DECLHASHES_CANON_DIR:-$HOME/.cache/compcertlean/declhashes}
newest_canon=$(ls -t "$canon_dir"/declhashes-canon-*.tsv 2>/dev/null | head -1)
base=${DECLHASHES_BASE:-${newest_canon:-$canon_dir/declhashes-canon-f9f9abe60.tsv}}
maps=("$PORT/tools/mirror/renames.tsv")
aliases=1 dump="" keep="" allnames=0
ignores=(CompCert.AArch64) allows=()
[ -f "$PORT/tools/mirror/declhashes-allow.txt" ] && allows+=("$PORT/tools/mirror/declhashes-allow.txt")
if [ "${1:-}" = "--self-test" ]; then
  exec python3 -I "$PORT/tools/tiers/declhashes-filter.py" --self-test
fi
while [ $# -gt 0 ]; do
  case "$1" in
    --base) base=$2; shift 2 ;;
    --map) maps+=("$(cd "$(dirname "$2")" && pwd)/$(basename "$2")"); shift 2 ;;
    --no-aliases) aliases=0; shift ;;
    --dump) dump=$2; shift 2 ;;
    --keep) keep=$2; shift 2 ;;
    --ignore) ignores+=("$2"); shift 2 ;;
    --allow) allows+=("$(cd "$(dirname "$2")" && pwd)/$(basename "$2")"); shift 2 ;;
    --all-names) allnames=1; shift ;;
    *) echo "unknown argument $1" >&2; exit 2 ;;
  esac
done
tmp=$(mktemp -d "${TMPDIR:-/tmp}/declhashes.XXXXXX")
trap 'rm -rf "$tmp"' EXIT
cd "$PORT" || exit 1
if [ "$aliases" = 1 ]; then
  lake env lean --run tools/mirror/declhashes.lean aliases "$tmp/aliases.all.tsv" >/dev/null || exit 1
  # Keep the aliases that encode a rename relative to the base: old name a constant of the base,
  # new name not (drops the convenience exports, e.g. `export T (C1 C2)` of constructors).
  if [ -f "$base" ] && [ -z "$dump" ]; then
    python3 -I -c '
import sys
base = {l.split("\t")[2] for l in open(sys.argv[1])}
for l in open(sys.argv[2]):
    old, new = l.rstrip("\n").split("\t")[:2]
    if old in base and new not in base:
        print(f"{old}\t{new}")' "$base" "$tmp/aliases.all.tsv" > "$tmp/aliases.tsv" || exit 1
  else
    cut -f1,2 "$tmp/aliases.all.tsv" > "$tmp/aliases.tsv"
  fi
  maps+=("$tmp/aliases.tsv")
fi
echo "rename map: $(cat "${maps[@]}" | grep -vc '^#\|^$') rows"
out=${dump:-$tmp/new.tsv}
lake env lean --run tools/mirror/declhashes.lean dump "$out" "${maps[@]}" || exit 1
[ -n "$dump" ] && exit 0
[ -n "$keep" ] && cp "$out" "$keep"
[ -f "$base" ] || { echo "declhashes: no reference dump $base (DECLHASHES_BASE, --base)"; exit 1; }
python3 -I tools/tiers/declhashes-filter.py "$base" "$out" "$tmp/base.f.tsv" "$tmp/new.f.tsv" "$allnames" \
  "${ignores[*]:-}" "${allows[@]}" > "$tmp/allow.txt" || exit 1
grep -v '^allow: .*\[unused\]$' "$tmp/allow.txt" | grep '^allow: ' || true
grep '\[unused\]$' "$tmp/allow.txt" | sed 's/^allow: /declhashes: unused allow group: /' || true
python3 -I tools/declhashes-diff.py "$tmp/base.f.tsv" "$tmp/new.f.tsv" > "$tmp/diff.txt"; rc=$?
[ -n "$keep" ] && cp "$tmp/diff.txt" "$keep.diff"
[ $rc -eq 0 ] || sed -n '/^theorem or definition types changed/,$p' "$tmp/diff.txt" | head -60
counts=$(grep -E '^(constants|removed|added|type changed|value changed|theorem or|public)' "$tmp/diff.txt" |
  sed 's/ (other than generated equation lemmas)//' | tr '\n' ';')
echo "declhashes: $([ $rc -eq 0 ] && echo PASS || echo FAIL) vs $(basename "$base"): ${counts%;}"
exit $rc
