#!/bin/bash
# Copyright (c) Meta Platforms, Inc. and affiliates.
#
# Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).

# The merge gate bundle of the ccport refactor (PLAN.md §3 "Merges", TRACK-common "Gates").
#
#   tools/mirror/check-gates.sh [--base COMMIT] [--quick] [--declhashes] [--status] [--strict-markers] [-o DIR]
#
# Steps (each reported PASS/FAIL; exit 0 iff all pass):
#   build       `lake build` of the default targets (CompCert, interp, x86c), through HEAVY
#   holes       `grep -rnE '\bsorry\b|bv_decide|native_decide' CompCert` is empty
#   modules     tools/mirror/modules.sh check (every row of modules.tsv exact)
#   t0          tools/tiers/t0.sh (includes the axiom audit tools/proof-audit.sh)
#   t1          tools/tiers/t1.sh (skipped with --quick)
#   axioms      tools/proof-audit.sh (axioms of compileCorrect, the pipeline, Cexec; holes)
#   metrics     tools/mirror/coverage.py on HEAD vs on BASE (sources of BASE from git archive):
#               no Rocq file loses matched names or order, no mirror file disappears
#   markers     tools/mirror/stale_markers.py: stale `-- ccport:` markers and "not mirrored yet"
#               comments (advisory: always PASS with the count; --strict-markers: FAIL if any)
#   compile     tools/mirror/compile-times.sh --changed BASE (soft 120 s reported, hard 300 s fails)
#   stale-reasons, standin-lint   report-only lints (always PASS; read their logs):
#               tools/mirror/stale-reasons.py, tools/mirror/standin-lint.py
#   declhashes  tools/tiers/declhashes-check.sh (with --declhashes; T2 runs it too)
#   status      docs/mirror/STATUS.md and tools/mirror/mapping.tsv up to date (with --status: the
#               coordinator's check after a merge; tracks do not commit STATUS.md, it would
#               conflict at every merge)
# BASE defaults to the merge base of HEAD and the integration branch compcert-x86-port.
# Logs in DIR (default $CCPORT_RUNS/gates-<timestamp>).  Environment: tools/tiers/common.sh
# (HEAVY, CCPORT_RUNS, ...), LEAN_NUM_THREADS (set it, e.g. 8).
set -uo pipefail
here=$(cd "$(dirname "$0")" && pwd)
source "$here/../tiers/common.sh"
base="" quick=0 dh=0 st=0 sm=0 out=""
while [ $# -gt 0 ]; do
  case "$1" in
    --base) base=$2; shift 2 ;;
    --quick) quick=1; shift ;;
    --declhashes) dh=1; shift ;;
    --status) st=1; shift ;;
    --strict-markers) sm=1; shift ;;
    -o) out=$2; shift 2 ;;
    *) echo "unknown argument $1" >&2; exit 2 ;;
  esac
done
cd "$PORT" || exit 1
if [ -z "$base" ]; then
  base=$(git merge-base HEAD compcert-x86-port 2>/dev/null) ||
    { echo "check-gates: no --base and no branch compcert-x86-port" >&2; exit 2; }
fi
git rev-parse --verify -q "$base^{commit}" >/dev/null || { echo "check-gates: unknown commit $base" >&2; exit 2; }
out=${out:-$CCPORT_RUNS/gates-$(date +%Y%m%d-%H%M%S)}
mkdir -p "$out"; out=$(cd "$out" && pwd)
echo "check-gates: PORT=$PORT base=$(git rev-parse --short "$base") head=$(git rev-parse --short HEAD) logs=$out"
declare -a results=()
fail=0
step() {  # step NAME CMD...: run, log, record
  local name=$1; shift
  local t0=$(date +%s) rc
  "$@" > "$out/$name.log" 2>&1; rc=$?
  local res=PASS; [ $rc -eq 0 ] || { res=FAIL; fail=1; }
  results+=("$(printf '%-10s %s  %4ss  %s' "$name" "$res" "$(( $(date +%s) - t0 ))" \
    "$(grep -v '^[[:space:]]*$' "$out/$name.log" | tail -1 | cut -c1-120)")")
  printf '%s\n' "${results[-1]}"
}

holes() {
  local h
  h=$(grep -rnE '\bsorry\b|bv_decide|native_decide' CompCert --include='*.lean')
  [ -z "$h" ] && { echo "no sorry/bv_decide/native_decide under CompCert/"; return 0; }
  printf '%s\n' "$h"; echo "$(printf '%s\n' "$h" | wc -l) forbidden occurrence(s)"; return 1
}

metrics() {
  local b=$out/base-tree
  rm -rf "$b"; mkdir -p "$b"
  git archive --format=tar "$base" -- CompCert docs | tar -x -C "$b" || return 1
  local broot=$b
  python3 -I tools/mirror/coverage.py --lean-root "$broot" --tsv "$out/metrics-base.tsv" > /dev/null || return 1
  python3 -I tools/mirror/coverage.py --tsv "$out/metrics-head.tsv" > /dev/null || return 1
  rm -rf "$b"
  python3 -I tools/mirror/coverage.py --compare "$out/metrics-base.tsv" "$out/metrics-head.tsv"
}

step build heavy port-gates-build lake build
step holes holes
step modules tools/mirror/modules.sh check
step t0 tools/tiers/t0.sh -o "$out/t0"
[ "$quick" = 1 ] || step t1 tools/tiers/t1.sh -o "$out/t1"
step axioms tools/proof-audit.sh
step metrics metrics
if [ "$sm" = 1 ]; then step markers python3 -I tools/mirror/stale_markers.py -v --fail
else step markers python3 -I tools/mirror/stale_markers.py -v; fi
step compile tools/mirror/compile-times.sh --changed "$base" -o "$out/compile-times.tsv"
# report-only lints (always pass; read their logs): stale "not mirrored yet" reasons, Rocq-named
# theorems stated over Lean-only stand-ins
step stale-reasons python3 -I tools/mirror/stale-reasons.py
step standin-lint python3 -I tools/mirror/standin-lint.py
[ "$dh" = 1 ] && step declhashes tools/tiers/declhashes-check.sh
[ "$st" = 1 ] && step status python3 -I tools/mirror/status.py --check
echo "──────────────────────────────────────────────"
printf '%s\n' "${results[@]}"
echo "check-gates: $([ $fail -eq 0 ] && echo PASS || echo FAIL) (logs in $out)"
exit $fail
