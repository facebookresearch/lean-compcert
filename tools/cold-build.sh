#!/usr/bin/env bash
# Copyright (c) Meta Platforms, Inc. and affiliates.
#
# Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).

# Timed cold build of the port (phase 4 of the mirror refactor), in a throwaway copy: the real
# worktree and its .lake are never touched (no `lake clean` anywhere).
#
#   tools/cold-build.sh [-o OUTDIR] [--copy-dir DIR] [--keep] [--top N] [TARGET ...]
#
# Copies compcert-port/ (the working tree as it is, tracked and untracked files, without .lake/) to
# a fresh directory (--copy-dir DIR, which must not exist, default a new ${TMPDIR:-/tmp}/port-cold.XXXXXX;
# `cp --reflink=auto`, so on btrfs the copy costs no data), runs
#   /usr/bin/time -v lake build TARGET ...          (default targets: CompCert interp x86c Test)
# there, and reports the wall time, the CPU time (user + system, all processes), the peak resident
# set of the largest process, the number of jobs and the TOP (default 20) slowest jobs, read from
# Lake's `Built <job> (<time>)` lines (olean jobs are module names, native objects `<module>:c.o`,
# executables `<exe>:exe`).  The copy (and its build products, about 1.6 GB) is deleted at the end
# unless --keep.
#
# Run it with the thread count of the measurement, e.g.:
#   LEAN_NUM_THREADS=16 tools/cold-build.sh
# Outputs in OUTDIR (default ${TMPDIR:-/tmp}/port-cold-build-<date-time>): build.log (Lake's
# output), time.txt (GNU time -v), jobs.tsv (seconds, job; every timed job, slowest first),
# summary.txt (also printed).  Exit status: Lake's.
# Baseline before the refactor: about 8 min wall, 55 CPU-min (AGENTS.md, ≈550 modules then).
set -uo pipefail
port=$(cd "$(dirname "$0")/.." && pwd)
out="" copy="" keep=0 top=20 targets=()
while [ $# -gt 0 ]; do
  case $1 in
    -o) out=${2:?-o needs a directory}; shift 2 ;;
    --copy-dir) copy=${2:?--copy-dir needs a directory}; shift 2 ;;
    --keep) keep=1; shift ;;
    --top) top=${2:?--top needs a number}; shift 2 ;;
    -h|--help) sed -n '2,/^set -uo/p' "$0" | sed '$d; s/^# \{0,1\}//'; exit 0 ;;
    -*) echo "cold-build: unknown option $1" >&2; exit 2 ;;
    *) targets+=("$1"); shift ;;
  esac
done
[ ${#targets[@]} -gt 0 ] || targets=(CompCert interp x86c Test)
[ -x /usr/bin/time ] || { echo "cold-build: needs GNU time (/usr/bin/time)"; exit 2; }
out=${out:-${TMPDIR:-/tmp}/port-cold-build-$(date +%Y%m%d-%H%M%S)}
mkdir -p "$out" && out=$(cd "$out" && pwd)
if [ -n "$copy" ]; then
  [ -e "$copy" ] && { echo "cold-build: --copy-dir $copy exists (refusing to build into an existing tree)"; exit 2; }
  mkdir -p "$copy"
else
  copy=$(mktemp -d "${TMPDIR:-/tmp}/port-cold.XXXXXX")
fi
copy=$(cd "$copy" && pwd)
case "$copy/" in "$port/"*) echo "cold-build: the copy must be outside the port ($copy)"; exit 2 ;; esac
cleanup() { if [ "$keep" = 0 ]; then rm -rf "$copy"; else echo "cold-build: copy kept in $copy"; fi; }
trap cleanup EXIT

# The copy: every top-level entry except .lake (build products) and local Python caches.
t0=$(date +%s.%N)
for e in "$port"/* "$port"/.[!.]* "$port"/..?*; do
  [ -e "$e" ] || continue
  case $(basename "$e") in .lake) continue ;; esac
  cp -a --reflink=auto "$e" "$copy/" || { echo "cold-build: copying $e failed"; exit 1; }
done
find "$copy" -name __pycache__ -type d -prune -exec rm -rf {} + 2>/dev/null
[ ! -e "$copy/.lake" ] || { echo "cold-build: the copy has a .lake directory"; exit 1; }
tcopy=$(awk -v a="$t0" -v b="$(date +%s.%N)" 'BEGIN { printf "%.1f", b - a }')
echo "cold-build: copy of $port in $copy (${tcopy} s); lake build ${targets[*]} (LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-unset}); logs in $out"

(cd "$copy" && /usr/bin/time -v -o "$out/time.txt" lake build "${targets[@]}") >"$out/build.log" 2>&1
rc=$?

# Lake (v4.33.1, Build/Run.lean `formatTime`) prints `✔ [k/n] Built <job> (<t>)` for the jobs it
# ran (icon ⚠ when the job logged warnings), t = `850ms`, `1.2s` or `272s`.
awk '
  /\[[0-9]+\/[0-9]+\] Built / {
    line = $0; sub(/.*\] Built /, "", line)
    if (match(line, /\([0-9.]+(ms|s)\)$/) == 0) next
    t = substr(line, RSTART + 1, RLENGTH - 2); job = substr(line, 1, RSTART - 2)
    if (t ~ /ms$/) { sub(/ms$/, "", t); secs = t / 1000 } else { sub(/s$/, "", t); secs = t }
    printf "%.1f\t%s\n", secs, job
  }' "$out/build.log" | sort -t$'\t' -k1,1gr >"$out/jobs.tsv"

val() { sed -n "s/^[[:space:]]*$1: //p" "$out/time.txt" | head -1; }
wall=$(val 'Elapsed (wall clock) time (h:mm:ss or m:ss)')
user=$(val 'User time (seconds)'); sys=$(val 'System time (seconds)')
rss=$(val 'Maximum resident set size (kbytes)')
cpu=$(awk -v u="${user:-0}" -v s="${sys:-0}" 'BEGIN { printf "%.1f", (u + s) / 60 }')
njobs=$(grep -c . "$out/jobs.tsv" || true)
sum=$(awk -F'\t' '{ s += $1 } END { printf "%.1f", s / 60 }' "$out/jobs.tsv")
nbuilt=$(grep -cE '(✔|✖|⚠).*\[[0-9]+/[0-9]+\]' "$out/build.log" || true)
{
  echo "cold build of ${targets[*]} ($(cd "$port" && git rev-parse --short HEAD 2>/dev/null || echo '?')$(cd "$port" && git diff --quiet HEAD -- . 2>/dev/null || echo '+changes'), LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-unset}, $(date -Iseconds))"
  echo "status: $([ "$rc" = 0 ] && echo OK || echo "FAILED (lake exit $rc; see $out/build.log)")"
  echo "wall: $wall; CPU: $cpu min (user ${user:-?} s + system ${sys:-?} s); peak RSS of the largest process: $(awk -v k="${rss:-0}" 'BEGIN { printf "%.2f GiB", k / 1048576 }')"
  echo "jobs: $nbuilt Lake job lines, $njobs with a time; sum of the job times $sum min"
  echo "slowest $top jobs (seconds):"
  head -n "$top" "$out/jobs.tsv" | awk -F'\t' '{ printf "  %8.1f  %s\n", $1, $2 }'
} | tee "$out/summary.txt"
exit "$rc"
