#!/usr/bin/env bash
# Copyright (c) Meta Platforms, Inc. and affiliates.
#
# Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).

# Kernel replay of the built modules of the port with Lean's `leanchecker`, one process per module.
# Modelled on the verifier's tests/replay_kernel.sh (same procedure, same helpers, adapted to the port).
#
# NEVER run `leanchecker <Prefix>` by hand on the library: `leanchecker M` takes M as a module-name
# prefix and replays every module below M in ONE process (`leanchecker CompCert`: the whole port at
# once).  This script runs one command per module and replays the root `CompCert` (a module with
# submodules) exactly, with tools/replay/module.lean (the procedure of leanchecker, for one module).
#
# `leanchecker M` reads the .olean of module M and re-adds every declaration of M, through the kernel,
# to the environment of M's imports: a declaration that entered the environment without a kernel
# check (option debug.skipKernelTC, an environment-modifying meta program) is rejected ("declaration
# type mismatch" or similar).  It is not an external verifier (it uses the same kernel), only a
# detector of environment hacking.
#
# Usage (from anywhere; the modules must be built and up to date: `lake build CompCert interp x86c`,
# which the tier prelude does; run it through the throttle, if any):
#   tools/replay-kernel.sh [-j N] [--mem MIB] [--roots "R ..."] [--changed-since BASE] [--list] [PREFIX ...]
#     -j N             N modules in parallel (default 4; -jN accepted)
#     --mem MIB        per-module resident-memory cap in MiB (default 16384; 0: none), enforced by
#                      tools/replay/memcap.py (the process tree of the module is killed above it:
#                      the module FAILs with "memcap")
#     --roots "R ..."  roots of the closure (default "CompCert Main X86C": the library and the roots of
#                      the `interp` and `x86c` executables; add Test for the test library)
#     --changed-since BASE   only the modules whose source changed since the commit BASE (committed,
#                      staged, unstaged or untracked) and the modules that import one, transitively
#     --list           print the selected modules (`<module> <mode>`) and exit
#     PREFIX ...       only the modules equal to or below (name components) one of the PREFIXes; each
#                      PREFIX must select at least one module
#   tools/replay-kernel.sh --self-test
#     negative tests: a scratch module whose theorem `1 = 2` was added with the kernel check disabled
#     must be rejected by leanchecker and by tools/replay/module.lean; a forged olean header (import
#     of a module without source) must be detected; a module over the memory cap must fail; the
#     header parser of tools/replay/closure.py passes its self-test
#
# The modules: the import closure of the roots read from the .olean headers (tools/replay/closure.lean;
# toolchain modules excluded by path), which must equal the closure computed from the sources
# (tools/replay/closure.py): a header importing a module without source (a forged olean) or a source
# import absent from the headers fails here.
#
# Output: one line per failing module, then the summary line
#   replay-kernel: OK|FAILED (n modules, ... ; wall W s, CPU-sum S s, max RSS R GiB (module))
# Logs: .lake/replay-kernel/<date-time>/ (REPLAY_LOG_DIR overrides): modules.txt (the selection),
# <module>.log (output of each module's command), times.txt (wall s, peak RSS KiB, module),
# summary.txt.  Modules start longest first (last recorded times in .lake/replay_kernel_times.tsv);
# the order changes neither the set of replayed modules nor the verdict.
set -euo pipefail
cd "$(dirname "$0")/.."
port=$(pwd)
jobs=4 mem=16384 roots="CompCert Main X86C" changed_since="" list=0

if [ "${1:-}" = "--self-test" ]; then
  tmp=$(mktemp -d "${TMPDIR:-/tmp}/replay_kernel_selftest.XXXXXX")
  trap 'rm -rf "$tmp"' EXIT
  export REPLAY_HIST=$tmp/hist
  mkdir -p "$tmp/src/ScratchK" "$tmp/olean/ScratchK"
  flag="debug.skipKernelTC"
  cat > "$tmp/src/ScratchK/Bad.lean" <<LEAN
import Lean
open Lean Elab Command
set_option $flag true
run_cmd liftCoreM do
  let ty := mkApp3 (mkConst \`\`Eq [1]) (mkConst \`\`Nat) (mkNatLit 1) (mkNatLit 2)
  let v := mkApp2 (mkConst \`\`Eq.refl [1]) (mkConst \`\`Nat) (mkNatLit 1)
  addDecl (Declaration.thmDecl { name := \`bad, levelParams := [], type := ty, value := v })
LEAN
  lake env bash -c 'cd "$1/src" && lean -R . -o "$1/olean/ScratchK/Bad.olean" ScratchK/Bad.lean' _ "$tmp"
  if lake env bash -c 'LEAN_PATH="$1/olean:$LEAN_PATH" leanchecker ScratchK.Bad' _ "$tmp" >"$tmp/out" 2>&1; then
    echo "SELF-TEST FAILED: leanchecker accepted a theorem added without kernel check"; exit 1
  fi
  grep -q "while replaying declaration 'bad'" "$tmp/out" ||
    { echo "SELF-TEST FAILED for an unexpected reason:"; sed 's/^/  /' "$tmp/out"; exit 1; }
  if lake env bash -c 'LEAN_PATH="$1/olean:$LEAN_PATH" lean --run tools/replay/module.lean ScratchK.Bad' _ "$tmp" >"$tmp/out" 2>&1; then
    echo "SELF-TEST FAILED: tools/replay/module.lean accepted a theorem added without kernel check"; exit 1
  fi
  grep -q "while replaying declaration 'bad'" "$tmp/out" ||
    { echo "SELF-TEST FAILED (replay/module.lean) for an unexpected reason:"; sed 's/^/  /' "$tmp/out"; exit 1; }
  # The whole script on the scratch closure: the bad module must FAIL, through the normal path.
  mkdir -p "$tmp/src3/ScratchK"; cp "$tmp/src/ScratchK/Bad.lean" "$tmp/src3/ScratchK/"
  if REPLAY_SRC="$tmp/src3" REPLAY_LOG_DIR="$tmp/log1" LEAN_PATH="$tmp/olean:${LEAN_PATH:-}" \
      "$0" --roots ScratchK.Bad -j 1 >"$tmp/out" 2>&1; then
    echo "SELF-TEST FAILED: replay-kernel.sh passed on a theorem added without kernel check"; cat "$tmp/out"; exit 1
  fi
  grep -q "^  ScratchK.Bad" "$tmp/out" && grep -q "while replaying declaration 'bad'" "$tmp/log1/ScratchK.Bad.log" ||
    { echo "SELF-TEST FAILED (script on ScratchK.Bad) for an unexpected reason:"; sed 's/^/  /' "$tmp/out"; exit 1; }
  # A forged header: the olean of ScratchK.Root (source: no import) was compiled from another source
  # that imports ScratchK.Bad (no source in the source tree): the closure comparison must fail and name it.
  mkdir -p "$tmp/src2/ScratchK" "$tmp/build/ScratchK"
  printf 'theorem rootT : True := trivial\n' >"$tmp/src2/ScratchK/Root.lean"
  printf 'import ScratchK.Bad\ntheorem rootT : True := trivial\n' >"$tmp/build/ScratchK/Root.lean"
  lake env bash -c 'cd "$1/build" && LEAN_PATH="$1/olean:$LEAN_PATH" lean -R . -o "$1/olean/ScratchK/Root.olean" ScratchK/Root.lean' _ "$tmp"
  if REPLAY_SRC="$tmp/src2" REPLAY_LOG_DIR="$tmp/log2" LEAN_PATH="$tmp/olean:${LEAN_PATH:-}" \
      "$0" --roots ScratchK.Root >"$tmp/out" 2>&1; then
    echo "SELF-TEST FAILED: a header importing a module without source was accepted"; cat "$tmp/out"; exit 1
  fi
  grep -q "KERNEL REPLAY CLOSURE MISMATCH" "$tmp/out" && grep -q "<.*ScratchK.Bad" "$tmp/out" ||
    { echo "SELF-TEST FAILED (forged header) for an unexpected reason:"; sed 's/^/  /' "$tmp/out"; exit 1; }
  # The memory cap: a real module of the port replayed under a 64 MiB cap must fail with "memcap".
  if REPLAY_LOG_DIR="$tmp/log3" "$0" --mem 64 -j 1 --roots CompCert.common.Memory CompCert.common.Memory \
      >"$tmp/out" 2>&1; then
    echo "SELF-TEST FAILED: a replay over the memory cap passed"; cat "$tmp/out"; exit 1
  fi
  grep -q "memcap: CompCert.common.Memory exceeded the cap" "$tmp/log3/CompCert.common.Memory.log" ||
    { echo "SELF-TEST FAILED (memory cap) for an unexpected reason:"; sed 's/^/  /' "$tmp/out"; exit 1; }
  python3 -I tools/replay/closure.py --self-test || { echo "SELF-TEST FAILED: tools/replay/closure.py --self-test"; exit 1; }
  echo "replay-kernel self-test: leanchecker, tools/replay/module.lean and this script reject the unchecked theorem bad : 1 = 2; a forged olean header (import of a module without source) is detected; a module over the memory cap fails; the source-closure header parser passes its self-test"
  exit 0
fi

args=()
while [ $# -gt 0 ]; do
  case $1 in
    -j) jobs=${2:?-j needs a number}; shift 2 ;;
    -j[0-9]*) jobs=${1#-j}; shift ;;
    --mem) mem=${2:?--mem needs a number of MiB}; shift 2 ;;
    --roots) roots=${2:?--roots needs module names}; shift 2 ;;
    --changed-since) changed_since=${2:?--changed-since needs a commit}; shift 2 ;;
    --list) list=1; shift ;;
    -*) echo "replay-kernel: unknown option $1" >&2; exit 2 ;;
    *) args+=("$1"); shift ;;
  esac
done
set -- ${args[@]+"${args[@]}"}
case $jobs in ''|*[!0-9]*) echo "replay-kernel: -j needs a positive number, got '$jobs'"; exit 2 ;; esac
jobs=$((10#$jobs))   # -j 007: decimal; 0 would make xargs -P unlimited
[ "$jobs" -ge 1 ] || { echo "replay-kernel: -j needs a positive number, got 0"; exit 2; }
case $mem in ''|*[!0-9]*) echo "replay-kernel: --mem needs a number of MiB, got '$mem'"; exit 2 ;; esac

# (REPLAY_SRC: another source directory, for the self-test)
# shellcheck disable=SC2086
hdr=$(lake env lean --run tools/replay/closure.lean $roots) || { echo "replay-kernel: reading the olean headers failed"; exit 1; }
src=$(REPLAY_ROOTS=$roots python3 -I tools/replay/closure.py "${REPLAY_SRC:-$port}") ||
  { echo "replay-kernel: the source closure failed"; exit 1; }
if [ "$(echo "$hdr" | cut -d' ' -f1)" != "$(echo "$src" | cut -d' ' -f1)" ]; then
  echo "KERNEL REPLAY CLOSURE MISMATCH (olean headers vs sources; < headers only, > sources only):"
  diff <(echo "$hdr" | cut -d' ' -f1) <(echo "$src" | cut -d' ' -f1) | grep '^[<>]' | sed 's/^/  /'
  exit 1
fi
sel=$(echo "$hdr" | while read -r m mode; do
  if [ $# = 0 ]; then echo "$m $mode"; continue; fi
  for p in "$@"; do case "$m" in "$p"|"$p".*) echo "$m $mode"; break;; esac; done
done)
for p in "$@"; do   # a mistyped argument would otherwise be skipped silently
  echo "$sel" | cut -d' ' -f1 | grep -qxE "$(printf '%s' "$p" | sed 's/\./\\./g')(\..*)?" ||
    { echo "replay-kernel: no module of the closure matches the argument $p"; exit 1; }
done
if [ -n "$changed_since" ]; then
  git rev-parse -q --verify "$changed_since^{commit}" >/dev/null ||
    { echo "replay-kernel: --changed-since: unknown commit $changed_since"; exit 1; }
  changed=$( { git diff --name-only --relative "$changed_since" -- . ; git ls-files --others --exclude-standard -- . ; } |
    grep '\.lean$' | sed 's/\.lean$//; s#/#.#g' | sort -u)
  graph=$(REPLAY_ROOTS=$roots python3 -I tools/replay/closure.py --graph "${REPLAY_SRC:-$port}")
  # affected = changed modules of the closure and their importers (reverse reachability)
  aff=$(python3 -I -c '
import sys
graph = {}
for l in open(sys.argv[1]):
    m, *ims = l.split()
    graph[m] = ims
rev = {}
for m, ims in graph.items():
    for i in ims:
        rev.setdefault(i, []).append(m)
todo = [l.strip() for l in open(sys.argv[2]) if l.strip() in graph]
seen = set()
while todo:
    m = todo.pop()
    if m in seen:
        continue
    seen.add(m)
    todo += rev.get(m, [])
print("\n".join(sorted(seen)))' <(echo "$graph") <(echo "$changed"))
  sel=$(echo "$sel" | awk 'NR == FNR { if ($1 != "") a[$1] = 1; next } ($1 in a)' <(echo "$aff") -)
  echo "replay-kernel: --changed-since $(git rev-parse --short "$changed_since"): $(echo "$changed" | grep -c . || true) changed .lean files, $(echo "$sel" | grep -c . || true) selected modules changed or importing a changed module"
fi
n=$(echo "$sel" | grep -c . || true)
if [ "$list" = 1 ]; then [ "$n" = 0 ] || echo "$sel"; exit 0; fi
if [ "$n" = 0 ]; then
  if [ -n "$changed_since" ]; then echo "replay-kernel: OK (0 modules to replay)"; exit 0; fi
  echo "replay-kernel: no module of the closure matches ${*:-(all)}"; exit 1
fi

logdir=${REPLAY_LOG_DIR:-.lake/replay-kernel/$(date +%Y%m%d-%H%M%S)}
mkdir -p "$logdir"
logdir=$(cd "$logdir" && pwd)
echo "$sel" >"$logdir/modules.txt"
echo "replay-kernel: $n modules, $jobs in parallel, memory cap $([ "$mem" = 0 ] && echo none || echo "$mem MiB") per module, logs in $logdir"
hist=${REPLAY_HIST:-.lake/replay_kernel_times.tsv}   # (REPLAY_HIST: the self-test keeps it apart)
cmds=$(echo "$sel" | awk -v H="$hist" '
  BEGIN { while ((getline l < H) > 0) { split(l, f, "\t"); if (f[2] ~ /^[0-9.]+$/) t[f[1]] = f[2] } }
  { printf "%s\t%s %s\n", ($1 in t) ? t[$1] : 1e9, $1, $2 }' | sort -t$'\t' -k1,1gr -k2,2 | cut -f2- |
  while read -r m mode; do
    if [ "$mode" = exact ]; then echo "$m lean --run tools/replay/module.lean $m"; else echo "$m leanchecker $m"; fi
  done)
: >"$logdir/times.txt"
# Each command prints `OK <module>` or `FAIL <module>`; the run passes only if xargs succeeds and there
# are exactly n OK lines (an empty or truncated log is a failure).
run='m=$1; shift; if python3 -I tools/replay/memcap.py "$MEM" "$LOGDIR/times.txt" "$m" -- "$@" >"$LOGDIR/$m.log" 2>&1; then echo "OK $m"; else echo "FAIL $m"; fi'
start=$(date +%s.%N)
xs=0
echo "$cmds" | MEM=$mem LOGDIR=$logdir lake env xargs -P "$jobs" -L1 sh -c "$run" _ >"$logdir/status.txt" || xs=$?
wall=$(awk -v a="$start" -v b="$(date +%s.%N)" 'BEGIN { print b - a }')
# merge the times of this run into the history (module, wall s, peak RSS KiB); best effort
if [ -s "$logdir/times.txt" ]; then
  { [ -f "$hist" ] || : >"$hist"; } 2>/dev/null &&
  awk 'FNR == NR { if (NF == 3 && $1 ~ /^[0-9.]+$/) { t[$3] = $1 "\t" $2 }; next }
       { split($0, f, "\t"); if (!(f[1] in t)) print }
       END { for (m in t) print m "\t" t[m] }' "$logdir/times.txt" "$hist" 2>/dev/null >"$hist.$$" &&
  mv -f "$hist.$$" "$hist" 2>/dev/null || rm -f "$hist.$$" 2>/dev/null || true
fi
nok=$(grep -c '^OK ' "$logdir/status.txt" || true)
stats=$(awk '{ s += $1; if ($2 > r) { r = $2; rm = $3 }; if ($1 > w) { w = $1; wm = $3 } }
  END { printf "module-sum %.0f s, longest %.1f s (%s), max RSS %.2f GiB (%s)", s, w, wm, r / 1048576, rm }' "$logdir/times.txt")
if grep -q '^FAIL ' "$logdir/status.txt"; then
  echo "KERNEL REPLAY FAILED for:"; grep '^FAIL ' "$logdir/status.txt" | sed 's/^FAIL /  /'
  echo "(logs: $logdir/<module>.log; \"unknown constant\" usually means a stale olean: rebuild; \"memcap\": raise --mem)"
  verdict="FAILED ($(grep -c '^FAIL ' "$logdir/status.txt") of $n modules failed"
elif [ "$xs" != 0 ] || [ "$nok" != "$n" ]; then
  echo "KERNEL REPLAY INCOMPLETE: xargs exit status $xs, $nok of $n modules replayed OK"
  verdict="FAILED (incomplete: $nok of $n OK"
else
  verdict="OK ($n modules replayed"
fi
summary="replay-kernel: $verdict; -j $jobs, wall $(printf '%.0f' "$wall") s, $stats)"
echo "$summary" | tee "$logdir/summary.txt"
case $verdict in OK*) exit 0 ;; *) exit 1 ;; esac
