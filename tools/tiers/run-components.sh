#!/bin/bash
# Copyright (c) Meta Platforms, Inc. and affiliates.
#
# Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).

# Run named test components of the CompCert port (the sub-scripts of tools/testall.sh, plus
# the ones testall.sh does not call), each timed with /usr/bin/time -v, logs per component.
#
#   run-components.sh [-p N] [-o OUTDIR] COMPONENT...
#     COMPONENT: one of the names in the table below, or a tier name t0|t1|t2|testall-fast
#     -p N      run up to N components concurrently (default 1); independent components only
#     -o DIR    output directory (default $CCPORT_RUNS/<timestamp>, see tools/tiers/common.sh)
#
# Environment: tools/tiers/common.sh (PORT, CCPORT_RUNS, CORPUS, E2E_LIBS_DIR), STRICT (default 1),
#   FAST (default 1; difftest/ccregression only), JOBS (e2e parallelism; common.sh default).
# Run the prelude component first when running components in parallel (run-tier.sh does).
# Exit status: 0 iff every component exited 0. Summary: $OUTDIR/summary.tsv
# (component, rc, wall seconds, peak RSS MB of the largest process, last line of output).
set -uo pipefail

source "$(cd "$(dirname "$0")" && pwd)/common.sh"
export STRICT=${STRICT:-1} FAST=${FAST:-1}
par=1
out=""
while [ $# -gt 0 ]; do
  case "$1" in
    -p) par=$2; shift 2 ;;
    -o) out=$2; shift 2 ;;
    *) break ;;
  esac
done
out=${out:-$CCPORT_RUNS/$(date +%Y%m%d-%H%M%S)}
mkdir -p "$out"; out=$(cd "$out" && pwd)
export RUN_OUT=$out   # e2e/e2e-libs output directories go here, not to /tmp/e2e.*

t=tools
S=$TIERS
declare -A CMD=(
  [build]="lake build CompCert interp x86c"
  [build-test]="lake build Test"   # also in the prelude
  [reachability]="ONLY=none $t/testall.sh"
  [proof-audit]="$t/proof-audit.sh"
  [examples]=".lake/build/bin/interp"
  [difftest-c]="$t/difftest.sh tests/c/*.c"
  [difftest-algo]="$t/difftest.sh tests/algo/*.c"
  [difftest-divergent]="$t/difftest.sh tests/divergent/*.c"
  [ccregression]="$t/ccregression.sh"
  [clight]="$t/clightcheck.sh"
  [lowlevel]="$t/lowlevelcheck.sh"
  [x86-matrix]="$t/x86-pipeline-matrix.sh"
  [x86-front]="$t/x86frontendcheck.sh"
  [x86-selection]="$t/x86selectioncheck.sh"
  [x86-tailcall]="$t/rtltailcallcheck.sh"
  [x86-inlining]="$t/rtl-inlining-oracle.sh"
  [x86-tunneling]="$t/ltl-tunneling-oracle.sh"
  [x86-renumber]="$t/rtlrenumbercheck.sh"
  [x86-constprop]="$t/rtlconstpropcheck.sh"
  [x86-renumber2]="$t/rtlrenumber2check.sh"
  [x86-cse]="$t/rtlcsecheck.sh"
  [x86-deadcode]="$t/rtldeadcodecheck.sh"
  [x86-unusedglob]="$t/rtlunusedglobcheck.sh"
  [x86-allocation]="$t/allocationcheck.sh"
  [x86-linearize]="$t/linearizecheck.sh"
  [x86-cleanup]="$t/cleanuplabelscheck.sh"
  [x86-debugvar]="$t/debugvarcheck.sh"
  [x86-stacking]="$t/stackingcheck.sh"
  [x86-asmgen]="$t/asmgencheck.sh"
  [x86-native]="$t/x86-native-smoke.sh"
  [x86-native-ext]="$t/x86-native-extended-smoke.sh"
  [x86-native-float]="$t/x86-native-float-smoke.sh"
  [x86-target]="$t/x86opcheck.sh"
  [x86-rotations]="$t/rotationcheck.sh"
  [x86-native-cert]="$t/x86-certified-native-smoke.sh"
  [e2e-interp]="$t/e2e.sh -o \$RUN_OUT/e2e-interp.out -j \$JOBS --identical-ast"
  [e2e-native]="$t/e2e.sh -o \$RUN_OUT/e2e-native.out -j \$JOBS -m native --identical-asm --identical-ast"
  [e2e-native-ocaml]="$t/e2e.sh -o \$RUN_OUT/e2e-native-ocaml.out -j \$JOBS -m native --printer ocaml --identical-asm --identical-ast"
  [e2e-bridges]="$t/e2e-bridges.sh"
  [exactinverse]="$t/exactinversecheck.sh"
  [floatcompare]="$t/floatcomparecheck.sh"
  [floatops]="$t/floatopscheck.sh"
  # not called by tools/testall.sh
  [alloc-smoke]="$t/allocationcheck-smoke.sh"
  [rtl-export-smoke]="$t/rtl-pass-export-smoke.sh"
  [e2e-libs-default]="E2E_OUT=\$RUN_OUT/e2e-libs-default.out $t/e2e-libs.sh"
  [e2e-libs-all]="E2E_OUT=\$RUN_OUT/e2e-libs-all.out $t/e2e-libs.sh all"
  [e2e-regression]="$t/e2e.sh -o \$RUN_OUT/e2e-regression.out -j \$JOBS -m native --identical-asm --identical-ast .lake/compcert-x86/test/regression"
  # the same on a sub-corpus: $CORPUS (a directory of real .c files, no symlinks: some checkers
  # list files with `rg --files`, which does not follow symlinks), default tools/tiers/corpus-t0
  [difftest-sub]="$t/difftest.sh \"\$CORPUS\"/*.c"
  [e2e-native-sub]="$t/e2e.sh -o \$RUN_OUT/e2e-native-sub.out -j \$JOBS -m native --identical-asm --identical-ast \"\$CORPUS\""
  [e2e-native-ocaml-sub]="$t/e2e.sh -o \$RUN_OUT/e2e-native-ocaml-sub.out -j \$JOBS -m native --printer ocaml --identical-asm --identical-ast \"\$CORPUS\""
  [clight-c]="$t/clightcheck.sh tests/c tests/algo"
  [lowlevel-c]="$t/lowlevelcheck.sh tests/c tests/algo"
  # prelude: everything shared, built once and serially before a parallel run (lake build of
  # the default targets and the Lean files the scripts import; the OCaml oracles, which the check
  # scripts would otherwise build on demand concurrently in the same CompCert tree)
  [prelude]="$S/prelude.sh"
  [declhashes]="$S/declhashes-check.sh"
  # tools/clightcheck.sh, tools/lowlevelcheck.sh and the tests/algo difftest split by corpus so that
  # a parallel run is not bound by one long sequential script (same coverage as the unsplit ones)
  [clight-local]="$t/clightcheck.sh tests/c tests/algo tests/divergent tests/clight"
  [clight-ccreg]="$t/clightcheck.sh compcert-regression"
  [clight-ccc]="$t/clightcheck.sh compcert-c"
  [lowlevel-local]="$t/lowlevelcheck.sh tests/lowlevel tests/c tests/algo tests/divergent tests/clight"
  [lowlevel-ccreg]="$t/lowlevelcheck.sh compcert-regression"
  [lowlevel-ccc]="$t/lowlevelcheck.sh compcert-c"
  [difftest-algo-montecarlo]="$t/difftest.sh tests/algo/montecarlo.c"
  [difftest-algo-queens]="$t/difftest.sh tests/algo/queens.c"
  [difftest-algo-collatz]="$t/difftest.sh tests/algo/collatz.c"
  [difftest-algo-rest]="$t/difftest.sh \$(ls tests/algo/*.c | grep -Ev '/(montecarlo|queens|collatz)\.c\$')"
  [x86-inlining-sub]="$t/rtl-inlining-oracle.sh \"\$CORPUS\"/*.c"
)
for c in x86-front x86-selection x86-tailcall x86-tunneling x86-renumber x86-constprop x86-renumber2 \
         x86-cse x86-deadcode x86-unusedglob x86-allocation x86-linearize x86-cleanup x86-debugvar \
         x86-stacking x86-asmgen x86-target; do
  CMD[$c-sub]="${CMD[$c]} \"\$CORPUS\""
done

# Tiers (tools/tiers/README.md).  Run `prelude` serially first (run-tier.sh does).
X86SUB="x86-front-sub x86-selection-sub x86-tailcall-sub x86-inlining-sub x86-tunneling-sub x86-renumber-sub
  x86-constprop-sub x86-renumber2-sub x86-cse-sub x86-deadcode-sub x86-unusedglob-sub x86-allocation-sub
  x86-linearize-sub x86-cleanup-sub x86-debugvar-sub x86-stacking-sub x86-asmgen-sub x86-target-sub"
T0="reachability proof-audit x86-matrix examples difftest-sub $X86SUB x86-native-cert e2e-native-sub"
TESTALL="reachability proof-audit difftest-c difftest-algo difftest-divergent ccregression clight lowlevel
  x86-matrix x86-front x86-selection x86-tailcall x86-inlining x86-tunneling x86-renumber x86-constprop
  x86-renumber2 x86-cse x86-deadcode x86-unusedglob x86-allocation x86-linearize x86-cleanup x86-debugvar
  x86-stacking x86-asmgen x86-native x86-native-ext x86-native-float x86-target x86-rotations x86-native-cert
  e2e-interp e2e-native e2e-native-ocaml e2e-bridges exactinverse floatcompare floatops examples"
# TESTALL with the long scripts split by corpus (same checks, same corpora)
TESTALL_SPLIT=$(printf '%s\n' $TESTALL | sed -e 's/^clight$/clight-local clight-ccreg clight-ccc/' \
  -e 's/^lowlevel$/lowlevel-ccreg lowlevel-ccc lowlevel-local/' \
  -e 's/^difftest-algo$/difftest-algo-montecarlo difftest-algo-queens difftest-algo-collatz difftest-algo-rest/')
LONG="lowlevel-ccreg lowlevel-ccc difftest-algo-queens difftest-algo-collatz difftest-algo-montecarlo ccregression"
T1="$LONG $TESTALL_SPLIT e2e-libs-default"
T2="$LONG $TESTALL_SPLIT e2e-libs-all e2e-regression alloc-smoke rtl-export-smoke declhashes"

list=()
for c in "$@"; do
  case "$c" in
    t0) list+=($T0) ;;
    t1) list+=($T1) ;;
    t2) list+=($T2) ;;
    testall-fast) list+=($TESTALL) ;;
    *) [ -n "${CMD[$c]+x}" ] || { echo "unknown component $c" >&2; exit 2; }; list+=("$c") ;;
  esac
done
# drop duplicates, keep the first occurrence (long components are listed first in the tiers)
declare -A _seen=(); _l=()
for c in "${list[@]}"; do [ -n "${_seen[$c]+x}" ] || { _seen[$c]=1; _l+=("$c"); }; done
list=("${_l[@]}")

run_one() {
  local c=$1 start end rc
  start=$(date +%s.%N)
  (cd "$PORT" && /usr/bin/time -v -o "$out/$c.time" bash -c "${CMD[$c]}") >"$out/$c.log" 2>&1
  rc=$?
  end=$(date +%s.%N)
  local wall rss last
  wall=$(awk -v a="$start" -v b="$end" 'BEGIN { printf "%.1f", b - a }')
  rss=$(awk '/Maximum resident/ { printf "%d", $NF / 1024 }' "$out/$c.time")
  last=$(grep -v '^[═[:space:]]*$' "$out/$c.log" | tail -1 | tr '\t' ' ' | cut -c1-160)
  printf '%s\t%s\t%s\t%s\t%s\n' "$c" "$rc" "$wall" "$rss" "$last" >> "$out/summary.tsv"
  printf '%-18s rc=%-3s %7ss %6sMB  %s\n' "$c" "$rc" "$wall" "$rss" "$last"
}

: > "$out/summary.tsv"
t_start=$(date +%s)
running=0
for c in "${list[@]}"; do
  if [ "$par" -le 1 ]; then run_one "$c"
  else
    run_one "$c" &
    running=$((running + 1))
    if [ "$running" -ge "$par" ]; then wait -n; running=$((running - 1)); fi
  fi
done
wait
t_end=$(date +%s)
fails=$(awk -F '\t' '$2 != 0' "$out/summary.tsv" | wc -l)
echo "total wall $((t_end - t_start)) s; ${#list[@]} components; $fails failed; logs in $out"
[ "$fails" -eq 0 ]
