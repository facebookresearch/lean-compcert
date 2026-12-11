#!/bin/bash
# Copyright (c) Meta Platforms, Inc. and affiliates.
#
# Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).

# Score our `-trace` / `-canonical-trace` output against the two oracles.
#
#   ./tools/fmtscore.sh [stock|canon] [dir]      (default: stock tests/c)
#
# Prints the files that differ with their diff-line count, then the totals:
# how many traces are byte-identical, and the overall line agreement
# (1 - diff lines / oracle lines).
cd "$(dirname "$0")/.."
source tools/compcert-env.sh
export COMPCERT_CONFIG=$COMPCERT/compcert.ini

which=${1:-stock}
dir=${2:-tests/c}
case "$which" in
  stock) ORACLE="$COMPCERT/ccomp"; OFLAG=-trace; NFLAG=-trace;;
  canon) ORACLE=tools/ccomp-canon; OFLAG=-canonical-trace; NFLAG=-canonical-trace;;
  *) echo "usage: $0 [stock|canon] [dir]"; exit 2;;
esac
[ -x "$ORACLE" ] || { echo "missing $ORACLE (run tools/build-oracle.sh)"; exit 1; }

ident=0; total=0; oracle_lines=0; diff_lines=0
for f in "$dir"/*.c; do
  tools/csyntax2sexp -o /tmp/fs.sexp "$f" 2>/dev/null || continue
  "$ORACLE" -interp $OFLAG "$f" > /tmp/fs.oracle 2>/dev/null
  .lake/build/bin/interp $NFLAG /tmp/fs.sexp > /tmp/fs.ours 2>/dev/null
  total=$((total+1))
  oracle_lines=$((oracle_lines + $(wc -l < /tmp/fs.oracle)))
  dl=$(diff /tmp/fs.oracle /tmp/fs.ours | grep -c '^[<>]')
  diff_lines=$((diff_lines+dl))
  if [ "$dl" -eq 0 ]; then ident=$((ident+1)); else echo "$(printf '%7d' "$dl")  $f"; fi
done
echo "----  $which oracle, $dir"
echo "byte-identical: $ident / $total"
echo "oracle lines:   $oracle_lines"
echo "diff lines:     $diff_lines"
awk -v o="$oracle_lines" -v d="$diff_lines" 'BEGIN{printf "agreement:      %.2f%%\n", 100*(1-d/o)}'
