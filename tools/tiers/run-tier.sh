#!/bin/bash
# Copyright (c) Meta Platforms, Inc. and affiliates.
#
# Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).

# One command per test tier of the CompCert port (tools/tiers/README.md).
#
#   tools/tiers/run-tier.sh t0|t1|t2 [-o OUTDIR]
#
#   t0  smoke, after every commit of a track (about 20-30 s warm, after the build)
#   t1  per merge: every check of tools/testall.sh (FAST=1, STRICT=1) in parallel + e2e-libs fastlz lz4
#   t2  per milestone: t1 with the byte-for-byte traces (FAST=0) + e2e-libs all, e2e on CompCert's
#       test/regression, the allocation/RTL-export smoke tests, declhashes (up to the rename map);
#       then the authoritative sequential `STRICT=1 tools/testall.sh` when T2_SEQUENTIAL=1
#
# The prelude (tools/tiers/prelude.sh) runs first, serially: stale .olean check, lake build of the
# default targets and the Test library, OCaml oracles.  Then the tier's components run in parallel
# (PAR, default 24 on a machine with at least 64 cores, else 12).
# Exit status 0 iff every component passed.  Logs and summary.tsv in OUTDIR (default
# $CCPORT_RUNS/<tier>-<timestamp>, CCPORT_RUNS defaulting to ${TMPDIR:-/tmp}/port-tiers).
#
# Environment (tools/tiers/common.sh): PORT, HEAVY, CCPORT_RUNS, CORPUS, E2E_LIBS_DIR, PAR,
#   JOBS (e2e parallelism, default 16 with at least 64 cores, else 8), STALE_DELETE=1 (delete stale .olean files in the prelude).
set -uo pipefail
source "$(cd "$(dirname "$0")" && pwd)/common.sh"
S=$TIERS
tier=${1:?usage: run-tier.sh t0|t1|t2 [-o OUTDIR]}; shift
out=$CCPORT_RUNS/$tier-$(date +%Y%m%d-%H%M%S)
if [ "${1:-}" = -o ]; then out=${2:?-o needs a directory}; shift 2; fi
[ $# -eq 0 ] || { echo "unexpected argument: $1" >&2; exit 2; }
par=$PAR
case "$tier" in
  t0|t1) fast=1 ;;
  t2) fast=0 ;;
  *) echo "unknown tier $tier" >&2; exit 2 ;;
esac
mkdir -p "$out"; out=$(cd "$out" && pwd)
echo "tier $tier: PORT=$PORT HEAVY=$HEAVY out=$out"
start=$(date +%s)
heavy "port-$tier" env STRICT=1 FAST=$fast \
  bash -c '"$0"/run-components.sh -o "$1"/prelude prelude &&
           "$0"/run-components.sh -p "$2" -o "$1"/checks "$3"' "$S" "$out" "$par" "$tier"
rc=$?
if [ "$tier" = t2 ] && [ "${T2_SEQUENTIAL:-0}" = 1 ]; then
  (cd "$PORT" && heavy port-t2-testall env STRICT=1 tools/testall.sh) > "$out/testall.log" 2>&1 || rc=1
  sed -n '/SUMMARY/,$p' "$out/testall.log"
fi
echo "tier $tier: $([ $rc -eq 0 ] && echo PASS || echo FAIL), $(( $(date +%s) - start )) s wall, logs in $out"
exit $rc
