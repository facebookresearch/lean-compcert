#!/bin/bash
# Copyright (c) Meta Platforms, Inc. and affiliates.
#
# Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).

# Shared prerequisites of the port's test scripts, built once and serially (the check scripts
# build what they use on demand, which would race when they run in parallel):
#   1. no stale .olean of a removed/renamed module (stale-oleans.sh; STALE_DELETE=1 deletes them);
#   2. `lake build` of the default targets (CompCert, interp, x86c) and of the whole `Test`
#      library (Test.lean imports every Test/*.lean since compcert-x86-port 8ed44a3d8, so the
#      tests cannot go stale again; Test.Conventions1 is also used by tools/x86frontendcheck.sh).
#      Every module under CompCert/ is reachable from CompCert.lean (checked by the
#      reachability component), so this builds everything the tools/*.lean checkers import;
#   3. the OCaml oracles in tools/ (git-ignored): csyntax2sexp-x86, cpass2sexp-x86, asm2s-x86
#      (tools/e2e-exporters.sh, rebuilt when older than tools/*.ml), ccomp-canon-x86,
#      exactinverse-oracle, floatcompare-oracle, floatops-oracle, rotation-oracle-x86 (built when
#      missing).  They link against .lake/compcert-x86 (never rebuilt from Coq here).
# The holes scan (sorry, bv_decide, native_decide) stays limited to CompCert/: Test/X86_64.lean
# uses native_decide in plain `example`s, which is acceptable for tests.
set -uo pipefail
S=$(cd "$(dirname "$0")" && pwd)
source "$S/common.sh"
cd "$PORT" || exit 1
source tools/compcert-env.sh
st=0
if [ "${STALE_DELETE:-0}" = 1 ]; then "$S/stale-oleans.sh" --delete || true; fi
"$S/stale-oleans.sh" || st=1
log=$(mktemp "${TMPDIR:-/tmp}/port-prelude.XXXXXX")
trap 'rm -f "$log"' EXIT
lake build CompCert interp x86c Test > "$log" 2>&1; brc=$?
grep -E '^(error|✖)|Build completed|up-to-date' "$log" | tail -20
[ "$brc" -eq 0 ] || { tail -40 "$log"; echo "prelude: lake build failed"; exit 1; }
[ -f .lake/compcert-x86/compcert.ini ] || { echo "prelude: no .lake/compcert-x86 (tools/build-x86-reference.sh)"; exit 1; }
[ -x tools/ccomp-canon-x86 ] && [ -x tools/cpass2sexp-x86 ] && [ -x tools/csyntax2sexp-x86 ] ||
  { tools/build-x86-reference.sh >/dev/null 2>&1 || { echo "prelude: build-x86-reference.sh failed"; exit 1; }; }
tools/e2e-exporters.sh asm2s || { echo "prelude: e2e-exporters.sh failed"; exit 1; }
for o in exactinverse-oracle:build-exactinverse-oracle.sh floatcompare-oracle:build-floatcompare-oracle.sh \
         floatops-oracle:build-floatops-oracle.sh rotation-oracle-x86:build-rotation-oracle.sh; do
  [ -x "tools/${o%%:*}" ] || tools/"${o#*:}" >/dev/null 2>&1 || { echo "prelude: ${o#*:} failed"; st=1; }
done
[ "$st" -eq 0 ] && echo "prelude: ok" || echo "prelude: FAILED"
exit $st
