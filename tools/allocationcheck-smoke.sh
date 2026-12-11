#!/bin/bash
# Copyright (c) Meta Platforms, Inc. and affiliates.
#
# Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).

# Reproducible positive and negative smoke test for the Allocation oracle.
set -euo pipefail

here=$(cd "$(dirname "$0")" && pwd)
root=$(dirname "$here")
# `lake env lean --run` builds nothing: build what the checker imports first.
"$here/lake-build-imports.sh" tools/allocationcheck.lean || exit 1
x86_ref=${COMPCERT_X86:-$root/.lake/compcert-x86}
pass_export=${PASS_EXPORT_X86:-$here/cpass2sexp-x86}
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

COMPCERT_CONFIG="$x86_ref/compcert.ini" "$pass_export" -rtl-unusedglob \
  -fall -I "$root/tests/c" -o "$tmp/arith.rtl.sexp" "$root/tests/c/arith.c" >/dev/null
COMPCERT_CONFIG="$x86_ref/compcert.ini" "$pass_export" -ltl \
  -fall -I "$root/tests/c" -o "$tmp/arith.ltl.sexp" "$root/tests/c/arith.c" >/dev/null

(cd "$root" && lake env lean --run tools/allocationcheck.lean \
  "$tmp/arith.rtl.sexp" "$tmp/arith.ltl.sexp")

# A changed operation remains a well-formed LTL s-expression, but must not be
# trusted.  For this fixture it violates the allocation validator itself.
sed '0,/intconst 14/s//intconst 15/' "$tmp/arith.ltl.sexp" > "$tmp/tampered.ltl.sexp"
cmp -s "$tmp/arith.ltl.sexp" "$tmp/tampered.ltl.sexp" && {
  echo "smoke fixture no longer contains the expected operation" >&2
  exit 1
}
if (cd "$root" && lake env lean --run tools/allocationcheck.lean \
  "$tmp/arith.rtl.sexp" "$tmp/tampered.ltl.sexp" >"$tmp/tampered.out" 2>&1); then
  echo "tampered Allocation oracle was accepted" >&2
  exit 1
fi
grep -q 'failed Lean validation' "$tmp/tampered.out" || {
  cat "$tmp/tampered.out" >&2
  echo "tampered oracle was not rejected by the validator" >&2
  exit 1
}
echo "tampered Allocation oracle rejected by the Lean validator"
