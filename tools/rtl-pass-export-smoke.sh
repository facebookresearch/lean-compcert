#!/bin/bash
# Copyright (c) Meta Platforms, Inc. and affiliates.
#
# Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).

# Reproducible smoke test for every reference post-RTL S-expression snapshot.
set -euo pipefail

here=$(cd "$(dirname "$0")" && pwd)
root=$(dirname "$here")
# `lake env lean --run` builds nothing: build what the checker imports first.
"$here/lake-build-imports.sh" tools/rtlpasscheck.lean tools/rtlinliningcheck.lean tools/rtlunusedglobcheck.lean || exit 1
x86_ref=${COMPCERT_X86:-$root/.lake/compcert-x86}
pass_export=${PASS_EXPORT_X86:-$here/cpass2sexp-x86}
source_file=${1:-$root/tests/lowlevel/passes.c}

[ -x "$pass_export" ] || {
  echo "missing $pass_export (run tools/build-x86-reference.sh)" >&2
  exit 1
}
[ -f "$x86_ref/compcert.ini" ] || {
  echo "missing $x86_ref/compcert.ini (run tools/build-x86-reference.sh)" >&2
  exit 1
}
[ -f "$source_file" ] || { echo "missing smoke source: $source_file" >&2; exit 1; }

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
source_dir=$(dirname "$source_file")
modes=(
  rtl
  rtl-tailcall
  rtl-inlining
  rtl-renumber
  rtl-constprop
  rtl-renumber2
  rtl-cse
  rtl-deadcode
  rtl-unusedglob
)
outputs=()

dump() {
  local mode=$1 output=$2
  shift 2
  COMPCERT_CONFIG="$x86_ref/compcert.ini" "$pass_export" "-$mode" -fall \
    -I "$source_dir" "$@" -o "$output" "$source_file"
}

for mode in "${modes[@]}"; do
  dump "$mode" "$tmp/$mode.1.sexp"
  dump "$mode" "$tmp/$mode.2.sexp"
  cmp "$tmp/$mode.1.sexp" "$tmp/$mode.2.sexp"
  test -s "$tmp/$mode.1.sexp"
  grep -q '^(rtl' "$tmp/$mode.1.sexp"
  outputs+=("$tmp/$mode.1.sexp")
done

(cd "$root" && lake env lean --run tools/rtlpasscheck.lean "${outputs[@]}")

# The RTL AST does not retain C linkage/inline attributes.  Export the exact
# eligibility set computed by CompCert's Inliningaux and feed it to the
# parametric Lean transformation before comparing the complete output AST.
dump inline-candidates "$tmp/inline-candidates.sexp"
(cd "$root" && lake env lean --run tools/rtlinliningcheck.lean \
  "$tmp/rtl-tailcall.1.sexp" "$tmp/inline-candidates.sexp" \
  "$tmp/rtl-inlining.1.sexp")
(cd "$root" && lake env lean --run tools/rtlunusedglobcheck.lean \
  "$tmp/rtl-deadcode.1.sexp" "$tmp/rtl-unusedglob.1.sexp")

# Conditional passes must be exact identities when their compiler option is
# disabled.  These comparisons also catch accidental stage reordering.
dump rtl "$tmp/raw-disabled.sexp" -fno-tailcalls
dump rtl-tailcall "$tmp/tailcall-disabled.sexp" -fno-tailcalls
cmp "$tmp/raw-disabled.sexp" "$tmp/tailcall-disabled.sexp"

dump rtl-renumber "$tmp/renumber-before-constprop.sexp" -fno-const-prop
dump rtl-constprop "$tmp/constprop-disabled.sexp" -fno-const-prop
dump rtl-renumber2 "$tmp/renumber2-disabled.sexp" -fno-const-prop
cmp "$tmp/renumber-before-constprop.sexp" "$tmp/constprop-disabled.sexp"
cmp "$tmp/constprop-disabled.sexp" "$tmp/renumber2-disabled.sexp"

dump rtl-renumber2 "$tmp/renumber2-before-cse.sexp" -fno-cse
dump rtl-cse "$tmp/cse-disabled.sexp" -fno-cse
cmp "$tmp/renumber2-before-cse.sexp" "$tmp/cse-disabled.sexp"

dump rtl-cse "$tmp/cse-before-deadcode.sexp" -fno-redundancy
dump rtl-deadcode "$tmp/deadcode-disabled.sexp" -fno-redundancy
cmp "$tmp/cse-before-deadcode.sexp" "$tmp/deadcode-disabled.sexp"

echo "9 deterministic x86 RTL snapshots exported; inlining and Unusedglob matched byte for byte; 4 conditional-pass identities checked"
