#!/bin/bash
# Copyright (c) Meta Platforms, Inc. and affiliates.
#
# Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).

# Strict whole-corpus comparison of Lean Tailcall with CompCert 3.17 x86-64.
set -euo pipefail

here=$(cd "$(dirname "$0")" && pwd)
root=$(dirname "$here")
x86_ref=${COMPCERT_X86:-$root/.lake/compcert-x86}
pass_export=${PASS_EXPORT_X86:-$here/cpass2sexp-x86}

[ -x "$pass_export" ] || {
  echo "missing $pass_export (run tools/build-x86-reference.sh)" >&2
  exit 1
}
[ -f "$x86_ref/compcert.ini" ] || {
  echo "missing $x86_ref/compcert.ini (run tools/build-x86-reference.sh)" >&2
  exit 1
}

if [ "$#" -eq 0 ]; then
  set -- "$root/tests/c" "$root/tests/algo"
fi

"$here/lake-build-imports.sh" tools/rtltailcallcheck.lean || exit 1

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
pairs=()
programs=0

for dir in "$@"; do
  [ -d "$dir" ] || { echo "missing corpus directory: $dir" >&2; exit 1; }
  label=$(basename "$dir")
  for source_file in "$dir"/*.c; do
    [ -e "$source_file" ] || continue
    base=$(basename "$source_file" .c)
    prefix="$tmp/$label-$base"
    common=( -fall -I "$dir" )
    COMPCERT_CONFIG="$x86_ref/compcert.ini" "$pass_export" -rtl \
      "${common[@]}" -o "$prefix.rtl.sexp" "$source_file" >/dev/null
    COMPCERT_CONFIG="$x86_ref/compcert.ini" "$pass_export" -rtl-tailcall \
      "${common[@]}" -o "$prefix.tailcall.sexp" "$source_file" >/dev/null
    pairs+=("$prefix.rtl.sexp" "$prefix.tailcall.sexp")
    programs=$((programs + 1))
  done
done

[ "$programs" -gt 0 ] || { echo "no C files found" >&2; exit 1; }
(cd "$root" && lake env lean --run tools/rtltailcallcheck.lean "${pairs[@]}")
