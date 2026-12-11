#!/bin/bash
# Copyright (c) Meta Platforms, Inc. and affiliates.
#
# Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).

# Strict whole-corpus comparison of Lean Linearize with CompCert 3.17 x86-64.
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

"$here/lake-build-imports.sh" tools/linearizecheck.lean || exit 1

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
programs=0

for dir in "$@"; do
  [ -d "$dir" ] || { echo "missing corpus directory: $dir" >&2; exit 1; }
  label=$(basename "$dir")
  for source_file in "$dir"/*.c; do
    [ -e "$source_file" ] || continue
    base=$(basename "$source_file" .c)
    prefix="$tmp/$label-$base"
    common=( -fall -I "$dir" )
    COMPCERT_CONFIG="$x86_ref/compcert.ini" "$pass_export" -ltl \
      "${common[@]}" -o "$prefix.ltl.sexp" "$source_file" >/dev/null
    COMPCERT_CONFIG="$x86_ref/compcert.ini" "$pass_export" -linearize \
      "${common[@]}" -o "$prefix.linear.sexp" "$source_file" >/dev/null
    if ! (cd "$root" && lake env lean --run tools/linearizecheck.lean \
      "$prefix.ltl.sexp" "$prefix.linear.sexp" >/dev/null); then
      echo "Linearize mismatch: $source_file" >&2
      exit 1
    fi
    # The pipeline order: Linearize runs on the tunneled LTL, which can
    # contain dead blocks (Tunneling does not remove nodes).  CompCert lays
    # out the reachable blocks only; so must the port.
    COMPCERT_CONFIG="$x86_ref/compcert.ini" "$pass_export" -ltl-tunneling \
      "${common[@]}" -o "$prefix.tunneled.sexp" "$source_file" >/dev/null
    COMPCERT_CONFIG="$x86_ref/compcert.ini" "$pass_export" -linear \
      "${common[@]}" -o "$prefix.linear-tunneled.sexp" "$source_file" >/dev/null
    if ! (cd "$root" && lake env lean --run tools/linearizecheck.lean \
      "$prefix.tunneled.sexp" "$prefix.linear-tunneled.sexp" >/dev/null); then
      echo "Linearize mismatch after Tunneling: $source_file" >&2
      exit 1
    fi
    programs=$((programs + 1))
  done
done

[ "$programs" -gt 0 ] || { echo "no C files found" >&2; exit 1; }
echo "$programs x86-64 programs matched CompCert Linearize exactly (direct and after Tunneling)"
