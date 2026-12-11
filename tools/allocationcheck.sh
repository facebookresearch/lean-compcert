#!/bin/bash
# Copyright (c) Meta Platforms, Inc. and affiliates.
#
# Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).

# Validate CompCert's untrusted register-allocation decisions with Lean and
# compare the complete reconstructed LTL AST byte-for-byte.
set -uo pipefail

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

"$here/lake-build-imports.sh" tools/allocationcheck.lean || exit 1

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
declare -a pairs=()
total=0
rejected=0

for input in "$@"; do
  if [ -d "$input" ]; then
    dir="$input"
    sources=("$dir"/*.c)
  elif [ -f "$input" ] && [[ "$input" = *.c ]]; then
    dir=$(dirname "$input")
    sources=("$input")
  else
    echo "missing corpus directory or C file: $input" >&2
    exit 1
  fi
  label=$(basename "$dir")
  for source_file in "${sources[@]}"; do
    [ -e "$source_file" ] || continue
    total=$((total + 1))
    base=$(basename "$source_file" .c)
    prefix="$tmp/$label-$base"
    common=( -fall -I "$dir" )
    if ! COMPCERT_CONFIG="$x86_ref/compcert.ini" "$pass_export" -rtl-unusedglob \
      "${common[@]}" -o "$prefix.rtl.sexp" "$source_file" >/dev/null 2>"$prefix.rtl.err"; then
      echo "REJECTED RTL input: $source_file" >&2
      sed 's/^/  /' "$prefix.rtl.err" >&2
      rejected=$((rejected + 1))
      continue
    fi
    if ! COMPCERT_CONFIG="$x86_ref/compcert.ini" "$pass_export" -ltl \
      "${common[@]}" -o "$prefix.ltl.sexp" "$source_file" >/dev/null 2>"$prefix.ltl.err"; then
      echo "REJECTED Allocation oracle: $source_file" >&2
      sed 's/^/  /' "$prefix.ltl.err" >&2
      rejected=$((rejected + 1))
      continue
    fi
    pairs+=("$prefix.rtl.sexp" "$prefix.ltl.sexp")
  done
done

[ "$total" -gt 0 ] || { echo "no C files found" >&2; exit 1; }
if [ "$rejected" -ne 0 ]; then
  echo "Allocation oracle: $total discovered, $rejected rejected, $((total - rejected)) generated" >&2
  exit 1
fi

if ! (cd "$root" && lake env lean --run tools/allocationcheck.lean "${pairs[@]}"); then
  echo "Allocation oracle: $total discovered, validation or AST comparison failed" >&2
  exit 1
fi
echo "Allocation oracle coverage: $total discovered, $total validated, 0 rejected, 0 omitted"
