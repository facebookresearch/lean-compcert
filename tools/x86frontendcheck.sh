#!/bin/bash
# Copyright (c) Meta Platforms, Inc. and affiliates.
#
# Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).

# Compare the Lean front end through Cminor with CompCert x86_64-linux.
set -uo pipefail

here=$(cd "$(dirname "$0")" && pwd)
root=$(dirname "$here")
x86_ref=${COMPCERT_X86:-$root/.lake/compcert-x86}
c_export=${CEXPORT_X86:-$here/csyntax2sexp-x86}
pass_export=${PASS_EXPORT_X86:-$here/cpass2sexp-x86}

[ -x "$c_export" ] || {
  echo "missing $c_export (run tools/build-x86-reference.sh)" >&2
  exit 1
}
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

"$here/lake-build-imports.sh" tools/x86frontendcheck.lean Test.Conventions1 || exit 1

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
status=0
total=0
outputs=()

for dir in "$@"; do
  if [ ! -d "$dir" ]; then
    echo "missing corpus directory: $dir" >&2
    status=1
    continue
  fi
  label=$(basename "$dir")
  for source_file in "$dir"/*.c; do
    [ -e "$source_file" ] || continue
    base=$(basename "$source_file" .c)
    prefix="$tmp/$label-$base"
    common=( -fall -I "$dir" )
    if ! COMPCERT_CONFIG="$x86_ref/compcert.ini" "$c_export" "${common[@]}" \
        -o "$prefix.csyntax.sexp" "$source_file" >/dev/null 2>"$prefix.err" ||
       ! COMPCERT_CONFIG="$x86_ref/compcert.ini" "$c_export" -clight "${common[@]}" \
        -o "$prefix.clight.sexp" "$source_file" >/dev/null 2>"$prefix.err" ||
       ! COMPCERT_CONFIG="$x86_ref/compcert.ini" "$pass_export" -csharpminor \
        "${common[@]}" -o "$prefix.csharpminor.sexp" "$source_file" \
        >/dev/null 2>"$prefix.err" ||
       ! COMPCERT_CONFIG="$x86_ref/compcert.ini" "$pass_export" -cminor \
        "${common[@]}" -o "$prefix.cminor.sexp" "$source_file" \
        >/dev/null 2>"$prefix.err"; then
      echo "x86 front-end oracle failed: $source_file" >&2
      head -1 "$prefix.err" >&2
      status=1
      continue
    fi
    outputs+=("$prefix.csyntax.sexp" "$prefix.clight.sexp" \
      "$prefix.csharpminor.sexp" "$prefix.cminor.sexp")
    total=$((total + 1))
  done
done

[ "$status" -eq 0 ] || exit "$status"
[ "${#outputs[@]}" -gt 0 ] || { echo "no C files found" >&2; exit 1; }

cd "$root"
lake env lean --run tools/x86frontendcheck.lean "${outputs[@]}"
echo "$total x86-64 programs structurally identical through Cminor"
