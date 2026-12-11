#!/bin/bash
# Copyright (c) Meta Platforms, Inc. and affiliates.
#
# Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).

# Validate the Lean x86 target codec against CompCert's selected ASTs.
set -uo pipefail

here=$(cd "$(dirname "$0")" && pwd)
root=$(dirname "$here")
# `lake env lean --run` builds nothing: build what the checker imports first.
"$here/lake-build-imports.sh" tools/x86opcheck.lean || exit 1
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

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
status=0
programs=0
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
    sel="$tmp/$label-$base.sel.sexp"
    rtl="$tmp/$label-$base.rtl.sexp"
    if ! COMPCERT_CONFIG="$x86_ref/compcert.ini" "$pass_export" \
        -cminorsel -o "$sel" "$source_file" >/dev/null 2>"$tmp/error"; then
      echo "x86 CminorSel oracle failed: $source_file" >&2
      head -1 "$tmp/error" >&2
      status=1
      continue
    fi
    if ! COMPCERT_CONFIG="$x86_ref/compcert.ini" "$pass_export" \
        -rtl -o "$rtl" "$source_file" >/dev/null 2>"$tmp/error"; then
      echo "x86 RTL oracle failed: $source_file" >&2
      head -1 "$tmp/error" >&2
      status=1
      continue
    fi
    outputs+=("$sel" "$rtl")
    programs=$((programs + 1))
  done
done

[ "$status" -eq 0 ] || exit "$status"
[ "${#outputs[@]}" -gt 0 ] || { echo "no C files found" >&2; exit 1; }

cd "$root"
lake env lean --run tools/x86opcheck.lean "${outputs[@]}"
echo "$programs x86-64 programs checked at CminorSel and RTL"
