#!/bin/bash
# Copyright (c) Meta Platforms, Inc. and affiliates.
#
# Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).

# Compare the second Lean Renumber invocation (after Constprop) with CompCert.
set -euo pipefail

here=$(cd "$(dirname "$0")" && pwd)
root=$(dirname "$here")
# `lake env lean --run` builds nothing: build what the checker imports first.
"$here/lake-build-imports.sh" tools/rtlrenumbercheck.lean || exit 1
x86_ref=${COMPCERT_X86:-$root/.lake/compcert-x86}
pass_export=${PASS_EXPORT_X86:-$here/cpass2sexp-x86}

[ -x "$pass_export" ] || {
  echo "missing $pass_export (run tools/build-x86-reference.sh)" >&2
  exit 1
}

if [ "$#" -eq 0 ]; then
  set -- "$root/tests/c" "$root/tests/algo"
fi

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

mapfile -t sources < <(rg --files "$@" -g '*.c' | sort)
args=()
count=0
for source in "${sources[@]}"; do
  stem="$tmp/$count"
  source_dir=$(dirname "$source")
  COMPCERT_CONFIG="$x86_ref/compcert.ini" "$pass_export" -rtl-constprop -fall \
    -I "$source_dir" -o "$stem.input.sexp" "$source"
  COMPCERT_CONFIG="$x86_ref/compcert.ini" "$pass_export" -rtl-renumber2 -fall \
    -I "$source_dir" -o "$stem.oracle.sexp" "$source"
  args+=("$stem.input.sexp" "$stem.oracle.sexp")
  count=$((count + 1))
done

(cd "$root" && lake env lean --run tools/rtlrenumbercheck.lean "${args[@]}")
