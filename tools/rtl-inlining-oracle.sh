#!/bin/bash
# Copyright (c) Meta Platforms, Inc. and affiliates.
#
# Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).

# Compare Lean's executable RTL inliner with CompCert's extracted x86 pass.
set -euo pipefail

here=$(cd "$(dirname "$0")" && pwd)
root=$(dirname "$here")
# `lake env lean --run` builds nothing: build what the checker imports first.
"$here/lake-build-imports.sh" tools/rtlinliningcheck.lean || exit 1
x86_ref=${COMPCERT_X86:-$root/.lake/compcert-x86}
pass_export=${PASS_EXPORT_X86:-$here/cpass2sexp-x86}

[ -x "$pass_export" ] || {
  echo "missing $pass_export (run tools/build-x86-reference.sh)" >&2
  exit 1
}

if [ "$#" -eq 0 ]; then
  mapfile -t default_sources < <(cd "$root" && rg --files tests/c tests/algo -g '*.c' | sort)
  set -- "${default_sources[@]/#/$root/}"
fi

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

passed=0
for source_file in "$@"; do
  stem=$(basename "$source_file" .c)
  source_dir=$(dirname "$source_file")
  export_one() {
    local mode=$1 output=$2
    if ! COMPCERT_CONFIG="$x86_ref/compcert.ini" "$pass_export" "$mode" -fall \
        -I "$source_dir" -o "$output" "$source_file" 2>"$tmp/export.err"; then
      echo "FAIL $source_file ($mode)" >&2
      cat "$tmp/export.err" >&2
      exit 1
    fi
  }
  export_one -rtl-tailcall "$tmp/$stem.source.sexp"
  export_one -inline-candidates "$tmp/$stem.candidates.sexp"
  export_one -rtl-inlining "$tmp/$stem.expected.sexp"
  if ! check_out=$(cd "$root" && lake env lean --run tools/rtlinliningcheck.lean \
      "$tmp/$stem.source.sexp" "$tmp/$stem.candidates.sexp" \
      "$tmp/$stem.expected.sexp" 2>&1); then
    echo "FAIL $source_file" >&2
    printf '%s\n' "$check_out" >&2
    exit 1
  fi
  passed=$((passed + 1))
done

echo "$passed RTL inlining snapshots match CompCert byte for byte"
