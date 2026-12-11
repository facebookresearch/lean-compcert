#!/bin/bash
# Copyright (c) Meta Platforms, Inc. and affiliates.
#
# Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).

# Execute assembly emitted from Lean's x86 Asm AST and compare observable
# stdout, stderr and exit status with CompCert 3.17.
set -uo pipefail

here=$(cd "$(dirname "$0")" && pwd)
root=$(dirname "$here")
x86_ref=${COMPCERT_X86:-$root/.lake/compcert-x86}
pass_export=${PASS_EXPORT_X86:-$here/cpass2sexp-x86}
host_cc=${HOST_CC:-gcc}

[ -x "$pass_export" ] || {
  echo "missing $pass_export (run tools/build-x86-reference.sh)" >&2
  exit 1
}
[ -x "$x86_ref/ccomp" ] || {
  echo "missing $x86_ref/ccomp (run tools/build-x86-reference.sh)" >&2
  exit 1
}
[ -f "$x86_ref/runtime/libcompcert.a" ] || {
  echo "missing $x86_ref/runtime/libcompcert.a" >&2
  exit 1
}

if [ "$#" -eq 0 ]; then
  set -- "$root/tests/c/arith.c" "$root/tests/c/bigshift.c" \
    "$root/tests/c/shifts.c" "$root/tests/c/mainvoid.c"
fi

"$here/lake-build-imports.sh" tools/x86asmprint.lean || exit 1

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
passed=0

for source_file in "$@"; do
  [ -f "$source_file" ] || { echo "missing C source: $source_file" >&2; exit 1; }
  base=$(basename "$source_file" .c)
  dir=$(dirname "$source_file")
  common=( -fall -I "$dir" )

  COMPCERT_CONFIG="$x86_ref/compcert.ini" "$pass_export" -mach \
    "${common[@]}" -o "$tmp/$base.mach.sexp" "$source_file" >/dev/null || exit 1
  (cd "$root" && lake env lean --run tools/x86asmprint.lean \
    "$tmp/$base.mach.sexp" "$tmp/$base.lean.s") || exit 1

  "$host_cc" -o "$tmp/$base.lean" "$tmp/$base.lean.s" \
    "$x86_ref/runtime/libcompcert.a" -lm || exit 1
  "$x86_ref/ccomp" -S "${common[@]}" -o "$tmp/$base.reference.s" "$source_file" \
    >/dev/null || exit 1
  "$host_cc" -o "$tmp/$base.reference" "$tmp/$base.reference.s" \
    "$x86_ref/runtime/libcompcert.a" -lm || exit 1

  set +e
  "$tmp/$base.lean" >"$tmp/$base.lean.stdout" 2>"$tmp/$base.lean.stderr"
  lean_status=$?
  "$tmp/$base.reference" >"$tmp/$base.reference.stdout" 2>"$tmp/$base.reference.stderr"
  reference_status=$?
  set -e

  if [ "$lean_status" -ne "$reference_status" ]; then
    echo "$source_file: exit mismatch: Lean=$lean_status CompCert=$reference_status" >&2
    exit 1
  fi
  if ! cmp -s "$tmp/$base.lean.stdout" "$tmp/$base.reference.stdout"; then
    echo "$source_file: stdout differs" >&2
    diff -u "$tmp/$base.reference.stdout" "$tmp/$base.lean.stdout" >&2
    exit 1
  fi
  if ! cmp -s "$tmp/$base.lean.stderr" "$tmp/$base.reference.stderr"; then
    echo "$source_file: stderr differs" >&2
    diff -u "$tmp/$base.reference.stderr" "$tmp/$base.lean.stderr" >&2
    exit 1
  fi
  printf 'ok  %-20s exit=%d\n' "$base" "$lean_status"
  passed=$((passed + 1))
done

echo "$passed Lean-produced x86-64 assembly programs matched CompCert native behavior"
