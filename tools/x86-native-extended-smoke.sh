#!/bin/bash
# Copyright (c) Meta Platforms, Inc. and affiliates.
#
# Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).

# Larger native behavior comparison for Lean-produced x86-64 assembly.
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
  # `printf2.c` is intentionally not part of this strict default corpus: its
  # output contains a raw function address, which legitimately differs when
  # the independently generated assemblies have different code sizes.  We do
  # not normalize that observable output.
  set -- \
    "$root/tests/c/arith.c" \
    "$root/tests/c/array2d.c" \
    "$root/tests/c/arrays.c" \
    "$root/tests/c/bigshift.c" \
    "$root/tests/c/bitfieldops.c" \
    "$root/tests/c/bitfields.c" \
    "$root/tests/c/bool.c" \
    "$root/tests/c/bss.c" \
    "$root/tests/c/casts.c" \
    "$root/tests/c/charshort.c" \
    "$root/tests/c/deeprec.c" \
    "$root/tests/c/designated.c" \
    "$root/tests/c/fptrarray.c" \
    "$root/tests/c/float2.c" \
    "$root/tests/c/floats.c" \
    "$root/tests/c/fminmax.c" \
    "$root/tests/c/funcs.c" \
    "$root/tests/c/gotoout.c" \
    "$root/tests/c/initaddrof.c" \
    "$root/tests/c/intmin.c" \
    "$root/tests/c/loops.c" \
    "$root/tests/c/mainvoid.c" \
    "$root/tests/c/mutual.c" \
    "$root/tests/c/nanbits.c" \
    "$root/tests/c/native_float_fragment.c" \
    "$root/tests/c/nonascii.c" \
    "$root/tests/c/overflow.c" \
    "$root/tests/c/ptrs.c" \
    "$root/tests/c/printf1.c" \
    "$root/tests/c/seqops.c" \
    "$root/tests/c/shifts.c" \
    "$root/tests/c/sizeofs.c" \
    "$root/tests/c/sizeofside.c" \
    "$root/tests/c/staticlocal.c" \
    "$root/tests/c/strings.c" \
    "$root/tests/c/structs.c" \
    "$root/tests/c/switchgoto.c"
fi

"$here/lake-build-imports.sh" tools/x86asmprint-extended.lean || exit 1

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
  (cd "$root" && lake env lean --run tools/x86asmprint-extended.lean \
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

echo "$passed extended Lean-produced x86-64 programs matched CompCert native behavior"
