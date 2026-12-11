#!/bin/bash
# Copyright (c) Meta Platforms, Inc. and affiliates.
#
# Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).

# End-to-end native comparison from CompCert Csyntax plus untrusted
# inlining/allocation certificates through the complete Lean x86 pipeline.
set -euo pipefail

here=$(cd "$(dirname "$0")" && pwd)
root=$(dirname "$here")
x86_ref=${COMPCERT_X86:-$root/.lake/compcert-x86}
c_export=${CEXPORT_X86:-$here/csyntax2sexp-x86}
pass_export=${PASS_EXPORT_X86:-$here/cpass2sexp-x86}
lean_compiler=${COMPCERTLEAN_X86C:-$root/.lake/build/bin/x86c}
host_cc=${HOST_CC:-gcc}

for executable in "$c_export" "$pass_export" "$x86_ref/ccomp"; do
  [ -x "$executable" ] || { echo "missing executable: $executable" >&2; exit 1; }
done
[ -f "$x86_ref/runtime/libcompcert.a" ] || {
  echo "missing $x86_ref/runtime/libcompcert.a" >&2
  exit 1
}
(cd "$root" && lake build x86c >/dev/null) || exit 1
[ -x "$lean_compiler" ] || { echo "missing executable: $lean_compiler" >&2; exit 1; }

default_corpus=false
if [ "$#" -eq 0 ]; then
  default_corpus=true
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

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
passed=0

for source_file in "$@"; do
  [ -f "$source_file" ] || { echo "missing C source: $source_file" >&2; exit 1; }
  base=$(basename "$source_file" .c)
  dir=$(dirname "$source_file")
  common=( -fall -I "$dir" )

  COMPCERT_CONFIG="$x86_ref/compcert.ini" "$c_export" "${common[@]}" \
    -o "$tmp/$base.csyntax.sexp" "$source_file" >/dev/null
  COMPCERT_CONFIG="$x86_ref/compcert.ini" "$pass_export" -inline-candidates \
    "${common[@]}" -o "$tmp/$base.inline.sexp" "$source_file" >/dev/null
  COMPCERT_CONFIG="$x86_ref/compcert.ini" "$pass_export" -ltl \
    "${common[@]}" -o "$tmp/$base.ltl.sexp" "$source_file" >/dev/null

  "$lean_compiler" "$tmp/$base.csyntax.sexp" "$tmp/$base.inline.sexp" \
    "$tmp/$base.ltl.sexp" "$tmp/$base.lean.s"
  "$host_cc" -o "$tmp/$base.lean" "$tmp/$base.lean.s" \
    "$x86_ref/runtime/libcompcert.a" -lm

  COMPCERT_CONFIG="$x86_ref/compcert.ini" "$x86_ref/ccomp" -S \
    "${common[@]}" -o "$tmp/$base.reference.s" "$source_file" >/dev/null
  "$host_cc" -o "$tmp/$base.reference" "$tmp/$base.reference.s" \
    "$x86_ref/runtime/libcompcert.a" -lm

  set +e
  "$tmp/$base.lean" >"$tmp/$base.lean.stdout" 2>"$tmp/$base.lean.stderr"
  lean_status=$?
  "$tmp/$base.reference" >"$tmp/$base.reference.stdout" \
    2>"$tmp/$base.reference.stderr"
  reference_status=$?
  set -e

  [ "$lean_status" -eq "$reference_status" ] || {
    echo "$source_file: exit mismatch: Lean=$lean_status CompCert=$reference_status" >&2
    exit 1
  }
  cmp -s "$tmp/$base.lean.stdout" "$tmp/$base.reference.stdout" || {
    echo "$source_file: stdout differs" >&2
    diff -u "$tmp/$base.reference.stdout" "$tmp/$base.lean.stdout" >&2
    exit 1
  }
  cmp -s "$tmp/$base.lean.stderr" "$tmp/$base.reference.stderr" || {
    echo "$source_file: stderr differs" >&2
    diff -u "$tmp/$base.reference.stderr" "$tmp/$base.lean.stderr" >&2
    exit 1
  }
  printf 'ok  %-24s exit=%d\n' "$base" "$lean_status"
  passed=$((passed + 1))
done

# A certificate for a different program must be rejected by the allocation
# validator.  The default corpus already produced both files.
if $default_corpus; then
  if "$lean_compiler" "$tmp/arith.csyntax.sexp" "$tmp/arith.inline.sexp" \
      "$tmp/bigshift.ltl.sexp" "$tmp/tampered.s" >/dev/null 2>&1; then
    echo "mismatched allocation certificate was accepted" >&2
    exit 1
  fi
  echo "mismatched allocation certificate rejected"
fi

echo "$passed certificate-driven Csyntax-to-Asm executables matched CompCert native behavior"
