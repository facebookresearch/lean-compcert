#!/bin/bash
# Copyright (c) Meta Platforms, Inc. and affiliates.
#
# Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).

# The Lean chain as one command, printed by CompCert's own printer:
#
#   tools/x86c-ocaml.sh [front-end flags] foo.c -o foo.s
#
# csyntax2sexp-x86 and cpass2sexp-x86 (-inline-candidates, -ltl) with
# -native-calls -fall and the given flags, x86c (verified chain, Asm dump with
# the Csyntax digest), then asm2s-x86 (CompCert's Asmexpand + PrintAsm, with
# its fail-closed checks).  The single wiring of docs/E2E.md §3.5 and §7
# (tools/e2e.sh and tools/e2e-libs.sh do the same steps).  Intermediate files
# go to a temporary directory (kept with KEEP=1).  Exit status: that of the
# first failing step (asm2s-x86: 1 failed check, 3 unsupported).
set -uo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(dirname "$here")
x86_ref=${COMPCERT_X86:-$root/.lake/compcert-x86}
export COMPCERT_CONFIG="$x86_ref/compcert.ini"
src=""; out=""; flags=()
while [ "$#" -gt 0 ]; do
  case "$1" in
    -o) out=$2; shift 2 ;;
    *.c) src=$1; shift ;;
    *) flags+=("$1"); shift ;;
  esac
done
[ -n "$src" ] && [ -n "$out" ] || { echo "usage: $0 [front-end flags] foo.c -o foo.s" >&2; exit 2; }
(cd "$root" && lake build x86c >/dev/null) || exit 2
"$here/e2e-exporters.sh" asm2s || exit 2
rm -f "$out"   # no stale output if a step fails
t=$(mktemp -d "${TMPDIR:-/tmp}/x86c-ocaml.XXXXXX")
[ "${KEEP:-0}" = 1 ] && echo "intermediate files in $t" >&2 || trap 'rm -rf "$t"' EXIT
F=(-native-calls -fall -stdlib "$x86_ref/runtime" "${flags[@]}")
"$here/csyntax2sexp-x86" "${F[@]}" -o "$t/cs.sexp" "$src" || exit $?
"$here/cpass2sexp-x86" -inline-candidates "${F[@]}" -o "$t/inl.sexp" "$src" || exit $?
"$here/cpass2sexp-x86" -ltl "${F[@]}" -o "$t/ltl.sexp" "$src" || exit $?
"$root/.lake/build/bin/x86c" "$t/cs.sexp" "$t/inl.sexp" "$t/ltl.sexp" - --asm-out "$t/asm.sexp" || exit $?
"$here/asm2s-x86" "${F[@]}" -csyntax "$t/cs.sexp" -lean-asm "$t/asm.sexp" -o "$out" "$src"
