#!/bin/bash
# Copyright (c) Meta Platforms, Inc. and affiliates.
#
# Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).

# Make sure the two x86 exporters (tools/csyntax2sexp-x86, tools/cpass2sexp-x86),
# and with the argument `asm2s` the printer bridge tools/asm2s-x86, exist and are not older than their OCaml sources (tools/*.ml), rebuilding
# them if needed.
# Sourced or run by tools/e2e.sh and tools/e2e-libs.sh.  Exit status 2 with a
# message when a rebuild is needed and fails.
set -uo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
# The builders copy sources into the shared CompCert tree and run make there:
# serialise concurrent harnesses (they would race on .lake/compcert-x86/export).
lockdir=${COMPCERT_X86:-$(dirname "$here")/.lake/compcert-x86}
if [ -d "$lockdir" ]; then exec 9>"$lockdir/.e2e-build.lock"; flock 9; fi

stale() {  # binary is missing or older than some tools/*.ml
  [ -x "$1" ] || return 0
  [ -n "$(find "$here" -maxdepth 1 -name '*.ml' -newer "$1" -print -quit)" ]
}

if stale "$here/csyntax2sexp-x86"; then
  echo "e2e: rebuilding tools/csyntax2sexp-x86 (missing or older than tools/*.ml)" >&2
  "$here/build-csyntax2sexp-x86.sh" >/dev/null 2>&1 || {
    echo "e2e: rebuilding csyntax2sexp-x86 failed; run tools/build-csyntax2sexp-x86.sh" >&2; exit 2; }
fi
if stale "$here/cpass2sexp-x86"; then
  echo "e2e: rebuilding tools/cpass2sexp-x86 (missing or older than tools/*.ml)" >&2
  PASS_EXPORT_OUT="$here/cpass2sexp-x86" "$here/build-pass-exporter.sh" >/dev/null 2>&1 || {
    echo "e2e: rebuilding cpass2sexp-x86 failed; run" >&2
    echo "  PASS_EXPORT_OUT=$here/cpass2sexp-x86 tools/build-pass-exporter.sh" >&2; exit 2; }
fi
if [ "${1:-}" = asm2s ] && stale "$here/asm2s-x86"; then
  echo "e2e: rebuilding tools/asm2s-x86 (missing or older than tools/*.ml)" >&2
  "$here/build-asm2s-x86.sh" >/dev/null 2>&1 || {
    echo "e2e: rebuilding asm2s-x86 failed; run tools/build-asm2s-x86.sh" >&2; exit 2; }
fi
exit 0
