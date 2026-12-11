#!/bin/bash
# Copyright (c) Meta Platforms, Inc. and affiliates.
#
# Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).

# Build `tools/asm2s-x86` (tools/Asm2sDriver.ml, tools/ImportSexpAsm.ml):
# CompCert's own Asmexpand + PrintAsm (TargetPrinter ELF_System) applied to an
# Asm program imported from the Lean chain's dump (`x86c --asm-out`), linked
# against the object files of the built x86-64 CompCert 3.17 tree
# (.lake/compcert-x86, see tools/build-csyntax2sexp-x86.sh), like the
# exporters.  docs/E2E.md, "CompCert's printer for the Lean chain".
#
#   tools/build-asm2s-x86.sh            (output: tools/asm2s-x86, or $ASM2S_OUT)
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(dirname "$here")
export COMPCERT=${COMPCERT_X86:-$root/.lake/compcert-x86}
source "$here/compcert-env.sh"
output=${ASM2S_OUT:-$here/asm2s-x86}
case "$output" in /*) ;; *) output=$PWD/$output ;; esac
grep -q '^ARCH=x86$' "$COMPCERT/Makefile.config" && grep -q '^MODEL=64$' "$COMPCERT/Makefile.config" || {
  echo "no built x86-64 CompCert tree at $COMPCERT (tools/build-csyntax2sexp-x86.sh)" >&2; exit 1; }
cp "$here/ExportSexp.ml" "$here/ExportSexpCminor.ml" "$here/ExportSexpAsm.ml" \
  "$here/ImportSexpAsm.ml" "$here/Asm2sDriver.ml" "$COMPCERT/export/"
cp "$here/ExportSexpOpX86.ml" "$COMPCERT/export/ExportSexpOp.ml"
cd "$COMPCERT"
make -f Makefile.extr depend >/dev/null
MENHIR_DIR=$(sed -n 's/^MENHIR_DIR=//p' Makefile.config)
DIRS="extraction lib common x86 backend cfrontend cparser driver export debug"
INCLUDES=""
for d in $DIRS; do INCLUDES="$INCLUDES -I $d"; done
FLAGS="-g -strict-sequence -safe-string $INCLUDES -I $MENHIR_DIR -I +str -I +unix -w -a"
OBJS=$(tools/modorder .depend.extr export/Asm2sDriver.cmx)
# shellcheck disable=SC2086
make -f Makefile.extr $OBJS >/dev/null
# shellcheck disable=SC2086
ocamlopt $FLAGS -o "$output" str.cmxa unix.cmxa menhirLib.cmxa $OBJS
echo "built $output"
