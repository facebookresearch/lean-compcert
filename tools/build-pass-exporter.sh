#!/bin/bash
# Copyright (c) Meta Platforms, Inc. and affiliates.
#
# Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).

# Build the Rocq-extracted Csharpminor/Cminor structural oracle.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
source "$here/compcert-env.sh"
output=${PASS_EXPORT_OUT:-$here/cpass2sexp}
arch=$(sed -n 's/^ARCH=//p' "$COMPCERT/Makefile.config")
# Only the x86-64 configuration is supported (the AArch64 operator exporter was removed with the
# port's AArch64 target, port-preclean).
[ "$arch" = x86 ] || { echo "build-pass-exporter.sh: $COMPCERT is configured for '$arch', not x86" >&2; exit 1; }
op_export="$here/ExportSexpOpX86.ml"
cp "$here/ExportSexp.ml" "$here/ExportSexpCminor.ml" \
  "$here/ExportSexpCsharpminor.ml" \
  "$here/ExportSexpCminorSel.ml" "$here/ExportSexpRTL.ml" \
  "$here/ExportSexpLTL.ml" \
  "$here/ExportSexpLinear.ml" \
  "$here/ExportSexpMach.ml" \
  "$here/ExportSexpAsm.ml" \
  "$here/ExportSexpPassDriver.ml" "$COMPCERT/export/"
cp "$op_export" "$COMPCERT/export/ExportSexpOp.ml"
cd "$COMPCERT"
make -f Makefile.extr depend >/dev/null
ARCH=$arch
MENHIR_DIR=$(sed -n 's/^MENHIR_DIR=//p' Makefile.config)
DIRS="extraction lib common $ARCH backend cfrontend cparser driver export debug"
INCLUDES=""
for d in $DIRS; do INCLUDES="$INCLUDES -I $d"; done
FLAGS="-g -strict-sequence -safe-string $INCLUDES -I $MENHIR_DIR -I +str -I +unix -w -a"
OBJS=$(tools/modorder .depend.extr export/ExportSexpPassDriver.cmx)
# shellcheck disable=SC2086
make -f Makefile.extr $OBJS >/dev/null
# shellcheck disable=SC2086
ocamlopt $FLAGS -o "$output" str.cmxa unix.cmxa menhirLib.cmxa $OBJS
echo "built $output"
