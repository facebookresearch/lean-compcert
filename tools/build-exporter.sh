#!/bin/bash
# Copyright (c) Meta Platforms, Inc. and affiliates.
#
# Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).

# Build `csyntax2sexp`, the CompCert front end wired to our s-expression
# printer.  The sources live here (versioned with compcertlean) and are copied
# into the reference CompCert tree, whose object files they link against.
#
#   ./tools/build-exporter.sh
#
# Produces tools/csyntax2sexp.
set -euo pipefail

here=$(cd "$(dirname "$0")" && pwd)
source "$here/compcert-env.sh"
output=${CEXPORT_OUT:-$here/csyntax2sexp}

cp "$here/ExportSexp.ml" "$here/ExportSexpClight.ml" "$here/ExportSexpDriver.ml" \
   "$COMPCERT/export/"

cd "$COMPCERT"
# Regenerate the dependency file so that the two new modules are known, then
# link them the same way Makefile.extr links clightgen.
make -f Makefile.extr depend >/dev/null

eval "$(sed -n 's/^\(ARCH\)=\(.*\)$/\1=\2/p' Makefile.config)"
MENHIR_DIR=$(sed -n 's/^MENHIR_DIR=//p' Makefile.config)
DIRS="extraction lib common $ARCH backend cfrontend cparser driver export debug"
INCLUDES=$(for d in $DIRS; do printf -- "-I %s " "$d"; done)
FLAGS="-g -strict-sequence -safe-string $INCLUDES -I $MENHIR_DIR -I +str -I +unix -w -a"

OBJS=$(tools/modorder .depend.extr export/ExportSexpDriver.cmx)
# shellcheck disable=SC2086
make -f Makefile.extr $OBJS >/dev/null
# shellcheck disable=SC2086
ocamlopt $FLAGS -o "$output" str.cmxa unix.cmxa menhirLib.cmxa $OBJS

echo "built $output"
