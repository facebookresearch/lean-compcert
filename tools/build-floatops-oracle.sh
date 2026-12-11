#!/bin/bash
# Copyright (c) Meta Platforms, Inc. and affiliates.
#
# Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).

# Build tools/floatops-oracle (tools/ExportFloatOps.ml) against the reference CompCert tree
# (extracted Flocq): the oracle of tools/floatopscheck.sh.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
source "$here/compcert-env.sh"
cp "$here/ExportFloatOps.ml" "$COMPCERT/export/"
cd "$COMPCERT"
make -f Makefile.extr depend >/dev/null
ARCH=$(sed -n 's/^ARCH=//p' Makefile.config)
MENHIR_DIR=$(sed -n 's/^MENHIR_DIR=//p' Makefile.config)
DIRS="extraction lib common $ARCH backend cfrontend cparser driver export debug"
INCLUDES=""
for d in $DIRS; do INCLUDES="$INCLUDES -I $d"; done
FLAGS="-g -strict-sequence -safe-string $INCLUDES -I $MENHIR_DIR -I +str -I +unix -w -a"
OBJS=$(tools/modorder .depend.extr export/ExportFloatOps.cmx)
# shellcheck disable=SC2086
make -f Makefile.extr $OBJS >/dev/null
# shellcheck disable=SC2086
ocamlopt $FLAGS -o "$here/floatops-oracle" str.cmxa unix.cmxa $OBJS
echo "built $here/floatops-oracle"
