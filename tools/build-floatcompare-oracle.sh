#!/bin/bash
# Copyright (c) Meta Platforms, Inc. and affiliates.
#
# Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).

set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
source "$here/compcert-env.sh"
cp "$here/ExportFloatCompare.ml" "$COMPCERT/export/"
cd "$COMPCERT"
make -f Makefile.extr depend >/dev/null
ARCH=$(sed -n 's/^ARCH=//p' Makefile.config)
MENHIR_DIR=$(sed -n 's/^MENHIR_DIR=//p' Makefile.config)
DIRS="extraction lib common $ARCH backend cfrontend cparser driver export debug"
INCLUDES=""
for d in $DIRS; do INCLUDES="$INCLUDES -I $d"; done
FLAGS="-g -strict-sequence -safe-string $INCLUDES -I $MENHIR_DIR -I +str -I +unix -w -a"
OBJS=$(tools/modorder .depend.extr export/ExportFloatCompare.cmx)
# shellcheck disable=SC2086
make -f Makefile.extr $OBJS >/dev/null
# shellcheck disable=SC2086
ocamlopt $FLAGS -o "$here/floatcompare-oracle" str.cmxa unix.cmxa $OBJS
echo "built $here/floatcompare-oracle"
