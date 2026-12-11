#!/bin/bash
# Copyright (c) Meta Platforms, Inc. and affiliates.
#
# Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).

set -euo pipefail

here=$(cd "$(dirname "$0")" && pwd)
source "$here/compcert-env.sh"
output=${ROTATION_ORACLE_OUT:-$here/rotation-oracle-x86}

cp "$here/RotationOracle.ml" "$COMPCERT/export/RotationOracle.ml"
cd "$COMPCERT"
make -f Makefile.extr depend >/dev/null
arch=$(sed -n 's/^ARCH=//p' Makefile.config)
menhir_dir=$(sed -n 's/^MENHIR_DIR=//p' Makefile.config)
dirs="extraction lib common $arch backend cfrontend cparser driver export debug"
includes=""
for dir in $dirs; do includes="$includes -I $dir"; done
flags="-g -strict-sequence -safe-string $includes -I $menhir_dir -I +str -I +unix -w -a"
objects=$(tools/modorder .depend.extr export/RotationOracle.cmx)
# shellcheck disable=SC2086
make -f Makefile.extr $objects >/dev/null
# shellcheck disable=SC2086
ocamlopt $flags -o "$output" str.cmxa unix.cmxa menhirLib.cmxa $objects
echo "built $output"
