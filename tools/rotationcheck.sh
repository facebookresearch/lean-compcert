#!/bin/bash
# Copyright (c) Meta Platforms, Inc. and affiliates.
#
# Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).

set -euo pipefail

here=$(cd "$(dirname "$0")" && pwd)
root=$(dirname "$here")
# `lake env lean --run` builds nothing: build what the checker imports first.
"$here/lake-build-imports.sh" tools/rotationcheck.lean || exit 1
oracle=${ROTATION_ORACLE_X86:-$here/rotation-oracle-x86}
x86_ref=${COMPCERT_X86:-$root/.lake/compcert-x86}

if [ ! -x "$oracle" ]; then
  "$here/build-rotation-oracle.sh" >/dev/null
fi

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
COMPCERT_CONFIG="$x86_ref/compcert.ini" "$oracle" > "$tmp/rotations.tsv"
cd "$root"
lake env lean --run tools/rotationcheck.lean "$tmp/rotations.tsv"
