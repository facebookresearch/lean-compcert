#!/bin/bash
# Copyright (c) Meta Platforms, Inc. and affiliates.
#
# Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).

set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(dirname "$here")
# `lake env lean --run` builds nothing: build what the checker imports first.
"$here/lake-build-imports.sh" tools/exactinversecheck.lean || exit 1
source "$here/compcert-env.sh"
[ -x "$here/exactinverse-oracle" ] || "$here/build-exactinverse-oracle.sh"
oracle=$(mktemp)
lean=$(mktemp)
trap 'rm -f "$oracle" "$lean"' EXIT
(cd "$COMPCERT" && COMPCERT_CONFIG="$COMPCERT/compcert.ini" "$here/exactinverse-oracle") > "$oracle"
(cd "$root" && lake env lean --run tools/exactinversecheck.lean) > "$lean"
if ! cmp -s "$oracle" "$lean"; then
  echo "exactInverse differential check failed"
  diff -u "$oracle" "$lean" | head -80 || true
  exit 1
fi
lines=$(wc -l < "$oracle")
echo "exactInverse: $lines bit-exact CompCert/Lean cases, every accepted divisor covered"
