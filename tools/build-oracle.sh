#!/bin/bash
# Copyright (c) Meta Platforms, Inc. and affiliates.
#
# Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).

# Build `tools/ccomp-canon`, the *canonical-trace* oracle.
#
#   ./tools/build-oracle.sh
#
# `ccomp -interp -trace` prints through OCaml's `Format` with the margin at 78
# columns, `max_indent` at 30 and `max_boxes` at 10.  The box limit makes the
# stock trace **lossy**: past the tenth box `Format` prints `pp_ellipsis`, a
# bare `.`, so `tests/c/sizeofs.c` reports `return (int) (. + . + ...)` where
# real subexpressions stand.  `tools/Interp.ml` is `driver/Interp.ml` plus a
# `-canonical-trace` flag that lifts all three limits; comparing against
# *that* oracle compares the whole state at every step, which is strictly
# stronger.  The stock `ccomp` stays in place and stays the reference for the
# exit code, stdout and the rule sequence.
#
# `driver/Interp.ml` and `driver/Driver.ml` are tracked files of the enclosing
# repository, so this script puts them back exactly as it found them and
# refuses to finish if the CompCert tree is left dirty.
set -euo pipefail

here=$(cd "$(dirname "$0")" && pwd)
source "$here/compcert-env.sh"
output=${CANON_OUT:-$COMPCERT_CANON}

files=(driver/Interp.ml driver/Driver.ml)
backup=$(mktemp -d)

restore() {
  local f
  for f in "${files[@]}"; do
    [ -f "$backup/$(basename "$f")" ] && cp "$backup/$(basename "$f")" "$COMPCERT/$f"
  done
}
trap 'restore; rm -rf "$backup"' EXIT

for f in "${files[@]}"; do cp "$COMPCERT/$f" "$backup/$(basename "$f")"; done

# --- build the patched ccomp -------------------------------------------------
for f in "${files[@]}"; do cp "$here/$(basename "$f")" "$COMPCERT/$f"; done
(cd "$COMPCERT" && make -j8 ccomp >/dev/null)
cp "$COMPCERT/ccomp" "$output"

# --- put the tree back, and rebuild the stock ccomp --------------------------
restore
(cd "$COMPCERT" && make -j8 ccomp >/dev/null)

# --- the tree must be pristine -----------------------------------------------
dirty=$(cd "$COMPCERT" && git status --porcelain . 2>/dev/null || true)
if [ -n "$dirty" ]; then
  echo "ERROR: the CompCert tree is not pristine after building the oracle:"
  printf '%s\n' "$dirty"
  exit 1
fi

echo "built $output; $COMPCERT is pristine"
