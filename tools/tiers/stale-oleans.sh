#!/bin/bash
# Copyright (c) Meta Platforms, Inc. and affiliates.
#
# Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).

# List build products of the port whose Lean source no longer exists (after a module rename or
# move): .olean files under .lake/build/lib/lean/{CompCert,Test} without a matching .lean file.
# `lake env lean --run tools/*.lean` resolves imports through .lake/build/lib/lean WITHOUT building,
# so a test script that still imports an old module name keeps loading the stale .olean and can
# pass against code that no longer exists (Lake never deletes the outputs of removed modules).
# Exit 1 if any stale file is found.  Part of the tier prelude.
#
#   tools/tiers/stale-oleans.sh [--delete]   or STALE_DELETE=1 tools/tiers/stale-oleans.sh
#   (delete mode removes them, only build products under .lake/build, and exits 0)
set -uo pipefail
source "$(cd "$(dirname "$0")" && pwd)/common.sh"
lib=$PORT/.lake/build/lib/lean
delete=0
{ [ "${1:-}" = --delete ] || [ "${STALE_DELETE:-0}" = 1 ]; } && delete=1
n=0
while IFS= read -r o; do
  rel=${o#"$lib/"}; rel=${rel%.olean}
  if [ ! -f "$PORT/$rel.lean" ]; then
    echo "stale: $rel (.olean without $rel.lean)"
    n=$((n + 1))
    if [ "$delete" = 1 ]; then
      rm -f "$lib/$rel".olean "$lib/$rel".olean.hash "$lib/$rel".olean.private "$lib/$rel".olean.server \
            "$lib/$rel".ilean "$lib/$rel".ilean.hash "$lib/$rel".trace "$lib/$rel".trace.nobuild
    fi
  fi
done < <(find "$lib/CompCert" "$lib/Test" -name '*.olean' 2>/dev/null | sort)
if [ "$delete" = 1 ]; then echo "stale-oleans: $n stale module(s) deleted under $lib"; exit 0; fi
echo "stale-oleans: $n stale module(s) under $lib"
[ "$n" -eq 0 ]
