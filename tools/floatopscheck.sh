#!/bin/bash
# Copyright (c) Meta Platforms, Inc. and affiliates.
#
# Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).

# Differential check of the port's float operations (CompCert/lib/Floats.lean)
# against CompCert 3.17's extracted Flocq: tools/ExportFloatOps.ml prints about
# 595,000 cases (edge values crossed, fixed-seed random values) for every
# operation computed through Lean's native Float/Float32 (add, sub, mul, div,
# sqrt, integer-to-float at both widths, single <-> double) and the bit-level
# ones (neg, abs, float-to-integer); tools/floatopscheck.lean recomputes them
# with CFloat/CFloat32 on the Lean runtime (native floats) and compares bit for
# bit.  Second stage: every FLOATOPS_KERNEL_STEP-th case (default 100) of the
# operations that have a logical model is checked by `decide +kernel`
# (tools/floatopskernel.py), i.e. through Lean core's Float.Model.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(dirname "$here")
# `lake env lean --run` builds nothing: build what the checker imports first.
"$here/lake-build-imports.sh" tools/floatopscheck.lean || exit 1
source "$here/compcert-env.sh"
exec 9>"$COMPCERT/.e2e-build.lock"; flock 9   # the build writes into $COMPCERT/export
if [ ! -x "$here/floatops-oracle" ] || [ "$here/ExportFloatOps.ml" -nt "$here/floatops-oracle" ]; then
  "$here/build-floatops-oracle.sh" >/dev/null 2>&1 || { echo "building floatops-oracle failed (tools/build-floatops-oracle.sh)"; exit 2; }
fi
exec 9>&-
cases=$(mktemp)
trap 'rm -f "$cases"' EXIT
(cd "$COMPCERT" && COMPCERT_CONFIG="$COMPCERT/compcert.ini" "$here/floatops-oracle") > "$cases"
# The oracle prints exactly this many cases (update with ExportFloatOps.ml).
expected=594861
(cd "$root" && lake env lean --run tools/floatopscheck.lean "$cases" --expect "$expected") | tee "$cases.out"
[ "${PIPESTATUS[0]}" -eq 0 ] || { rm -f "$cases.out"; exit 1; }
runtime_line=$(tail -1 "$cases.out" | sed 's/^float ops: //'); rm -f "$cases.out"
# Runs under `lake env lean --run`: the interpreter, which calls the Lean
# runtime's compiled float primitives (the compiled x86c inlines the same C
# primitives from lean.h).  Fails on an empty or truncated oracle output
# (expected case count, every operation present).
# Second stage: a sample checked by the kernel, i.e. through the logical model
# of Lean core's Float (Float.Model), not the runtime's native floats.
sample=$(mktemp --suffix=.lean)
trap 'rm -f "$cases" "$sample"' EXIT
python3 -I "$here/floatopskernel.py" "$cases" "${FLOATOPS_KERNEL_STEP:-100}" > "$sample"
total=$(sed -n 's/^-- total: //p' "$sample")
case "$total" in
  *" in 31 operations") ;;
  *) echo "float ops: kernel sample FAILED: '$total' (every one of the 31 operations needs cases)"; exit 1 ;;
esac
if (cd "$root" && lake env lean "$sample"); then
  echo "float ops: $runtime_line; kernel sample (Lean core's Float.Model and the port's bit-level code): $total, 0 mismatches"
else
  echo "float ops: kernel sample FAILED (the logical definitions disagree with Flocq, see above)"; exit 1
fi
