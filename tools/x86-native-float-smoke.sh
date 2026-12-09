#!/bin/bash
# Strict native comparison for the scalar floating-point printer fragment.
set -euo pipefail

here=$(cd "$(dirname "$0")" && pwd)
root=$(dirname "$here")

"$here/x86-native-extended-smoke.sh" \
  "$root/tests/c/native_float_fragment.c"
