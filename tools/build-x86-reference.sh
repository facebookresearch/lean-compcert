#!/bin/bash
# Copyright (c) Meta Platforms, Inc. and affiliates.
#
# Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).

# Build an isolated CompCert 3.17 x86_64-linux reference and its AST oracles.
set -euo pipefail

here=$(cd "$(dirname "$0")" && pwd)
root=$(dirname "$here")
source "$here/compcert-env.sh"

source_tree=${COMPCERT_SOURCE:-$COMPCERT}
dest=${COMPCERT_X86:-$root/.lake/compcert-x86}
jobs=${JOBS:-8}

if [ ! -f "$dest/VERSION" ]; then
  mkdir -p "$dest"
  cp -a "$source_tree/." "$dest/"
  (
    cd "$dest"
    ./configure x86_64-linux
    make clean
  )
fi

if [ ! -f "$dest/Makefile.config" ] ||
   ! grep -q '^ARCH=x86$' "$dest/Makefile.config" ||
   ! grep -q '^MODEL=64$' "$dest/Makefile.config"; then
  echo "$dest is not configured as x86_64-linux" >&2
  exit 1
fi

(cd "$dest" && make -j"$jobs")

COMPCERT="$dest" \
  CEXPORT_OUT="$here/csyntax2sexp-x86" \
  "$here/build-exporter.sh"
COMPCERT="$dest" \
  PASS_EXPORT_OUT="$here/cpass2sexp-x86" \
  "$here/build-pass-exporter.sh"
COMPCERT="$dest" CANON_OUT="$here/ccomp-canon-x86" \
  "$here/build-oracle.sh"

COMPCERT_X86="$dest" PASS_EXPORT_X86="$here/cpass2sexp-x86" \
  "$here/rtl-pass-export-smoke.sh"

# Native execution smoke test.  `mainvoid.c` intentionally exits with 10.
smoke_dir=$(mktemp -d)
trap 'rm -rf "$smoke_dir"' EXIT
"$dest/ccomp" -S -o "$smoke_dir/mainvoid.s" "$root/tests/c/mainvoid.c"
"${HOST_CC:-gcc}" -o "$smoke_dir/mainvoid" "$smoke_dir/mainvoid.s" \
  "$dest/runtime/libcompcert.a" -lm
set +e
"$smoke_dir/mainvoid" >"$smoke_dir/stdout" 2>"$smoke_dir/stderr"
smoke_status=$?
set -e
if [ "$smoke_status" -ne 10 ] || ! grep -qx 'void main' "$smoke_dir/stdout"; then
  echo "x86_64 native smoke test failed (exit $smoke_status)" >&2
  exit 1
fi

echo "x86_64 CompCert reference: $dest"
echo "x86_64 AST oracles: $here/csyntax2sexp-x86 $here/cpass2sexp-x86"
echo "x86_64 trace oracle: $here/ccomp-canon-x86"
echo "x86_64 post-RTL snapshot smoke test: ok"
echo "x86_64 native smoke test: ok"
