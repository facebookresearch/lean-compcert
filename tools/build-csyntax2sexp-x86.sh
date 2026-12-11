#!/bin/bash
# Copyright (c) Meta Platforms, Inc. and affiliates.
#
# Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).

# Build `tools/csyntax2sexp-x86`, the x86_64 CompCert front end wired to our
# s-expression printer: the exporter of the x86 end-to-end tests (tools/e2e.sh,
# tools/e2e-libs.sh).
#
#   ./tools/build-csyntax2sexp-x86.sh
#
# It links against the object files of a BUILT x86_64-linux CompCert 3.17
# tree, by default `.lake/compcert-x86` (not committed, ~300 MB).  If that
# tree is missing:
#
#   * copy it from a worktree that has it (timestamps preserved, no rebuild):
#       COMPCERT_X86_FROM=<worktree>/compcert-port/.lake/compcert-x86 \
#         ./tools/build-csyntax2sexp-x86.sh
#   * or build it from a CompCert 3.17 source tree (COMPCERT_SOURCE, e.g.
#     CompCert's v3.17.tar.gz extracted):
#       ./tools/build-x86-reference.sh
#     (full Coq build of CompCert, needs the opam switch of compcert-env.sh
#     with Coq 8.20.1 and menhir, and gcc; it also builds csyntax2sexp-x86).
#
# The exporter must be run with the x86 configuration:
#   COMPCERT_CONFIG=.lake/compcert-x86/compcert.ini tools/csyntax2sexp-x86 ...
# (without it: "Cannot find compcert.ini"; with another configuration, e.g.
# aarch64, the exported program differs: type sizes/alignments are those of
# the configured target).
set -euo pipefail

here=$(cd "$(dirname "$0")" && pwd)
root=$(dirname "$here")
dest=${COMPCERT_X86:-$root/.lake/compcert-x86}
output=${CEXPORT_OUT:-$here/csyntax2sexp-x86}

built() {
  [ -f "$dest/compcert.ini" ] && [ -f "$dest/Makefile.config" ] &&
    grep -q '^ARCH=x86$' "$dest/Makefile.config" &&
    grep -q '^MODEL=64$' "$dest/Makefile.config" &&
    [ -f "$dest/extraction/Compiler.cmx" ] && [ -f "$dest/driver/Driver.cmx" ]
}

if ! built; then
  if [ -n "${COMPCERT_X86_FROM:-}" ]; then
    echo "copying $COMPCERT_X86_FROM -> $dest"
    mkdir -p "$dest"
    rsync -a "$COMPCERT_X86_FROM/" "$dest/"
  fi
fi
if ! built; then
  cat >&2 <<EOF
no built x86_64 CompCert tree at $dest.  Either
  COMPCERT_X86_FROM=<worktree>/compcert-port/.lake/compcert-x86 $0
or (full Coq build of CompCert from the committed sources)
  $here/build-x86-reference.sh
EOF
  exit 1
fi

COMPCERT="$dest" CEXPORT_OUT="$output" "$here/build-exporter.sh"

# Smoke test: export a small program with the x86 configuration.
smoke=$(mktemp -d)
trap 'rm -rf "$smoke"' EXIT
printf 'int a[3];\nint main(void) { return a[1]; }\n' > "$smoke/smoke.c"
COMPCERT_CONFIG="$dest/compcert.ini" "$output" -fall -o "$smoke/smoke.sexp" "$smoke/smoke.c"
grep -q '^(program' "$smoke/smoke.sexp" || { echo "exporter smoke test failed" >&2; exit 1; }
echo "exporter smoke test: ok"
