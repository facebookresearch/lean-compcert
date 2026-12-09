#!/bin/bash
# Coverage test over the Infer/Pulse C corpus (tests/pulse).
#
# Those files are *analysis* tests: only one of the 58 has a `main`, so they
# cannot be executed.  What they do exercise, and exercise hard, is the breadth
# of real C accepted by the front end -- enums, compound literals, initialiser
# lists, varargs, function pointers, `offsetof`, unions, nested types.  So the
# check here is a round trip:
#
#     foo.c --csyntax2sexp--> foo.sexp --parse--> Sexp --decode--> AST
#                                       --encode--> Sexp' , require Sexp = Sexp'
#
# A decoder that silently drops or normalises a field fails this.
set -uo pipefail

here=$(cd "$(dirname "$0")" && pwd)
root=$(dirname "$here")
source "$here/compcert-env.sh"
export COMPCERT_CONFIG="$COMPCERT/compcert.ini"

# `lake env lean --run` uses whatever .olean files happen to be on disk: it does
# not build.  Neither does `lake build interp`, whose dependency closure is
# Main.lean's and excludes the front-end passes.  Without this the harness
# silently tests stale code -- a deliberately broken `make_cast` went on
# reporting 275/285 until the library was rebuilt.
ensure_built() { (cd "$root" && lake build >/dev/null) || { echo "lake build failed"; exit 1; }; }
ensure_built

EXPORT="${PULSE_EXPORT:-$COMPCERT_CSYNTAX_EXPORT}"
[ -x "$EXPORT" ] || { echo "missing $EXPORT (run tools/build-exporter.sh)"; exit 1; }

srcdir="${1:-$root/tests/pulse}"
out=$(mktemp -d); trap 'rm -rf "$out"' EXIT

# Step 1: the front-end acceptance report.  Every rejection is printed in full
# and checked against the corpus's manifest of known rejections; an unexpected
# one fails the run outright, because the set of C the front end accepts is the
# set of C this toolchain can reason about.
FRONTEND_OUT="$out" "$here/frontend-check.sh" "$srcdir" || exit 1

# Step 2: the round trip, over everything the front end accepted.
shopt -s nullglob
sexps=("$out"/*.sexp)
shopt -u nullglob
[ ${#sexps[@]} -gt 0 ] || { echo "nothing was exported"; exit 1; }

cd "$root"
lake env lean --run tools/roundtrip.lean "${sexps[@]}" | tail -3
