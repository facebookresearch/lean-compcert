#!/bin/bash
# Copyright (c) Meta Platforms, Inc. and affiliates.
#
# Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).

# Compare our CompCert C -> Clight front end with the reference one, by AST.
#
#   tools/clightcheck.sh              every corpus
#   tools/clightcheck.sh <dir> ...    only those directories
#
# For every C file the front end accepts:
#
#   foo.c --csyntax2sexp---------> foo.sexp         CompCert C
#   foo.c --csyntax2sexp -clight-> foo.clight.sexp  the reference Clight
#
# where `-clight` runs `SimplExpr.transl_program` then
# `SimplLocals.transf_program`, exactly the pipeline of `export/ExportDriver.ml`
# minus `-normalize` (which `clightgen` does not run by default either).  We
# then run *our* SimplExpr and SimplLocals on foo.sexp and require the result
# to be structurally equal to foo.clight.sexp.
#
# The check needs neither a `main` nor execution, so it applies to every file
# the front end accepts, not just the runnable ones.
#
# Front-end rejections follow tools/frontend-check.sh conventions: each one is
# checked against the corpus's manifest of known rejections, and an unexpected
# rejection fails the run.  Anything skipped for another reason is logged with
# the reason, and also fails the run unless it is a known rejection.  Set
# STRICT=1 to make a selected, unavailable corpus an error as well.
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

EXPORT="${CLIGHT_EXPORT:-$COMPCERT_CSYNTAX_EXPORT}"
[ -x "$EXPORT" ] || { echo "missing $EXPORT (run tools/build-exporter.sh)"; exit 1; }

tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
status=0
declare -a lines=()
tot_ok=0; tot_all=0; tot_bad=0; tot_rej=0; tot_noor=0

hr() { printf '%s\n' "════════════════════════════════════════════════════════════════════════════"; }

# run_corpus <label> <dir> <manifest> [extra csyntax2sexp flags...]
run_corpus() {
  local label="$1" dir="$2" manifest="$3"; shift 3
  local flags=("$@")
  if [ ! -d "$dir" ]; then
    printf '  %-18s SKIPPED (%s is not available)\n' "$label" "$dir"
    lines+=("$(printf '  %-18s skipped (corpus not available)' "$label")")
    [ "${STRICT:-0}" = 1 ] && status=1
    return
  fi
  local out="$tmp/$label"; mkdir -p "$out"
  local total=0 rejected=0 unexpected=0 nooracle=0
  local -a pairs=()
  local f b
  for f in "$dir"/*.c; do
    [ -e "$f" ] || continue
    b=$(basename "$f" .c)
    total=$((total+1))
    if ! "$EXPORT" "${flags[@]}" -I "$dir" -o "$out/$b.sexp" "$f" \
           >/dev/null 2>"$out/$b.err"; then
      rejected=$((rejected+1))
      local entry msg
      entry=$(awk -F'\t' -v b="$b.c" '$1 == b {print $2}' "$manifest" 2>/dev/null)
      msg=$(grep -m1 -E '(error:|syntax error)' "$out/$b.err" \
              | sed 's/^[^:]*:\([0-9]*\).*error[: ]*/line \1: /;s/^ *//' | cut -c1-60)
      if [ -n "$entry" ]; then
        printf '  skip %-24s front end rejects it [%s] %s\n' "$b.c" "$entry" "$msg"
      else
        printf '  *** NOT IN THE MANIFEST *** %-16s %s\n' "$b.c" "$msg"
        unexpected=$((unexpected+1))
      fi
      continue
    fi
    if ! "$EXPORT" -clight "${flags[@]}" -I "$dir" -o "$out/$b.clight.sexp" "$f" \
           >/dev/null 2>"$out/$b.clighterr"; then
      # The reference front end accepted the file but its own SimplExpr /
      # SimplLocals refused it.  There is no oracle, so there is nothing to
      # compare against -- and that is a finding, not a detail.
      nooracle=$((nooracle+1))
      printf '  *** NO ORACLE *** %-22s %s\n' "$b.c" \
        "$(grep -m1 . "$out/$b.clighterr" | cut -c1-70)"
      continue
    fi
    pairs+=("$out/$b.sexp" "$out/$b.clight.sexp")
  done

  local ok=0 bad=0 res
  if [ ${#pairs[@]} -gt 0 ]; then
    res=$(cd "$root" && lake env lean --run tools/clightcheck.lean "${pairs[@]}" 2>&1)
    printf '%s\n' "$res" | grep -v '^ok  ' | grep -v '^----$' | grep -v 'identical to the oracle'
    ok=$(printf '%s\n' "$res" | sed -n 's/^\([0-9]*\) identical to the oracle.*/\1/p')
    bad=$(printf '%s\n' "$res" | sed -n 's/.*Clight, \([0-9]*\) failed$/\1/p')
    ok=${ok:-0}; bad=${bad:-0}
  fi
  printf '  %s: %d/%d identical, %d differ, %d rejected by the front end, %d without an oracle\n' \
    "$dir" "$ok" "$total" "$bad" "$rejected" "$nooracle"
  lines+=("$(printf '  %-18s %s identical, %s differ, %s rejected, %s no oracle' \
    "$label" "$ok" "$bad" "$rejected" "$nooracle")")
  tot_ok=$((tot_ok+ok)); tot_all=$((tot_all+total)); tot_bad=$((tot_bad+bad))
  tot_rej=$((tot_rej+rejected)); tot_noor=$((tot_noor+nooracle))
  { [ "$bad" -eq 0 ] && [ "$unexpected" -eq 0 ] && [ "$nooracle" -eq 0 ]; } || status=1
}

only=("$@")
selected() {
  [ ${#only[@]} -eq 0 ] && return 0
  local x; for x in "${only[@]}"; do [ "$x" = "$1" ] && return 0; done; return 1
}

hr; echo "  Clight AST check: our SimplExpr + SimplLocals vs the reference"; hr

selected tests/c        && run_corpus "tests/c"        "$root/tests/c" \
  "$root/tests/c/frontend-rejected.tsv" -fall
selected tests/algo     && run_corpus "tests/algo"     "$root/tests/algo" \
  "$root/tests/algo/frontend-rejected.tsv" -fall
selected tests/divergent && run_corpus "tests/divergent" "$root/tests/divergent" \
  "$root/tests/divergent/frontend-rejected.tsv" -fall
selected tests/clight   && run_corpus "tests/clight"   "$root/tests/clight" \
  "$root/tests/clight/frontend-rejected.tsv" -fall
selected compcert-regression && run_corpus "cc/regression" \
  "$COMPCERT_TESTS/regression" "$root/tests/compcert-rejected.tsv" \
  -fall -stdlib "$COMPCERT/runtime"
selected compcert-c && run_corpus "cc/c" \
  "$COMPCERT_TESTS/c" "$root/tests/compcert-c-rejected.tsv" \
  -fall -stdlib "$COMPCERT/runtime"

hr
printf '%s\n' "${lines[@]}"
hr
# one machine-readable line, for tools/testall.sh
printf '  TOTAL %d of %d identical, %d differ, %d front-end rejections, %d without an oracle\n' \
  "$tot_ok" "$tot_all" "$tot_bad" "$tot_rej" "$tot_noor"
hr
if [ $status -eq 0 ]; then echo "  every program's Clight is structurally identical to the reference"
else echo "  CLIGHT CHECK FAILED"; fi
hr
exit $status
