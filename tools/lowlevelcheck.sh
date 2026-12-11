#!/bin/bash
# Copyright (c) Meta Platforms, Inc. and affiliates.
#
# Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).

# Compare Lean's lowering through RTL with CompCert 3.17.
# Usage: tools/lowlevelcheck.sh [tests/c tests/algo ...]
# FAST has no effect: this structural check is already fast and always runs.
set -uo pipefail

here=$(cd "$(dirname "$0")" && pwd)
root=$(dirname "$here")
source "$here/compcert-env.sh"
export COMPCERT_CONFIG="$COMPCERT/compcert.ini"

ensure_built() { (cd "$root" && lake build >/dev/null) || { echo "lake build failed"; exit 1; }; }
ensure_built

clight_export=${CLIGHT_EXPORT:-$COMPCERT_CSYNTAX_EXPORT}
pass_export=${PASS_EXPORT:-$COMPCERT_PASS_EXPORT}
[ -x "$clight_export" ] || { echo "missing $clight_export (run tools/build-exporter.sh)"; exit 1; }
[ -x "$pass_export" ] || { echo "missing $pass_export (run tools/build-pass-exporter.sh)"; exit 1; }
[ -f "$here/lowlevelcheck.lean" ] || { echo "missing $here/lowlevelcheck.lean"; exit 1; }

tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
status=0
declare -a lines=()
tot_ok=0; tot_all=0; tot_bad=0; tot_rej=0; tot_passrej=0; tot_noor=0
pass_manifest="$root/tests/lowlevel-rejected.tsv"

hr() { printf '%s\n' "════════════════════════════════════════════════════════════════════════════"; }

# run_corpus <label> <dir> <manifest> [front-end flags...]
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
  local total=0 rejected=0 passrejected=0 unexpected=0 nooracle=0
  local -a groups=()
  local f b entry msg
  for f in "$dir"/*.c; do
    [ -e "$f" ] || continue
    b=$(basename "$f" .c)
    total=$((total+1))
    if ! "$clight_export" -clight "${flags[@]}" -I "$dir" \
         -o "$out/$b.clight.sexp" "$f" >/dev/null 2>"$out/$b.clighterr"; then
      rejected=$((rejected+1))
      entry=$(awk -F'\t' -v b="$b.c" '$1 == b {print $2}' "$manifest" 2>/dev/null)
      msg=$(grep -m1 -E '(error:|syntax error)' "$out/$b.clighterr" \
        | sed 's/^[^:]*:\([0-9]*\).*error[: ]*/line \1: /;s/^ *//' | cut -c1-60)
      if [ -n "$entry" ]; then
        printf '  skip %-24s front end rejects it [%s] %s\n' "$b.c" "$entry" "$msg"
      else
        printf '  *** NOT IN THE MANIFEST *** %-16s %s\n' "$b.c" "$msg"
        unexpected=$((unexpected+1))
      fi
      continue
    fi
    if ! "$pass_export" -csharpminor "${flags[@]}" -I "$dir" \
         -o "$out/$b.csharpminor.sexp" "$f" >/dev/null 2>"$out/$b.cshmerr"; then
      entry=$(awk -F'\t' -v f="$label/$b.c" '$1 == f && $2 == "cshmgen" {print $3}' \
        "$pass_manifest" 2>/dev/null)
      msg=$(grep -m1 -E '(error:|Error:)' "$out/$b.cshmerr" | cut -c1-100)
      if [ -n "$entry" ] && grep -Fq "$entry" "$out/$b.cshmerr"; then
        passrejected=$((passrejected+1))
        printf '  skip %-24s Cshmgen rejects it [%s]\n' "$b.c" "$entry"
      else
        nooracle=$((nooracle+1))
        printf '  *** NO CSHARPMINOR ORACLE *** %-12s %s\n' "$b.c" "$msg"
      fi
      continue
    fi
    if ! "$pass_export" -cminor "${flags[@]}" -I "$dir" \
         -o "$out/$b.cminor.sexp" "$f" >/dev/null 2>"$out/$b.cminerr"; then
      entry=$(awk -F'\t' -v f="$label/$b.c" '$1 == f && $2 == "cminorgen" {print $3}' \
        "$pass_manifest" 2>/dev/null)
      msg=$(grep -m1 -E '(error:|Error:)' "$out/$b.cminerr" | cut -c1-100)
      if [ -n "$entry" ] && grep -Fq "$entry" "$out/$b.cminerr"; then
        passrejected=$((passrejected+1))
        printf '  skip %-24s Cminorgen rejects it [%s]\n' "$b.c" "$entry"
      else
        nooracle=$((nooracle+1))
        printf '  *** NO CMINOR ORACLE *** %-17s %s\n' "$b.c" "$msg"
      fi
      continue
    fi
    if ! "$pass_export" -cminorsel "${flags[@]}" -I "$dir" \
         -o "$out/$b.cminorsel.sexp" "$f" >/dev/null 2>"$out/$b.selerr"; then
      entry=$(awk -F'\t' -v f="$label/$b.c" '$1 == f && $2 == "selection" {print $3}' \
        "$pass_manifest" 2>/dev/null)
      msg=$(grep -m1 -E '(error:|Error:)' "$out/$b.selerr" | cut -c1-100)
      if [ -n "$entry" ] && grep -Fq "$entry" "$out/$b.selerr"; then
        passrejected=$((passrejected+1))
        printf '  skip %-24s Selection rejects it [%s]\n' "$b.c" "$entry"
      else
        nooracle=$((nooracle+1))
        printf '  *** NO CMINORSEL ORACLE *** %-14s %s\n' "$b.c" "$msg"
      fi
      continue
    fi
    if ! "$pass_export" -rtl "${flags[@]}" -I "$dir" \
         -o "$out/$b.rtl.sexp" "$f" >/dev/null 2>"$out/$b.rtlerr"; then
      entry=$(awk -F'\t' -v f="$label/$b.c" '$1 == f && $2 == "rtlgen" {print $3}' \
        "$pass_manifest" 2>/dev/null)
      msg=$(grep -m1 -E '(error:|Error:)' "$out/$b.rtlerr" | cut -c1-100)
      if [ -n "$entry" ] && grep -Fq "$entry" "$out/$b.rtlerr"; then
        passrejected=$((passrejected+1))
        printf '  skip %-24s RTLgen rejects it [%s]\n' "$b.c" "$entry"
      else
        nooracle=$((nooracle+1))
        printf '  *** NO RTL ORACLE *** %-20s %s\n' "$b.c" "$msg"
      fi
      continue
    fi
    if ! test -s "$out/$b.clight.sexp" || ! test -s "$out/$b.csharpminor.sexp" || \
       ! test -s "$out/$b.cminor.sexp" || ! test -s "$out/$b.cminorsel.sexp" || \
       ! test -s "$out/$b.rtl.sexp"; then
      printf '  *** EMPTY ORACLE OUTPUT *** %s.c\n' "$b"
      nooracle=$((nooracle+1))
      continue
    fi
    groups+=("$out/$b.clight.sexp" "$out/$b.csharpminor.sexp" "$out/$b.cminor.sexp" \
      "$out/$b.cminorsel.sexp" "$out/$b.rtl.sexp")
  done

  local ok=0 bad=0 res rc=0
  if [ ${#groups[@]} -gt 0 ]; then
    res=$(cd "$root" && lake env lean --run tools/lowlevelcheck.lean "${groups[@]}" 2>&1); rc=$?
    printf '%s\n' "$res" | grep -v '^ok  ' | grep -v '^----$' \
      | grep -v 'complete Clight→Csharpminor→Cminor→CminorSel→RTL comparisons'
    ok=$(printf '%s\n' "$res" | sed -n \
      's/^\([0-9]*\) complete Clight→Csharpminor→Cminor→CminorSel→RTL comparisons.*/\1/p')
    bad=$(printf '%s\n' "$res" | sed -n \
      's/.*comparisons, \([0-9]*\) failed$/\1/p')
    ok=${ok:-0}; bad=${bad:-0}
  fi
  local expected_pass_rejections
  expected_pass_rejections=$(awk -F'\t' -v prefix="$label/" \
    'index($1, prefix) == 1 && $1 !~ /^#/ {n++} END {print n+0}' "$pass_manifest" 2>/dev/null)
  if [ "$passrejected" -ne "${expected_pass_rejections:-0}" ]; then
    printf '  *** PASS REJECTION MANIFEST MISMATCH: expected %d, observed %d ***\n' \
      "${expected_pass_rejections:-0}" "$passrejected"
    unexpected=$((unexpected+1))
  fi
  printf '  %s: %d/%d identical through RTL, %d differ, %d front-end rejected, %d pass-rejected, %d without an oracle\n' \
    "$dir" "$ok" "$total" "$bad" "$rejected" "$passrejected" "$nooracle"
  lines+=("$(printf '  %-18s %s identical, %s differ, %s front rejects, %s pass rejects, %s no oracle' \
    "$label" "$ok" "$bad" "$rejected" "$passrejected" "$nooracle")")
  tot_ok=$((tot_ok+ok)); tot_all=$((tot_all+total)); tot_bad=$((tot_bad+bad))
  tot_rej=$((tot_rej+rejected)); tot_noor=$((tot_noor+nooracle))
  tot_passrej=$((tot_passrej+passrejected))
  { [ "$rc" -eq 0 ] && [ "$bad" -eq 0 ] && [ "$unexpected" -eq 0 ] && [ "$nooracle" -eq 0 ]; } || status=1
}

only=("$@")
selected() {
  [ ${#only[@]} -eq 0 ] && return 0
  local item; for item in "${only[@]}"; do [ "$item" = "$1" ] && return 0; done
  return 1
}

hr; echo "  Low-level AST check: Clight → Csharpminor → Cminor → CminorSel → RTL vs CompCert"; hr

selected tests/lowlevel && run_corpus "tests/lowlevel" "$root/tests/lowlevel" \
  "$root/tests/lowlevel/frontend-rejected.tsv" -fall
selected tests/c && run_corpus "tests/c" "$root/tests/c" \
  "$root/tests/c/frontend-rejected.tsv" -fall
selected tests/algo && run_corpus "tests/algo" "$root/tests/algo" \
  "$root/tests/algo/frontend-rejected.tsv" -fall
selected tests/divergent && run_corpus "tests/divergent" "$root/tests/divergent" \
  "$root/tests/divergent/frontend-rejected.tsv" -fall
selected tests/clight && run_corpus "tests/clight" "$root/tests/clight" \
  "$root/tests/clight/frontend-rejected.tsv" -fall
selected compcert-regression && run_corpus "cc/regression" "$COMPCERT_TESTS/regression" \
  "$root/tests/compcert-rejected.tsv" -fall -stdlib "$COMPCERT/runtime"
selected compcert-c && run_corpus "cc/c" "$COMPCERT_TESTS/c" \
  "$root/tests/compcert-c-rejected.tsv" -fall -stdlib "$COMPCERT/runtime"

hr
printf '%s\n' "${lines[@]}"
hr
printf '  TOTAL %d of %d identical through RTL, %d differ, %d front-end rejections, %d pass rejections, %d without an oracle\n' \
  "$tot_ok" "$tot_all" "$tot_bad" "$tot_rej" "$tot_passrej" "$tot_noor"
hr
if [ "$status" -eq 0 ]; then echo "  every accepted program is structurally identical through RTL"
else echo "  LOW-LEVEL AST CHECK FAILED"; fi
hr
exit "$status"
