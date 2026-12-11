#!/bin/bash
# Copyright (c) Meta Platforms, Inc. and affiliates.
#
# Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).

# CompCert's own test suite, run through the differential harness.
#
#   tools/ccregression.sh
#
# The suite is not vendored: it is a separate repository with its own licence,
# read in place from $COMPCERT_TESTS (see tools/compcert-env.sh).
# With STRICT=1, an absent suite is a failure instead of an optional skip.
#
# Which of its tests can be run under the interpreter at all is decided by
# CompCert, not by us: `test/regression/Makefile` splits them into TESTS (run
# both compiled and interpreted), TESTS_COMP (compiled only), TESTS_DIFF
# (interpreted, processor-dependent output) and EXTRAS (compile only).  We
# parse that Makefile rather than keeping our own list, so a reclassification
# upstream is picked up automatically instead of silently drifting.
set -uo pipefail

here=$(cd "$(dirname "$0")" && pwd)
root=$(dirname "$here")
source "$here/compcert-env.sh"
export COMPCERT_CONFIG="$COMPCERT/compcert.ini"

R="$COMPCERT_TESTS/regression"
if [ ! -d "$R" ]; then
  echo "  CompCert's test suite is not available at $COMPCERT_TESTS"
  echo "  (git clone https://github.com/AbsInt/CompCert-small-tests into"
  echo "   the 'test' submodule of a CompCert checkout, or set COMPCERT_TESTS)"
  [ "${STRICT:-0}" = 1 ] && exit 1
  exit 2
fi

CCOMP="$COMPCERT/ccomp"
EXPORT="${CCREGRESSION_EXPORT:-$COMPCERT_CSYNTAX_EXPORT}"
LEAN="$root/.lake/build/bin/interp"
FLAGS=(-fall -stdlib "$COMPCERT/runtime")
manifest="$root/tests/compcert-rejected.tsv"
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT

hr() { printf '%s\n' "════════════════════════════════════════════════════════════════════════════"; }

# The interpretable tests, straight out of CompCert's own Makefile.
interpretable() {
  sed -n '/^TESTS=/,/^$/p;/^TESTS_DIFF=/,/^$/p' "$R/Makefile" \
    | sed 's/^TESTS[A-Z_]*=//' | tr -d '\\' | tr ' \t' '\n' | grep -v '^$'
}

# ---------------------------------------------------------------- front end
hr; echo "  Front end, over every regression test"; hr
acc=0; rej=0; unexpected=0
for f in "$R"/*.c; do
  b=$(basename "$f")
  if "$EXPORT" "${FLAGS[@]}" -I "$R" -o "$tmp/${b%.c}.sexp" "$f" >/dev/null 2>"$tmp/${b%.c}.err"; then
    acc=$((acc+1))
  else
    rej=$((rej+1))
    msg=$(grep -m1 -E 'error' "$tmp/${b%.c}.err" | sed 's/.*error: //' | cut -c1-64)
    entry=$(awk -F'\t' -v b="$b" '$1 == b {print $2}' "$manifest" 2>/dev/null)
    if [ -n "$entry" ]; then
      printf '  known  %-22s [%s] %s\n' "$b" "$entry" "$msg"
    else
      printf '  *** NOT IN THE MANIFEST *** %-16s %s\n' "$b" "$msg"; unexpected=$((unexpected+1))
    fi
  fi
done
echo "  $acc exported, $rej rejected ($unexpected unexpected)"

# ------------------------------------------------------------- differential
hr; echo "  Differential, over the tests CompCert marks interpretable"; hr
pass=0; fail=0; known=0; tid=0; tlines=0; tdiff=0
for t in $(interpretable); do
  f="$R/$t.c"; [ -f "$f" ] || { printf '  MISSING %s\n' "$t"; fail=$((fail+1)); continue; }
  [ -f "$tmp/$t.sexp" ] || { printf '  FAIL %-20s not exported\n' "$t"; fail=$((fail+1)); continue; }
  a=$("$CCOMP" "${FLAGS[@]}" -stdlib "$COMPCERT/runtime" -interp -quiet "$f" 2>/dev/null); ac=$?
  b=$("$LEAN" -quiet "$tmp/$t.sexp" 2>/dev/null); bc=$?
  if [ "${FAST:-0}" = 1 ]; then n=0; d=0; else
  "$CCOMP" "${FLAGS[@]}" -interp -trace "$f" >"$tmp/a.tr" 2>/dev/null
  "$LEAN" -trace "$tmp/$t.sexp" >"$tmp/b.tr" 2>/dev/null
  n=$(wc -l < "$tmp/a.tr"); d=$(diff "$tmp/a.tr" "$tmp/b.tr" | grep -c '^[<>]'); fi
  tlines=$((tlines+n)); tdiff=$((tdiff+d)); [ "$d" = 0 ] && [ "${FAST:-0}" != 1 ] && tid=$((tid+1))
  why=""
  [ "$ac" != "$bc" ] && why="exit $ac vs $bc"
  [ "$a" != "$b" ] && why="${why:+$why; }stdout differs"
  if [ "$d" != 0 ]; then
    # Known limitation: `name_of_function` compares structurally where
    # `Interp.ml` compares physically, so two syntactically identical
    # functions are confused.  Accept that *shape* of difference and nothing
    # else: every differing pair of lines must become equal after swapping one
    # identifier for another, and the swap must be the same throughout.
    swap=$(diff "$tmp/a.tr" "$tmp/b.tr" \
      | awk '/^< /{L=substr($0,3)}
             /^> /{R=substr($0,3);
                   n=split(L,x," "); m=split(R,y," ");
                   if (n!=m) {print "SHAPE"; exit}
                   for(i=1;i<=n;i++) if (x[i]!=y[i]) {
                     l=x[i]; r=y[i];
                     sub(/[^A-Za-z0-9_].*$/,"",l); sub(/[^A-Za-z0-9_].*$/,"",r);
                     print l"->"r }}' \
      | sort -u)
    nswap=$(printf '%s\n' "$swap" | grep -c .)
    if [ "$nswap" -eq 1 ] && ! printf '%s' "$swap" | grep -q SHAPE; then
      printf '  limi %-20s trace differs only by the function name %s (structural name_of_function)\n' \
        "$t" "$swap"
      known=$((known+1)); continue
    fi
    why="${why:+$why; }trace differs ($d lines)"
  fi
  if [ -z "$why" ]; then printf '  ok   %-20s exit %-4s %s trace lines\n' "$t" "$ac" "$n"; pass=$((pass+1))
  else printf '  FAIL %-20s %s\n' "$t" "$why"; fail=$((fail+1)); fi
done

hr
echo "  front end   $acc exported, $rej rejected, $unexpected unexpected"
echo "  behaviour   $pass agree, $known known limitation(s), $fail differ"
if [ "${FAST:-0}" = 1 ]; then echo "  full trace  SKIPPED (FAST=1)"
else echo "  full trace  $tid byte-identical, $tlines oracle lines, $tdiff differing"; fi
hr
[ "$unexpected" -eq 0 ] && [ "$fail" -eq 0 ]
