#!/bin/bash
# Compare csyntax2sexp-lgpl with csyntax2sexp-x86 on arbitrary C files (black-box differential test).  Our own script (compcertlean).
#
#   tools/lgpl-exporter/compare-corpus.sh [-o "<exporter options>"] file.c ...
#
# Each file is exported by both tools with the given options (default -fall) and `-I <its directory>`.
# Prints one line per file: SAME, DIFFER (both succeed, outputs differ), BOTHFAIL (both reject it:
# same exit status), or MISMATCH (one fails, the other does not).  Exit status 0 iff no DIFFER and
# no MISMATCH line.  Both exporters must be built (tools/build-csyntax2sexp-{x86,lgpl}.sh).
set -uo pipefail

here=$(cd "$(dirname "$0")/.." && pwd)
root=$(dirname "$here")
x86=${CSYNTAX2SEXP_X86:-$here/csyntax2sexp-x86}
lgpl=${CSYNTAX2SEXP_LGPL:-$here/csyntax2sexp-lgpl}
config=${COMPCERT_CONFIG:-$root/.lake/compcert-x86/compcert.ini}
opts=-fall
if [ "${1:-}" = -o ]; then opts=$2; shift 2; fi
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
bad=0
for f in "$@"; do
  d=$(dirname "$f")
  # shellcheck disable=SC2086
  COMPCERT_CONFIG="$config" "$x86" $opts -I "$d" -o "$tmp/x.sexp" "$f" >"$tmp/x.err" 2>&1; ex=$?
  # shellcheck disable=SC2086
  "$lgpl" $opts -I "$d" -o "$tmp/l.sexp" "$f" >"$tmp/l.err" 2>&1; el=$?
  if [ $ex = 0 ] && [ $el = 0 ]; then
    if cmp -s "$tmp/x.sexp" "$tmp/l.sexp"; then echo "SAME      $f"
    else echo "DIFFER    $f"; bad=1; fi
  elif [ $ex = $el ]; then echo "BOTHFAIL  $f"
  else
    echo "MISMATCH  $f (x86 exit $ex, lgpl exit $el: $(grep -m1 error "$tmp/l.err" "$tmp/x.err" | head -1))"; bad=1
  fi
  rm -f "$tmp/x.sexp" "$tmp/l.sexp"
done
exit $bad
