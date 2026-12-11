#!/bin/bash
# Copyright (c) Meta Platforms, Inc. and affiliates.
#
# Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).

# Front-end acceptance report for a corpus of C files.
#
#   tools/frontend-check.sh <dir> [manifest.tsv]
#
# The set of C that `csyntax2sexp` accepts *is* the set of C this toolchain can
# reason about, so a rejection is never a detail to be skipped over: it is a
# hole in the front end, and it must be visible, categorised, and stable.
#
# This script therefore
#   * prints every rejection in full, loudly, with the offending source line;
#   * checks each one against a checked-in manifest of KNOWN rejections;
#   * fails if a file is rejected that the manifest does not know about;
#   * fails if a file in the manifest now exports fine (a stale manifest hides
#     regressions just as well as a missing one);
#   * summarises the warnings the front end emitted on the files it accepted,
#     because those flag constructs it silently reinterprets (an implicitly
#     declared function, for instance, becomes an external returning `int`).
#
# Manifest format: one line per known rejection,
#
#     <basename.c> <TAB> <category> <TAB> <substring expected in the message>
#
# Categories:
#   not-standard-c      the source is not valid C99/C11; other compilers accept
#                       it as a leniency.  Not a CompCert shortcoming.
#   gnu-extension       a specific GNU extension CompCert does not implement.
#   platform-header     depends on a declaration CompCert's header set does not
#                       provide on this configuration.
#   compcert-limitation valid standard C that CompCert deliberately rejects.
#                       These are the ones that constrain the toolchain.
set -uo pipefail

here=$(cd "$(dirname "$0")" && pwd)
source "$here/compcert-env.sh"
export COMPCERT_CONFIG="$COMPCERT/compcert.ini"

EXPORT="${FRONTEND_EXPORT:-$COMPCERT_CSYNTAX_EXPORT}"
[ -x "$EXPORT" ] || { echo "missing $EXPORT (run tools/build-exporter.sh)"; exit 1; }

dir="${1:?usage: frontend-check.sh <dir> [manifest.tsv]}"
manifest="${2:-$dir/frontend-rejected.tsv}"
if [ -n "${FRONTEND_OUT:-}" ]; then outdir=$FRONTEND_OUT
else outdir=$(mktemp -d "${TMPDIR:-/tmp}/frontend-check.XXXXXX"); trap 'rm -rf "$outdir"' EXIT; fi
mkdir -p "$outdir"

hr() { printf '%s\n' "════════════════════════════════════════════════════════════════════════════"; }

accepted=0
declare -a rejected=() unexpected=() warned=()

for f in "$dir"/*.c; do
  b=$(basename "$f")
  if "$EXPORT" -fall -I "$dir" -o "$outdir/${b%.c}.sexp" "$f" >/dev/null 2>"$outdir/${b%.c}.err"; then
    accepted=$((accepted+1))
    grep -q 'warning:' "$outdir/${b%.c}.err" && warned+=("$b")
  else
    rejected+=("$b")
  fi
done

if [ ${#rejected[@]} -gt 0 ]; then
  hr
  echo "  FRONT-END REJECTED ${#rejected[@]} OF $((accepted + ${#rejected[@]})) FILES IN $dir"
  echo "  These are the C constructs this toolchain cannot see at all."
  hr
  for b in "${rejected[@]}"; do
    err="$outdir/${b%.c}.err"
    msg=$(grep -m1 -E '(error:|syntax error)' "$err" | sed 's/^[^:]*:\([0-9]*\).*error[: ]*/line \1: /;s/^ *//')
    line=$(grep -m1 -oE ':[0-9]+' "$err" | head -1 | tr -d ':')

    # is it known?
    entry=""
    [ -f "$manifest" ] && entry=$(awk -F'\t' -v b="$b" '$1 == b {print; exit}' "$manifest")
    if [ -n "$entry" ]; then
      cat=$(printf '%s' "$entry" | cut -f2)
      want=$(printf '%s' "$entry" | cut -f3)
      if grep -qF -- "$want" "$err"; then
        status="KNOWN [$cat]"
      else
        status="KNOWN [$cat] BUT THE MESSAGE CHANGED (expected to contain: $want)"
        unexpected+=("$b")
      fi
    else
      status="*** NOT IN THE MANIFEST ***"
      unexpected+=("$b")
    fi

    echo
    echo "── $b   $status"
    sed 's/^/   | /' "$err" | head -8
    if [ -n "$line" ] && [ "$line" -gt 0 ] 2>/dev/null; then
      echo "   source $dir/$b:$line:"
      awk -v n="$line" 'NR>=n-1 && NR<=n+1 {printf "   %5d  %s\n", NR, $0}' "$dir/$b"
    fi
  done
  echo
fi

# manifest entries that no longer reproduce
stale=()
if [ -f "$manifest" ]; then
  while IFS=$'\t' read -r b _cat _want; do
    case "$b" in ''|'#'*) continue;; esac
    found=0
    for r in ${rejected[@]+"${rejected[@]}"}; do [ "$r" = "$b" ] && found=1; done
    [ $found -eq 0 ] && stale+=("$b")
  done < "$manifest"
fi
if [ ${#stale[@]} -gt 0 ]; then
  hr
  echo "  STALE MANIFEST: these are listed as rejected but the front end now accepts them"
  printf '   %s\n' "${stale[@]}"
  hr
fi

if [ ${#warned[@]} -gt 0 ]; then
  echo "── front-end warnings on ${#warned[@]} accepted file(s); constructs silently reinterpreted:"
  cat "$outdir"/*.err 2>/dev/null \
    | grep -oE 'warning: [^[]*' \
    | sed 's/'"'"'[^'"'"']*'"'"'/'"'"'…'"'"'/g' \
    | sort | uniq -c | sort -rn | sed 's/^/   /' | head -12
  echo
fi

hr
echo "  $dir: $accepted accepted, ${#rejected[@]} rejected"
if [ ${#unexpected[@]} -gt 0 ] || [ ${#stale[@]} -gt 0 ]; then
  echo "  FRONT-END CHECK FAILED: ${#unexpected[@]} unexpected rejection(s), ${#stale[@]} stale manifest entr(y/ies)"
  hr
  exit 1
fi
echo "  every rejection is a known, categorised one"
hr
exit 0
