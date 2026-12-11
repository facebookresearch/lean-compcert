#!/bin/bash
# Copyright (c) Meta Platforms, Inc. and affiliates.
#
# Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).

# Check that every executable pass in the CompCert 3.17 x86 pipeline has an
# explicit differential-oracle disposition.  New pipeline calls make the
# extracted sequence differ from the checked-in matrix and fail this script.
#
# Where the pipeline code is: tools/mirror/pipeline-blocks.tsv (module key, start
# and stop regexes of each block, in pipeline order), the module keys resolved
# through tools/mirror/modules.tsv (tools/mirror/modules.sh).  A move or rename
# of the pipeline definitions updates those two tables and the pass names in
# column 2 of x86-pipeline-oracles.tsv, not this script.
set -euo pipefail

here=$(cd "$(dirname "$0")" && pwd)
root=$(dirname "$here")
matrix="$here/x86-pipeline-oracles.tsv"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

# The regexes are passed through the environment: awk -v would interpret
# their backslashes.
extract_block() {
  start=$2 stop=$3 awk 'BEGIN { start = ENVIRON["start"]; stop = ENVIRON["stop"] }
    $0 ~ start { active=1; found=1 } active { print } $0 ~ stop { active=0 }
    END { if (!found) exit 3 }' "$1"
}

blocks="$here/mirror/pipeline-blocks.tsv"
nblocks=0
while IFS=$'\t' read -r key start stop; do
  [[ "$key" = \#* || -z "$key" || "$key" = nested ]] && continue
  file=$("$here/mirror/modules.sh" path "$key") || {
    echo "pipeline block $key: module lookup failed (tools/mirror/modules.tsv)" >&2; exit 1; }
  extract_block "$root/$file" "$start" "$stop" || {
    echo "pipeline block $key: no line of $file matches /$start/ (tools/mirror/pipeline-blocks.tsv)" >&2
    exit 1; }
  nblocks=$((nblocks + 1))
done < "$blocks" > "$tmp/pipeline.lean"
[ "$nblocks" -gt 0 ] || { echo "no pipeline block in $blocks" >&2; exit 1; }

awk -F '\t' '!/^#/ && NF { print $2 }' "$matrix" > "$tmp/expected"

# Extract, line by line: on a `let x ← F ...`/`let x := F ...` stage, the
# passes of the matrix, and the `nested` names of pipeline-blocks.tsv, that
# occur in the arguments of F (e.g. `tailcallPass` as the input of Inlining),
# then the outer call F itself (always, so that a new
# stage missing from the matrix makes the comparison fail); on a stage of
# driver/Compiler.lean (`@@ F`/`@@@ F`, Rocq's composition operators), the first
# qualified name of the line that is not a flag (`Compopts.*`) or an oracle
# (`O.*`), always, except on `print` stages; on any other line, a pass of the
# matrix that starts the line (the final calls of each block).
nested=$(awk -F '\t' '$1 == "nested" { print $2 }' "$blocks" | tr '\n' ' ')
awk -v names="$(tr '\n' ' ' < "$tmp/expected") $nested" '
  function isname(s,   i) { return (s in known) }
  BEGIN { n = split(names, a, " "); for (i = 1; i <= n; i++) known[a[i]] = 1 }
  {
    line = $0
    if (match(line, /^[[:space:]]*@@@?[[:space:]]+/)) {
      rest = substr(line, RSTART + RLENGTH)
      if (rest ~ /^print[[:space:]]/) next
      while (match(rest, /[A-Z][A-Za-z0-9_]*\.[A-Za-z0-9_.]+/)) {
        w = substr(rest, RSTART, RLENGTH); rest = substr(rest, RSTART + RLENGTH)
        if (w !~ /^(Compopts|O)\./) { print w; break }
      }
    } else if (match(line, /^[[:space:]]*let [^ ]+[[:space:]]*(←|<-|:=)[[:space:]]*/)) {
      rest = substr(line, RSTART + RLENGTH)
      match(rest, /^[A-Za-z0-9_.]+/); outer = substr(rest, 1, RLENGTH)
      args = substr(rest, RLENGTH + 1)
      while (match(args, /[A-Za-z0-9_.]+/)) {
        w = substr(args, RSTART, RLENGTH); args = substr(args, RSTART + RLENGTH)
        if (isname(w)) print w
      }
      print outer
    } else if (match(line, /^[[:space:]]*[A-Za-z0-9_.]+/)) {
      w = substr(line, RSTART, RLENGTH); sub(/^[[:space:]]*/, "", w)
      if (isname(w)) print w
    }
  }' "$tmp/pipeline.lean" > "$tmp/actual"
if ! diff -u "$tmp/expected" "$tmp/actual"; then
  echo "x86 pipeline/oracle matrix is stale: update every added or removed pass explicitly" >&2
  exit 1
fi

covered=0
pending=0
while IFS=$'\t' read -r order pass checker coverage; do
  [[ "$order" = \#* || -z "$order" ]] && continue
  case "$coverage" in
    exact|exact-composed|exact-validated|exact-with-g)
      [ -x "$here/$checker" ] || {
        echo "$pass claims $coverage but $checker is missing or not executable" >&2
        exit 1
      }
      grep -Fq "\"\$here/$checker\"" "$here/testall.sh" || {
        echo "$pass oracle $checker is not wired into testall.sh" >&2
        exit 1
      }
      if [ "$coverage" = exact-with-g ]; then
        grep -Eq 'common=\( -fall -g ' "$here/$checker" || {
          echo "$pass must be checked only with CompCert debug mode (-g) enabled" >&2
          exit 1
        }
      fi
      covered=$((covered + 1))
      ;;
    *)
      echo "unknown coverage state '$coverage' for $pass" >&2
      exit 1
      ;;
  esac
done < "$matrix"

[ "$pending" -eq 0 ] || {
  echo "expected no pending x86 pipeline oracle, found $pending" >&2
  exit 1
}
echo "x86 pipeline oracle matrix: $covered passes covered, no pending codecs"
