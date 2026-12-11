#!/bin/bash
# Copyright (c) Meta Platforms, Inc. and affiliates.
#
# Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).

# Per-module elaboration time of the mirror files, with the caps of CONVENTIONS §8
# (soft 120 s: target; hard 300 s: the file must be split, "Big files").
#
#   tools/mirror/compile-times.sh [options] [FILE.lean...]
#     --changed BASE   the mirror files changed since commit BASE (git diff BASE, plus untracked)
#     --all            every file under the mirror directories CompCert/{lib,common,cfrontend,
#                      backend,x86,x86_64,driver}/ (sub-modules included)
#     -p N             files measured in parallel (default 4)
#     --threads N      LEAN_NUM_THREADS of each measured Lean process (default 1: the cap is
#                      stated at -j1, i.e. one module, one thread)
#     --soft S --hard H   caps in seconds (default 120 and 300)
#     -o FILE          write the TSV report there (default: stdout only)
# Without a selection option, FILE arguments are measured; with none at all, --all.
#
# Each file is elaborated by `lake env lean FILE` (no .olean written) after one `lake build` of
# everything the selected files import (tools/lake-build-imports.sh), timed with /usr/bin/time.
# Report (TSV): file, seconds (wall), peak MB, verdict (ok | soft | HARD | error).
# Exit 1 if a file exceeds the hard cap or fails to elaborate; soft-cap excesses are reported only.
set -uo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../.." && pwd)
dirs="lib common cfrontend backend x86 x86_64 driver"
par=4 threads=1 soft=120 hard=300 out="" mode="" base=""
files=()
while [ $# -gt 0 ]; do
  case "$1" in
    --changed) mode=changed; base=$2; shift 2 ;;
    --all) mode=all; shift ;;
    -p) par=$2; shift 2 ;;
    --threads) threads=$2; shift 2 ;;
    --soft) soft=$2; shift 2 ;;
    --hard) hard=$2; shift 2 ;;
    -o) out=$2; shift 2 ;;
    -*) echo "unknown option $1" >&2; exit 2 ;;
    *) files+=("$1"); shift ;;
  esac
done
cd "$root" || exit 1
[ -z "$mode" ] && [ ${#files[@]} -eq 0 ] && mode=all
mirror_paths=(); for d in $dirs; do mirror_paths+=("CompCert/$d"); done
case "$mode" in
  all) mapfile -t files < <(find "${mirror_paths[@]}" -name '*.lean' 2>/dev/null | sort) ;;
  changed)
    mapfile -t files < <( { git diff --name-only --diff-filter=AMR "$base" -- "${mirror_paths[@]}" |
        sed "s|^$(git rev-parse --show-prefix)||"
      git ls-files --others --exclude-standard -- "${mirror_paths[@]}"; } | grep '\.lean$' | sort -u) ;;
esac
tmp=$(mktemp -d "${TMPDIR:-/tmp}/compile-times.XXXXXX")
trap 'rm -rf "$tmp"' EXIT
report=$tmp/report.tsv
printf 'file\tseconds\tpeak_mb\tverdict\n' > "$report"
if [ ${#files[@]} -eq 0 ]; then
  echo "compile-times: no mirror file selected (${mode:-files}); nothing to measure"
  [ -n "$out" ] && cp "$report" "$out"
  exit 0
fi
"$root/tools/lake-build-imports.sh" "${files[@]}" || { echo "compile-times: building the imports failed"; exit 1; }

one() {
  local f=$1 t
  t=$tmp/$(printf '%s' "$f" | tr '/' '_')
  if LEAN_NUM_THREADS=$threads /usr/bin/time -f '%e %M' -o "$t.time" lake env lean "$f" > "$t.log" 2>&1; then
    read -r sec kb < "$t.time"
    awk -v f="$f" -v s="$sec" -v k="$kb" -v soft="$soft" -v hard="$hard" 'BEGIN {
      v = (s > hard) ? "HARD" : (s > soft) ? "soft" : "ok"; printf "%s\t%.1f\t%d\t%s\n", f, s, k / 1024, v }'
  else
    read -r sec kb < <(tail -1 "$t.time")
    printf '%s\t%s\t-\terror\n' "$f" "${sec:-?}"
    sed -n '1,20p' "$t.log" >&2
  fi
}
export -f one; export tmp threads soft hard
printf '%s\n' "${files[@]}" | xargs -P "$par" -I{} bash -c 'one "$1"' _ {} | sort >> "$report"
column -t -s $'\t' "$report"
[ -n "$out" ] && cp "$report" "$out"
nh=$(awk -F '\t' 'NR > 1 && ($4 == "HARD" || $4 == "error")' "$report" | wc -l)
ns=$(awk -F '\t' 'NR > 1 && $4 == "soft"' "$report" | wc -l)
echo "compile-times: ${#files[@]} files, threads $threads; $ns above the soft cap ($soft s), $nh above the hard cap ($hard s) or failing"
[ "$nh" -eq 0 ]
