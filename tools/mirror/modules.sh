#!/bin/bash
# Copyright (c) Meta Platforms, Inc. and affiliates.
#
# Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).

# Lookup in tools/mirror/modules.tsv (logical key -> Lean module), so that scripts never hard-code
# a module name or a source path.
#
#   tools/mirror/modules.sh module KEY    the module(s) of KEY, one per line (patterns excluded)
#   tools/mirror/modules.sh path KEY      their source files, relative to the port root
#   tools/mirror/modules.sh pattern KEY   every module of KEY, `.*` prefix patterns included
#   tools/mirror/modules.sh check         check every row (exit 1 if one is stale)
#
# `module` and `path` resolve each row and fail closed (exit 1, reason on stderr) unless the file
# exists and matches the row's must-contain regex.  When the file is gone or no longer contains
# the regex (a track moved the declaration), the port is searched for files that match it: with
# exactly one candidate, that file is used (warning on stderr: update the row); otherwise the
# lookup fails and lists the candidates.  `check` accepts no such fallback: every row must be
# exact (part of the gate bundle, so the table is updated with the moves).
set -uo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../.." && pwd)
table=${MODULES_TSV:-$here/modules.tsv}
cmd=${1:?usage: modules.sh module|path|pattern KEY | check}

mod2path() { printf '%s.lean' "${1//.//}"; }
path2mod() { local p=${1%.lean}; printf '%s' "${p//\//.}"; }

# resolve MODULE REGEX STRICT -> prints the resolved module; 1 on failure
resolve() {
  local m=$1 re=$2 strict=$3 f cands n
  f=$(mod2path "$m")
  if [ -f "$root/$f" ] && { [ -z "$re" ] || grep -Eq -- "$re" "$root/$f"; }; then
    printf '%s\n' "$m"; return 0
  fi
  if [ -f "$root/$f" ]; then echo "modules.tsv: $f does not match /$re/" >&2
  else echo "modules.tsv: no file $f for module $m" >&2; fi
  [ -n "$re" ] || return 1
  cands=$(cd "$root" && grep -rlE --include='*.lean' -- "$re" CompCert 2>/dev/null | sort)
  n=$(printf '%s' "$cands" | grep -c . || true)
  if [ "$strict" = 0 ] && [ "$n" -eq 1 ]; then
    echo "modules.tsv: using $cands, the only file matching /$re/ (update the row of $m)" >&2
    path2mod "$cands"; echo; return 0
  fi
  [ "$n" -gt 0 ] && { echo "modules.tsv: files matching /$re/:" >&2; printf '  %s\n' $cands >&2; }
  return 1
}

rows() {  # rows KEY -> "module<TAB>regex" lines
  awk -F '\t' -v k="$1" '!/^#/ && $1 == k { print $2 "\t" $3 }' "$table"
}

case "$cmd" in
  module|path|pattern)
    key=${2:?key}
    out=$(rows "$key")
    [ -n "$out" ] || { echo "modules.tsv: unknown key $key" >&2; exit 1; }
    st=0
    while IFS=$'\t' read -r m re; do
      if [[ "$m" == *.\* ]]; then
        [ "$cmd" = pattern ] && printf '%s\n' "$m"
        continue
      fi
      r=$(resolve "$m" "$re" 0) || { st=1; continue; }
      case "$cmd" in
        path) mod2path "$r"; echo ;;
        *) printf '%s\n' "$r" ;;
      esac
    done <<< "$out"
    exit $st ;;
  check)
    st=0; n=0
    while IFS=$'\t' read -r k m re; do
      n=$((n + 1))
      if [[ "$m" == *.\* ]]; then
        d=$(mod2path "${m%.\*}"); d=${d%.lean}
        [ -d "$root/$d" ] || echo "modules.tsv: note: pattern $m matches no directory (key $k)" >&2
        continue
      fi
      resolve "$m" "$re" 1 >/dev/null || { echo "modules.tsv: stale row: $k $m" >&2; st=1; }
    done < <(awk -F '\t' '!/^#/ && NF >= 2' "$table")
    [ $st -eq 0 ] && echo "modules.tsv: $n rows ok" || echo "modules.tsv: STALE rows (see above)"
    exit $st ;;
  *) echo "unknown command $cmd" >&2; exit 2 ;;
esac
