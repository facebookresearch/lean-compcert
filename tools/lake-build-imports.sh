#!/bin/bash
# Copyright (c) Meta Platforms, Inc. and affiliates.
#
# Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).

# Build what a Lean checker imports, before `lake env lean --run` loads it.
#
#   tools/lake-build-imports.sh FILE.lean... [MODULE...]
#
# `lake env lean --run tools/X.lean` resolves the imports of X.lean through the .olean files on
# disk and builds nothing: without a build first, a checker silently runs stale code (sources
# changed since the last build) or, after a module move, an .olean whose source is gone.  This
# script reads the `import` lines of each FILE.lean (relative to the port root or absolute), keeps
# the modules of this package (those whose source file exists under the port root: toolchain
# modules such as Lean or Std are skipped), adds the MODULE arguments, and runs one `lake build`.
# The module list is thus taken from the checker itself, never hard-coded in the shell scripts,
# so a module move only has to update the checker's imports.  Fails closed (exit 1, last lines of
# the build log on stderr) when lake fails or a FILE is missing.
set -uo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(dirname "$here")
mods=()
for a in "$@"; do
  case "$a" in
    *.lean)
      f=$a; [ -f "$f" ] || f=$root/$a
      [ -f "$f" ] || { echo "lake-build-imports: no file $a" >&2; exit 1; }
      while read -r m; do
        [ -f "$root/${m//.//}.lean" ] && mods+=("$m")
      done < <(sed -n -E 's/^[[:space:]]*((public|private|meta)[[:space:]]+)*import[[:space:]]+(runtime[[:space:]]+)?([A-Za-z_][A-Za-z0-9_.]*).*/\4/p' "$f")
      ;;
    *) mods+=("$a") ;;
  esac
done
[ ${#mods[@]} -gt 0 ] || exit 0
log=$(mktemp "${TMPDIR:-/tmp}/lake-build-imports.XXXXXX")
trap 'rm -f "$log"' EXIT
if ! (cd "$root" && lake build "${mods[@]}") > "$log" 2>&1; then
  echo "lake-build-imports: lake build failed for: ${mods[*]}" >&2
  tail -40 "$log" >&2
  exit 1
fi
