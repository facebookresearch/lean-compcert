#!/bin/bash
# Self-test of the link gate of csyntax2sexp-lgpl (lgpl_provenance.py check).  Our own script
# (compcertlean).  Run after tools/build-csyntax2sexp-lgpl.sh (it reuses the build directory):
#
#   tools/lgpl-exporter/gate_selftest.sh
#
# The real build must pass; each planted fault must fail: an NC CompCert file under its own name
# (driver/Clflags.ml as the origin of Clflags.ml), an extra unit of the full-compiler extraction of a
# built tree (extracted:extraction/Initializers.ml), an extra unit from CompCert's debug/ directory, a
# modified copy of an archive file, a modified copy of an extracted file, a unit without origin, a
# non-exporter file claimed as ours, an LGPL-only extraction that compiled an NC .v
# (cfrontend/Initializers.v in its PROVENANCE), one whose driver is not ours, one that compiled a
# modified LGPL .v, an extracted unit containing `AXIOM TO BE REALIZED`; and the build's extraction
# command fails on a driver with two axioms to realize.
set -euo pipefail

here=$(cd "$(dirname "$0")" && pwd)
tools=$(dirname "$here")
root=$(dirname "$tools")
repo=$(dirname "$root")
source "$tools/compcert-env.sh"
bdir=${LGPL_BUILD_DIR:-$root/.lake/lgpl-exporter-build}
[ -f "$bdir/obj/MANIFEST" ] && [ -f "$bdir/compiled.txt" ] && [ -f "$bdir/link-gate.txt" ] ||
  { echo "run tools/build-csyntax2sexp-lgpl.sh first" >&2; exit 2; }
xdir=$(sed -n 's/^LGPL-only extraction: \([^ ]*\) (.*/\1/p' "$bdir/xdir.txt")
[ -f "$xdir/PROVENANCE" ] || { echo "no LGPL-only extraction recorded in $bdir/xdir.txt" >&2; exit 2; }

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
fails=0
run() {  # name expected(pass|fail) objdir [xdir]
  local name=$1 expect=$2 o=$3 x=${4:-$xdir} got
  if python3 -I "$here/lgpl_provenance.py" check --tar "$root/CompCert-3.17.tar" --xdir "$x" \
       --arch-dirs x86,x86_64 --manifest "$o/MANIFEST" --linked "$o/compiled.txt" \
       --ours-root "$repo" > "$tmp/$name.out" 2>&1; then got=pass; else got=fail; fi
  if [ "$got" = "$expect" ]; then
    echo "ok    $name ($got: $(grep -m1 -E 'FAIL|LINK GATE' "$tmp/$name.out" | sed 's/  */ /g'))"
  else
    echo "WRONG $name: expected $expect, got $got"; tail -3 "$tmp/$name.out"; fails=$((fails + 1))
  fi
}
fresh() {  # a copy of the build directory to mutate
  rm -rf "$tmp/o"; cp -a "$bdir/obj" "$tmp/o"; cp "$bdir/compiled.txt" "$tmp/o/compiled.txt"
}

fresh; run real-build pass "$tmp/o"

fresh; sed -i 's|^Clflags.ml\t.*|Clflags.ml\ttar:driver/Clflags.ml|' "$tmp/o/MANIFEST"
run nc-driver-file fail "$tmp/o"

fresh; echo 'let transl_init _ _ _ = assert false' > "$tmp/o/Initializers.ml"
printf 'Initializers.ml\textracted:extraction/Initializers.ml\n' >> "$tmp/o/MANIFEST"
echo Initializers.ml >> "$tmp/o/compiled.txt"
run nc-extracted-unit fail "$tmp/o"

fresh; echo '(* planted *)' > "$tmp/o/Debug.ml"
sed -i 's|^Debug.ml\t.*|Debug.ml\ttar:debug/Debug.ml|' "$tmp/o/MANIFEST"
run nc-debug-file fail "$tmp/o"

fresh; echo '(* modified *)' >> "$tmp/o/Cutil.ml"
run modified-archive-copy fail "$tmp/o"

fresh; echo '(* modified *)' >> "$tmp/o/Cop.ml"
run modified-extracted-copy fail "$tmp/o"

freshx() { rm -rf "$tmp/x"; cp -a "$xdir" "$tmp/x"; }
fresh; freshx; echo 'v cfrontend/Initializers.v' >> "$tmp/x/PROVENANCE"
run extraction-compiled-nc fail "$tmp/o" "$tmp/x"

fresh; freshx; echo '(* other driver *)' >> "$tmp/x/src/extraction_lgpl.v"
run extraction-other-driver fail "$tmp/o" "$tmp/x"

fresh; freshx; echo '(* modified *)' >> "$tmp/x/src/cfrontend/Cop.v"
run extraction-modified-v fail "$tmp/o" "$tmp/x"

fresh; freshx; for d in "$tmp/o" "$tmp/x/extraction"; do echo '(* AXIOM TO BE REALIZED *)' >> "$d/Cop.ml"; done
run extracted-axiom-to-realize fail "$tmp/o" "$tmp/x"

# The extraction command of the build (its flags, copied here; the grep checks the build still uses
# them) fails on a driver with two axioms to realize (Coq's plural message).
grep -q -- '-w +extraction-axiom-to-realize extraction_lgpl.v' "$tools/build-csyntax2sexp-lgpl.sh" ||
  { echo "WRONG build-csyntax2sexp-lgpl.sh no longer makes axioms to realize an error"; fails=$((fails + 1)); }
freshx; mkdir -p "$tmp/x/src/ax"
printf 'From Coq Require Extraction.\nAxiom a1 : nat.\nAxiom a2 : nat.\nDefinition d := a1 + a2.\nCd "ax".\nSeparate Extraction d.\n' > "$tmp/x/src/axioms2.v"
if (cd "$tmp/x/src" && coqc -q -w -change-dir-deprecated -w -extraction-default-directory \
      -w -deprecated-from-Coq -w +extraction-axiom-to-realize axioms2.v) > "$tmp/axioms2.out" 2>&1; then
  echo "WRONG two-axiom-extraction: coqc succeeded"; fails=$((fails + 1))
elif grep -q 'axioms must be realized' "$tmp/axioms2.out"; then
  echo "ok    two-axiom-extraction (fail: coqc error \"The following axioms must be realized\")"
else
  echo "WRONG two-axiom-extraction: coqc failed for another reason: $(head -3 "$tmp/axioms2.out")"; fails=$((fails + 1))
fi

fresh; grep -v '^Ctyping.ml	' "$tmp/o/MANIFEST" > "$tmp/m" && mv "$tmp/m" "$tmp/o/MANIFEST"
run unit-without-origin fail "$tmp/o"

fresh; sed -i 's|^Timing.ml\t.*|Timing.ml\tours:compcert-port/tools/ExportSexpClight.ml|' "$tmp/o/MANIFEST"
cp "$tools/ExportSexpClight.ml" "$tmp/o/Timing.ml"
run not-an-exporter-file fail "$tmp/o"

[ "$fails" = 0 ] && echo "gate self-test: all cases behave as expected" || { echo "gate self-test: $fails wrong"; exit 1; }
