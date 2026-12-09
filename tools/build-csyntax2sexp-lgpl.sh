#!/bin/bash
# Build `tools/csyntax2sexp-lgpl`: the licence-clean C -> s-expression exporter
# .  It prints the same
# s-expression as tools/csyntax2sexp-x86 (tools/ExportSexp.ml) but links only:
#   - files of CompCert 3.17's LGPL-dual list (LICENSE of compcert-port/CompCert-3.17.tar),
#     taken verbatim from that archive, or generated from them by ocamllex/menhir;
#   - modules extracted by Coq from LGPL-dual .v files, Flocq, MenhirLib and Coq's
#     standard library, by our extraction driver tools/lgpl-exporter/extraction_lgpl.v
#     run with coqc on the archive's .v files only (the LGPL-only extraction, step 2;
#     cached in .lake/lgpl-extraction/<hash of its inputs>);
#   - our own code: tools/ExportSexp.ml and tools/lgpl-exporter/ (the driver, the
#     initializer translator CInitData, the replacements of the driver/ and debug/
#     modules, and patched copies of cfrontend/C2C.ml and cfrontend/CPragmas.ml).
# No file of the archive is read from outside the LGPL-dual list, and no file of
# CompCert's driver/, debug/ or backend/ directories is compiled.
#
#   ./tools/build-csyntax2sexp-lgpl.sh
#
# The link gate (tools/lgpl-exporter/lgpl_provenance.py check) lists every unit
# linked, with its licence class and origin, and fails the build if one is not
# licence-clean or not identical to its origin.
#
# Needs: the archive and the opam switch of tools/compcert-env.sh (ocamlopt,
# ocamllex, menhir, coqc, coqdep, make).  No built CompCert tree is used.  The first
# run compiles the 65 .v files of the extraction (about 1 min with JOBS=8; run it
# under a machine-wide throttle if you have one), later runs reuse the cached extraction.
# Environment: CEXPORT_LGPL_OUT (output, default tools/csyntax2sexp-lgpl),
# LGPL_BUILD_DIR (default .lake/lgpl-exporter-build), LGPL_EXTRACTION_CACHE (default
# .lake/lgpl-extraction), LGPL_EXTRACTION_FRESH=1 (recompile the extraction, ignoring the cache),
# JOBS (coqc processes, default 8).
set -euo pipefail

here=$(cd "$(dirname "$0")" && pwd)
root=$(dirname "$here")                      # compcert-port
repo=$(dirname "$root")
source "$here/compcert-env.sh"
archive=$root/CompCert-3.17.tar
out=${CEXPORT_LGPL_OUT:-$here/csyntax2sexp-lgpl}
bdir=${LGPL_BUILD_DIR:-$root/.lake/lgpl-exporter-build}
ours=$here/lgpl-exporter
prov="python3 -I $ours/lgpl_provenance.py"
arch_dirs=x86,x86_64
xcache=${LGPL_EXTRACTION_CACHE:-$root/.lake/lgpl-extraction}
jobs=${JOBS:-8}
menhir_dir=${OPAM_SWITCH_PREFIX:?}/lib/menhirLib
[ -f "$menhir_dir/menhirLib.cmxa" ] || { echo "no menhirLib.cmxa in $menhir_dir" >&2; exit 1; }

rm -rf "$bdir"
mkdir -p "$bdir/src" "$bdir/obj"
obj=$bdir/obj
manifest=$obj/MANIFEST

# 1. The candidate sources (licence-clean only).
$prov select --tar "$archive" --arch-dirs "$arch_dirs" > "$bdir/select.txt"
cut -f1 "$bdir/select.txt" | sed -n 's/^\(tar\|gen\|coq\)://p' | sort -u | sed 's|^|CompCert-3.17/|' > "$bdir/members.txt"
tar xf "$archive" -C "$bdir/src" -T "$bdir/members.txt"
src=$bdir/src/CompCert-3.17

# 2. The LGPL-only extraction: extraction_lgpl.v compiled with coqc against the archive's
# LGPL-dual .v files (and Flocq, MenhirLib), with CompCert's coqc options (Makefile,
# COQCOPTS/COQEXTRACTOPTS) and cparser/Parser.v generated from Parser.vy as in its Makefile.
mapfile -t coqsrc < <(sed -n 's/^coq:\([^\t]*\)\t.*/\1/p' "$bdir/select.txt")
key=$( { (cd "$src" && sha256sum "${coqsrc[@]}"); sha256sum < "$ours/extraction_lgpl.v";
         coqc --version; menhir --version; echo "recipe 2"; } | sha256sum | cut -c1-16)
xdir=$xcache/$key
coqinc=(-R lib compcert.lib -R common compcert.common -R x86_64 compcert.x86_64 -R x86 compcert.x86
        -R cfrontend compcert.cfrontend -R cparser compcert.cparser -R flocq Flocq -R MenhirLib MenhirLib)
# The cache is trusted (the link gate rechecks its sources, driver and PROVENANCE, not that its .ml
# were produced from them); LGPL_EXTRACTION_FRESH=1 recompiles it.
[ "${LGPL_EXTRACTION_FRESH:-0}" != 1 ] || rm -rf "$xdir"
if [ ! -f "$xdir/PROVENANCE" ]; then
  echo "LGPL-only extraction: compiling (cache $xdir)"
  w=$xcache/tmp.$$; rm -rf "$w"; mkdir -p "$w/src"
  (cd "$src" && cp --parents "${coqsrc[@]}" "$w/src/")
  cp "$ours/extraction_lgpl.v" "$w/src/"
  (cd "$w/src" && menhir --coq --coq-no-version-check cparser/Parser.vy >/dev/null &&
     coqdep "${coqinc[@]}" $(find . -name '*.v' | sort) > .depend 2>/dev/null)
  {
    echo "INC=${coqinc[*]}"
    echo "OPTS=-q -w -unused-pattern-matching-variable -w -deprecated-since-8.19 -w -deprecated-since-8.20 -w -deprecated-from-Coq -w -deprecated-instance-without-locality -w -undeclared-scope -w -deprecated-syntactic-definition -w -deprecated-since-9.0 -w -deprecated-native-compiler-option -native-compiler no"
    echo "%.vo: %.v"
    printf '\tcoqc $(INC) $(OPTS) $<\n'
    echo "include .depend"
  } > "$w/src/Makefile.lgpl"
  deps=$(sed -n 's/^extraction_lgpl\.vo[^:]*:\(.*\)/\1/p' "$w/src/.depend" | tr ' ' '\n' | grep '\.vo$' | tr '\n' ' ')
  # shellcheck disable=SC2086
  make -C "$w/src" -f Makefile.lgpl -j"$jobs" $deps > "$w/make.log" 2>&1 ||
    { tail -20 "$w/make.log" >&2; echo "LGPL-only extraction: coqc failed ($w/make.log)" >&2; exit 1; }
  mkdir -p "$w/src/extraction"
  # An axiom to realize is an error (-w +extraction-axiom-to-realize: coqc fails), and, as in
  # CompCert's Makefile, no extracted file may contain `AXIOM TO BE REALIZED` (also checked by the
  # link gate).
  (cd "$w/src" && coqc -q "${coqinc[@]}" -w -change-dir-deprecated -w -extraction-default-directory \
     -w -deprecated-from-Coq -w +extraction-axiom-to-realize extraction_lgpl.v) > "$w/extraction.log" 2>&1 ||
    { tail -20 "$w/extraction.log" >&2; echo "LGPL-only extraction failed ($w/extraction.log)" >&2; exit 1; }
  ! grep -l 'AXIOM TO BE REALIZED' "$w/src/extraction/"*.ml ||
    { echo "LGPL-only extraction: an axiom must be realized (files above)" >&2; exit 1; }
  mv "$w/src/extraction" "$w/extraction"
  { echo "driver $(sha256sum < "$ours/extraction_lgpl.v" | cut -d' ' -f1)"
    (cd "$w/src" && find . -name '*.vo' | sed 's|^\./||; s|\.vo$|.v|; s|^|v |' | sort)
  } > "$w/PROVENANCE"
  rm -rf "$xdir"; mv "$w" "$xdir"
fi
echo "LGPL-only extraction: $xdir ($(grep -c '^v ' "$xdir/PROVENANCE") .v compiled, $(ls "$xdir/extraction" | wc -l) files extracted)" |
  tee "$bdir/xdir.txt"
$prov extracted --tar "$archive" --xdir "$xdir" --arch-dirs "$arch_dirs" >> "$bdir/select.txt"

: > "$manifest"
for f in "$ours"/*.ml "$ours"/*.mli "$here/ExportSexp.ml"; do
  [ -f "$f" ] || continue
  cp "$f" "$obj/"
  printf '%s\tours:%s\n' "$(basename "$f")" "${f#"$repo"/}" >> "$manifest"
done
# Generated files: the commands of CompCert's Makefile.extr, Makefile.menhir and
# cparser/GNUmakefile, run in the extracted archive (same relative paths, hence
# the same line directives as in the built tree).
gen_menhir() {
  (cd "$src" && menhir --table -v --no-stdlib -la 1 cparser/pre_parser.mly >/dev/null 2>&1) &&
  (cd "$src/cparser" && menhir --table pre_parser.mly -v --no-stdlib -la 1 -v -la 2 \
       --compile-errors handcrafted.messages > pre_parser_messages.ml 2>/dev/null)
}
menhir_done=0
while IFS=$'\t' read -r origin output; do
  base=$(basename "$output")
  if [ -e "$ours/$base" ]; then continue; fi          # replaced by our (patched) copy
  [ ! -e "$obj/$base" ] || { echo "name clash in the build directory: $base" >&2; exit 1; }
  case $origin in
    tar:*) cp "$src/${origin#tar:}" "$obj/$base" ;;
    gen:*.mll) (cd "$src" && ocamllex -q "${origin#gen:}") && cp "$src/$output" "$obj/$base" ;;
    gen:*)
      [ "$menhir_done" = 1 ] || { gen_menhir; menhir_done=1; }
      cp "$src/$output" "$obj/$base" ;;
    coq:*) continue ;;                                 # input of the extraction (step 2)
    lgplx:*) cp "$xdir/extraction/${origin#lgplx:}" "$obj/$base" ;;
    *) echo "bad origin $origin" >&2; exit 1 ;;
  esac
  printf '%s\t%s\n' "$base" "$origin" >> "$manifest"
done < "$bdir/select.txt"
# The patched copies of LGPL files: their differences with the archive are exactly the
# committed patches (C2C.patch, CPragmas.patch: the record of the modifications).
for f in C2C CPragmas; do
  diff -u --label "a/cfrontend/$f.ml" --label "b/compcert-port/tools/lgpl-exporter/$f.ml" \
    "$src/cfrontend/$f.ml" "$ours/$f.ml" > "$bdir/$f.patch" || true
  cmp -s "$bdir/$f.patch" "$ours/$f.patch" ||
    { echo "tools/lgpl-exporter/$f.patch is not the difference between cfrontend/$f.ml and tools/lgpl-exporter/$f.ml" >&2; exit 1; }
done
# Sanity, when a built CompCert tree is at hand (not needed): the regenerated lexers and
# parsers are its copies.
tree=${COMPCERT_X86:-$root/.lake/compcert-x86}
if [ -d "$tree/cparser" ]; then
  for g in cparser/Lexer.ml cparser/pre_parser.ml cparser/pre_parser.mli cparser/pre_parser_messages.ml \
           lib/Tokenize.ml lib/Responsefile.ml; do
    cmp -s "$obj/$(basename "$g")" "$tree/$g" ||
      echo "note: regenerated $g differs from the built tree's copy" >&2
  done
fi

# 3. The units linked: the dependency closure of the driver, in link order.
cd "$obj"
python3 -I - ExportSexpLgplDriver.ml > "$bdir/closure.txt" <<'PY'
import os, subprocess, sys
present = {f for f in os.listdir(".") if f.endswith(".ml") or f.endswith(".mli")}
def unit_file(mod):
    # an implementation, else an interface-only unit (cparser/C.mli)
    for ext in (".ml", ".mli"):
        for f in (mod + ext, mod[0].lower() + mod[1:] + ext):
            if f in present:
                return f
    return None
todo, seen = [sys.argv[1]], set()
while todo:
    f = todo.pop()
    if f in seen:
        continue
    seen.add(f)
    files = [f] + ([f + "i"] if f.endswith(".ml") and f + "i" in present else [])
    out = subprocess.run(["ocamldep", "-modules"] + files, capture_output=True, text=True, check=True).stdout
    for line in out.splitlines():
        for mod in line.split(":", 1)[1].split():
            u = unit_file(mod)
            if u and u not in seen:
                todo.append(u)
print("\n".join(sorted(seen)))
PY
mapfile -t units < "$bdir/closure.txt"
srcs=()
for u in "${units[@]}"; do
  srcs+=("$u"); case $u in *.ml) [ ! -f "${u}i" ] || srcs+=("${u}i") ;; esac
done
mapfile -t order < <(ocamldep -sort "${srcs[@]}" | tr ' ' '\n' | grep -v '^$')
printf '%s\n' "${order[@]}" > "$bdir/compiled.txt"
printf '%s\n' "${order[@]}" | grep '\.ml$' > "$bdir/linked.txt"

# 4. The link gate.
$prov check --tar "$archive" --xdir "$xdir" --arch-dirs "$arch_dirs" --manifest "$manifest" \
  --linked "$bdir/compiled.txt" --ours-root "$repo" | tee "$bdir/link-gate.txt"

# 5. Compile and link (warnings off, as for csyntax2sexp-x86).
flags=(-g -strict-sequence -safe-string -w -a -I "$obj" -I "$menhir_dir" -I +str -I +unix)
for f in "${order[@]}"; do ocamlopt "${flags[@]}" -c "$f"; done
mapfile -t cmx < <(sed 's/\.ml$/.cmx/' "$bdir/linked.txt")
ocamlopt "${flags[@]}" -o "$out" str.cmxa unix.cmxa menhirLib.cmxa "${cmx[@]}"
# The binary's identity in the link-gate report (a consumer can check it before
# each use: the binary it runs is the one this gate passed for).
echo "binary sha256 $(sha256sum < "$out" | cut -d' ' -f1) $out" >> "$bdir/link-gate.txt"
echo "built $out ($(wc -l < "$bdir/linked.txt") units; link gate: $bdir/link-gate.txt)"

# 6. Smoke test.
smoke=$(mktemp -d)
trap 'rm -rf "$smoke"' EXIT
printf 'int a[3] = {1};\nint main(void) { return a[1]; }\n' > "$smoke/smoke.c"
"$out" -fall -o "$smoke/smoke.sexp" "$smoke/smoke.c"
grep -q '^(program' "$smoke/smoke.sexp" || { echo "exporter smoke test failed" >&2; exit 1; }
echo "exporter smoke test: ok"
