#!/bin/bash
# Copyright (c) Meta Platforms, Inc. and affiliates.
#
# Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).

# End-to-end test on real libraries: the SafeC translation unit of a
# library ($E2E_LIBS_DIR/<lib>/safec) compiled as a separate unit by
# `ccomp -S` (reference) and by the Lean chain, each linked with the same
# native driver (gcc -O2: the library's differential driver, or
# tests/e2e-libs/heatshrink_driver.c), run with the same arguments; stdout,
# stderr and exit statuses must be identical.
#
#   tools/e2e-libs.sh [LIB...]        (default: fastlz lz4; `all`: every library below)
#
# Libraries: fastlz lz4 heatshrink zlib (inflate) zlib-deflate miniz (inflate)
# miniz-comp (compressor) cjson.
#
# Variants of the port (E2E_LIBS_MODES, default "native interp"; native first):
#   interp        exporters in interpreter mode, x86c with the Lean printer;
#                 skipped (reported as such) when its four exports are
#                 byte-identical to native mode's, i.e. the unit calls no
#                 variadic function and passes no struct by value;
#   native        exporters with -native-calls, x86c with the Lean printer;
#   native-ocaml  the same x86c run's Asm (--asm-out) printed by CompCert's own
#                 Asmexpand + PrintAsm (tools/asm2s-x86, fail-closed checks);
# and, in native mode, the printer-free comparison of the Asm ASTs (CompCert's
# `cpass2sexp-x86 -asm` against x86c's dump, tools/asmcompare.lean).  The
# native assemblies (both printers) must be byte-identical to ccomp's (but
# the header).
#
# x86c times and peak memory per unit are in summary.tsv (e2e2 track journal:
# lz4 took 5.3 min and 6.3 GB per mode before the validator speed-up of
# scm/port-e2e2).  Not part of tools/testall.sh.  Results and timings: $E2E_OUT (default a
# fresh directory under ${E2E_TMPDIR:-${TMPDIR:-/tmp}}, removed after a passing run unless
# E2E_KEEP=1), summary.tsv.
#
# The libraries are read from $E2E_LIBS_DIR (no default: a directory of <lib>/safec units).  When
# it is unset or absent the script prints why and exits 2 (skipped), or 1 under STRICT=1.
# The cJSON unit calls the native helper cjs_fmt_g (cjson/safec/cjs_fmt_g.c), linked on the driver side when the library provides it.
set -uo pipefail

here=$(cd "$(dirname "$0")" && pwd)
root=$(dirname "$here")
libs_dir=${E2E_LIBS_DIR:-}
if [ -z "$libs_dir" ] || [ ! -d "$libs_dir" ]; then
  echo "e2e-libs: SKIPPED: no library directory '$libs_dir' (set E2E_LIBS_DIR to a directory of <lib>/safec units)"
  [ "${STRICT:-0}" = 1 ] && { echo "e2e-libs: STRICT=1: a missing library directory is a failure"; exit 1; }
  exit 2
fi
libs_dir=$(cd "$libs_dir" && pwd)
x86_ref=${COMPCERT_X86:-$root/.lake/compcert-x86}
x86c=$root/.lake/build/bin/x86c
modes=${E2E_LIBS_MODES:-"native interp"}
tmp_out=false
if [ -n "${E2E_OUT:-}" ]; then out=$E2E_OUT
else out=$(mktemp -d "${E2E_TMPDIR:-${TMPDIR:-/tmp}}/e2e-libs.XXXXXX"); tmp_out=true; fi
mkdir -p "$out"; out=$(cd "$out" && pwd)
export COMPCERT_CONFIG="$x86_ref/compcert.ini"
(cd "$root" && lake build x86c >/dev/null) || exit 2
"$here/lake-build-imports.sh" tools/asmcompare.lean || exit 2
"$here/e2e-exporters.sh" asm2s || exit 2
rt="$x86_ref/runtime/libcompcert.a"

now() { date +%s.%N; }
since() { awk -v a="$1" -v b="$(now)" 'BEGIN {printf "%.1f", b - a}'; }

# config LIB: sets L (library dir), unit, flags (front end, both compilers),
# drv (gcc arguments for the driver side: flags and C sources), args (driver
# arguments, may use $d) and prepare (commands run first, may use $d).
config() {
  prepare=":"
  case "$1" in
    fastlz) L=$libs_dir/fastlz; unit=safec/fastlz_safec.c; flags="-I$L/upstream"
            drv="-I$L/upstream $L/difftest/driver.c"; args='1 300' ;;
    lz4) L=$libs_dir/lz4; unit=safec/lz4_safec_frozen.c; flags="-I$L/upstream -Wno-unknown-attributes"
         drv="-I$L/upstream $L/difftest/driver.c"; args='1 300' ;;
    heatshrink) L=$libs_dir/heatshrink; unit=safec/heatshrink_safec_amalg.c; flags="-I$L/upstream"
                drv="-I$L/upstream $root/tests/e2e-libs/heatshrink_driver.c"; args='1 60' ;;
    zlib|zlib-deflate)
      L=$libs_dir/zlib; Z=$L/upstream; flags="-I$Z"
      if [ "$1" = zlib ]; then
        unit=safec/zlib_safec.c; drv="-I$Z $L/difftest/driver.c $Z/puff/puff.c"; args='$d/corpus.bin 1'
        prepare='gcc -O2 -w -I$Z -DNO_GZIP $L/difftest/mkcorpus.c $Z/deflate.c $Z/trees.c $Z/adler32.c $Z/zutil.c $Z/inftrees.c $Z/inffast.c $Z/inflate.c -o $d/mkcorpus && $d/mkcorpus $d/corpus.bin 1 200 >/dev/null'
      else
        unit=safec/zlib_deflate_safec.c; drv="-I$Z $L/difftest/deflate_driver.c"; args='1 60'
      fi ;;
    miniz|miniz-comp)
      L=$libs_dir/miniz; Z=$libs_dir/zlib/upstream; flags="-funstructured-switch"
      macros="-DMINIZ_NO_STDIO -DMINIZ_NO_TIME -DMINIZ_NO_ARCHIVE_APIS -DMINIZ_NO_ZLIB_COMPATIBLE_NAMES -DMINIZ_USE_UNALIGNED_LOADS_AND_STORES=0 -DMINIZ_HAS_64BIT_REGISTERS=1 -DMINIZ_LITTLE_ENDIAN=1"
      zl="-DNO_GZIP $Z/adler32.c $Z/zutil.c $Z/inftrees.c $Z/inffast.c $Z/inflate.c $Z/uncompr.c"
      prepare='mkdir -p $d/stub && echo "#define MINIZ_EXPORT" > $d/stub/miniz_export.h && gcc -O2 -w -I$Z -DNO_GZIP $libs_dir/zlib/difftest/mkcorpus.c $Z/deflate.c $Z/trees.c $Z/adler32.c $Z/zutil.c $Z/inftrees.c $Z/inffast.c $Z/inflate.c -o $d/mkcorpus && $d/mkcorpus $d/corpus.bin 1 100 >/dev/null'
      if [ "$1" = miniz ]; then
        unit=safec/miniz_inflate_safec.c
        drv="$macros -DMINIZ_NO_DEFLATE_APIS -I\$d/stub -I$L/upstream -I$Z $L/difftest/driver.c $zl"
      else
        unit=safec/miniz_safec.c
        drv="$macros -I\$d/stub -I$L/upstream -I$Z $L/difftest/driver_comp.c $zl"
      fi
      args='$d/corpus.bin 1' ;;
    cjson) L=$libs_dir/cjson; unit=safec/cjson_safec.c; flags="-I$L/upstream"
           drv="-I$L/upstream $L/difftest/driver.c"; args='$d/corpus.bin'
           [ -f "$L/safec/cjs_fmt_g.c" ] && drv="$drv $L/safec/cjs_fmt_g.c"
           prepare='python3 -I $L/difftest/mkcorpus.py $d/corpus.bin 1 500 >/dev/null' ;;
    *) return 1 ;;
  esac
}

[ "$#" -gt 0 ] || set -- fastlz lz4
[ "$1" = all ] && set -- fastlz lz4 heatshrink zlib zlib-deflate miniz miniz-comp cjson
status=0
printf 'lib\tvariant\tresult\tseconds\tdetail\n' > "$out/summary.tsv"
row() { printf '%s\t%s\t%s\t%s\t%s\n' "$@" >> "$out/summary.tsv"; echo "$1 $2: $3${4:+ (${4} s)}${5:+, $5}"; }
headerless() { grep -v -e '^# File generated by' -e '^# Command line:' "$1"; }

for lib in "$@"; do
  config "$lib" || { echo "unknown library $lib" >&2; exit 2; }
  src=$L/$unit; d=$out/$lib; rm -rf "$d"; mkdir -p "$d"
  eval "$prepare" || { row "$lib" prepare FAIL "" "corpus preparation failed"; status=1; continue; }
  drv_e=$(eval echo "$drv"); args_e=$(eval echo "$args")
  # shellcheck disable=SC2086
  "$x86_ref/ccomp" -fall $flags -S -o "$d/ref.s" "$src" 2> "$d/ref.err" ||
    { row "$lib" ref FAIL "" "ccomp failed"; status=1; continue; }
  variants=ref
  for mode in $modes; do
    mf=""; [ "$mode" = native ] && mf=-native-calls
    F="$mf -fall $flags"
    t0=$(now)
    # shellcheck disable=SC2086
    if ! { "$here/csyntax2sexp-x86" $F -o "$d/$mode.cs.sexp" "$src" &&
           "$here/cpass2sexp-x86" $F -inline-candidates -o "$d/$mode.inl.sexp" "$src" &&
           "$here/cpass2sexp-x86" $F -ltl -o "$d/$mode.ltl.sexp" "$src" &&
           "$here/cpass2sexp-x86" $F -atoms -o "$d/$mode.atoms.sexp" "$src"; } > "$d/$mode.err" 2>&1; then
      row "$lib" "$mode" FAIL "" "export failed: $(head -c 150 "$d/$mode.err" | tr '\n' ' ')"; status=1; continue
    fi
    texp=$(since "$t0")
    if [ "$mode" = interp ] && [ -f "$d/native.cs.sexp" ] &&
       cmp -s "$d/interp.cs.sexp" "$d/native.cs.sexp" && cmp -s "$d/interp.inl.sexp" "$d/native.inl.sexp" &&
       cmp -s "$d/interp.ltl.sexp" "$d/native.ltl.sexp" && cmp -s "$d/interp.atoms.sexp" "$d/native.atoms.sexp"; then
      row "$lib" "x86c-interp" skipped "" "the interp exports are byte-identical to native mode's (same program)"
      continue
    fi
    t0=$(now)
    if ! /usr/bin/time -f "%M" -o "$d/$mode.rss" "$x86c" "$d/$mode.cs.sexp" "$d/$mode.inl.sexp" "$d/$mode.ltl.sexp" "$d/$mode.s" \
           "$d/$mode.atoms.sexp" --asm-out "$d/$mode.asm.sexp" >> "$d/$mode.err" 2>&1; then
      row "$lib" "$mode" FAIL "$(since "$t0")" "x86c failed: $(tail -c 200 "$d/$mode.err" | tr '\n' ' ')"; status=1; continue
    fi
    row "$lib" "x86c-$mode" done "$(since "$t0")" "peak $(awk '{printf "%.0f MB", $1/1024}' "$d/$mode.rss"), exporters ${texp} s"
    variants="$variants $mode"
    [ "$mode" = native ] || continue
    # Printer-free comparison of the Asm ASTs.
    t0=$(now)
    # shellcheck disable=SC2086
    if "$here/cpass2sexp-x86" $F -asm -o "$d/ref.asm.sexp" "$src" > "$d/ast.txt" 2>&1 &&
       (cd "$root" && lake env lean --run tools/asmcompare.lean "$d/ref.asm.sexp" "$d/native.asm.sexp" \
          "$d/native.cs.sexp") >> "$d/ast.txt" 2>&1; then
      row "$lib" ast identical "$(since "$t0")" ""
    else
      row "$lib" ast DIFFERS "$(since "$t0")" "$(head -3 "$d/ast.txt" | tr '\n' ' ')"; status=1
    fi
    # CompCert's printer on the Lean chain's Asm.
    t0=$(now)
    # shellcheck disable=SC2086
    if "$here/asm2s-x86" $F -csyntax "$d/native.cs.sexp" -lean-asm "$d/native.asm.sexp" \
         -o "$d/native-ocaml.s" "$src" > "$d/asm2s.err" 2>&1; then
      row "$lib" asm2s done "$(since "$t0")" ""
      variants="$variants native-ocaml"
    else
      row "$lib" asm2s FAIL "$(since "$t0")" "$(head -c 200 "$d/asm2s.err" | tr '\n' ' ')"; status=1
    fi
  done
  for v in $variants; do
    # shellcheck disable=SC2086
    if ! gcc -O2 -w -o "$d/$v.exe" $drv_e "$d/$v.s" "$rt" -lm 2> "$d/$v.link.err"; then
      row "$lib" "$v" FAIL "" "link failed: $(head -c 150 "$d/$v.link.err" | tr '\n' ' ')"; status=1; continue
    fi
    t0=$(now)
    # shellcheck disable=SC2086
    (cd "$d" && timeout 1800 "./$v.exe" $args_e > "$v.log" 2> "$v.stderr"; echo $? > "$v.status")
    [ "$v" = ref ] && row "$lib" ref ran "$(since "$t0")" "$(wc -l < "$d/ref.log") log lines, exit $(cat "$d/ref.status")"
  done
  for v in $variants; do
    [ "$v" = ref ] && continue
    [ -f "$d/$v.status" ] || continue
    if cmp -s "$d/ref.log" "$d/$v.log" && cmp -s "$d/ref.stderr" "$d/$v.stderr" &&
       cmp -s "$d/ref.status" "$d/$v.status"; then
      row "$lib" "behaviour-$v" same "" "$(wc -l < "$d/ref.log") log lines, exit $(cat "$d/ref.status")"
    else
      row "$lib" "behaviour-$v" DIFFERS "" "see $d"; status=1
    fi
    if [ "$v" != interp ]; then
      if cmp -s <(headerless "$d/ref.s") <(headerless "$d/$v.s"); then
        row "$lib" "asm-$v" identical "" "$(wc -l < "$d/ref.s") lines"
      else
        row "$lib" "asm-$v" DIFFERS "" ""; status=1
      fi
    fi
  done
done
if $tmp_out && [ "$status" -eq 0 ] && [ "${E2E_KEEP:-0}" != 1 ]; then
  rm -rf "$out"; echo "all passed (temporary results removed)"
else
  echo "results in $out (summary.tsv)"
fi
exit $status
