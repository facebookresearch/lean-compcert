#!/bin/bash
# Copyright (c) Meta Platforms, Inc. and affiliates.
#
# Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).

# End-to-end differential test of the binaries produced by the two compilers.
#
#   tools/e2e.sh [-j N] [-o OUTDIR] [-k] [-m interp|native] [--identical-asm]
#                [--ast] [--identical-ast] [--printer lean|ocaml] [PATH...]
#
# For every C file (PATH is a file or a directory of *.c files; default: the
# local corpora tests/c, tests/algo and tests/e2e, plus CompCert's test/c
# benchmarks when present), build two executables:
#
#   reference  ccomp -fall -S foo.c            (OCaml CompCert 3.17, x86-64)
#   port       csyntax2sexp-x86 + cpass2sexp-x86 (certificates and the atom
#              table for the printer) + x86c
#
# both assembled and linked by the same host gcc (`gcc -o exe foo.s
# libcompcert.a -lm`, not ccomp's own link command), run them with the same stdin
# (foo.in next to foo.c if present, else /dev/null) and compare the exit status,
# stdout and stderr.  The two .s files are also compared: `asm=identical`
# means byte for byte except the two header comment lines; `asm=same` means
# equal after normalisation (tools/e2e-normalize.py: comments, whitespace,
# spelling of labels and symbols); otherwise `asm=diff:N` (N differing lines
# after normalisation).
#
# --printer (or E2E_PRINTER): who prints the port's Asm.
#   lean   (default) the untrusted Lean printer X86AsmPrintELF inside x86c;
#   ocaml  CompCert's own Asmexpand + PrintAsm (TargetPrinter ELF_System) on
#          the Asm dumped by x86c (`--asm-out`), through tools/asm2s-x86
#          (tools/Asm2sDriver.ml, ImportSexpAsm.ml).  asm2s-x86 runs the same
#          front end on foo.c for C2C's atom table and fails closed: its own
#          Csyntax must be byte-identical to the one x86c compiled, the
#          imported Asm must re-export to the dumped s-expression, every
#          identifier must be an atom.  With --ast, CompCert's own Asm
#          export must also import and re-export byte for byte (asm2s-x86
#          -roundtrip).  Native mode only: the interp-mode
#          `printf` builtin (EF_external) has no CompCert expansion.
#          The untrusted base of the port's binaries is then CompCert's:
#          OCaml printer, assembler, linker (plus the import bridge).
#
# --ast (printer-free structural comparison): x86c also dumps the Asm AST of
# the verified chain (`--asm-out`, AsmDump format) and CompCert's own final Asm
# is exported from the same front end (`cpass2sexp-x86 -asm`, ExportSexpAsm);
# tools/asmcompare.lean decodes both (fail-closed, codec round trip) and
# compares them: `ast=identical`, `ast=diff:N` (N differing definitions or
# program fields, listed in DIR/ast.txt) or `ast=error`.  No printer is
# involved on either side.  Works in both modes (in interp mode CompCert's Asm
# has the same `printf` builtin).  --identical-ast (implies --ast): every
# program that ccomp compiles must have an identical Asm AST.
#
# Modes (-m, or E2E_MODE):
#   interp  (default) the port compiles the Csyntax its theorem is about: the
#           exporters run in interpreter mode, as `ccomp -interp`, so `printf`
#           is a builtin (EF_external) and structs are passed by reference;
#   native  the exporters get `-native-calls`: `printf` is an ordinary call and
#           structs are passed as `ccomp -S` passes them, so both compilers
#           start from the same Csyntax and the assembly can be identical (the
#           end-to-end theorem says nothing about a call to a variadic
#           function: it is stuck in CompCert C's semantics).
#
# Every program gets exactly one status (first failing stage wins):
#
#   ok                 same exit status, stdout and stderr
#   ref-reject         ccomp rejects the program (not a port problem; skipped)
#   ref-link           the reference .s does not assemble/link, typically no
#                      `main` (compile-only tests): not run, asm still compared
#   export-fail        an exporter (front end or certificate producer) failed
#   load-fail          x86c could not decode its inputs
#   port-reject        the certified Lean pipeline returned an error
#   printer-unsupported  the printer refused the Asm (fail-closed): the Lean
#                      printer (an instruction it does not cover), or with
#                      --printer ocaml CompCert's Asmexpand/PrintAsm
#   import-fail        --printer ocaml: a check of asm2s-x86 failed (Csyntax
#                      identity, Csyntax digest of the dump, Asm round trip,
#                      unknown atom): a failure
#   asm-fail           the port's .s does not assemble or link
#   crash              port executable killed by a signal, reference not
#   timeout            port executable timed out, reference did not
#   behaviour-diff     exit status, stdout or stderr differ
#   nondeterministic   they differ, but two runs of the reference differ too
#                      (undefined behaviour, addresses under ASLR): skipped
#   address-diff       a program of the allow-list (E2E_ADDRESS_DIFF, default
#                      tests/c/printf2: it prints addresses with `%p`) whose
#                      outputs differ only in hexadecimal tokens of at least
#                      6 digits: a layout difference, not a failure
#
# The run also fails when a program has no result at all (a worker died).
#
# E2E_CFLAGS: extra front-end flags for both compilers (e.g. -I dirs).
#
# Options come before the paths.
#
# The default corpus includes CompCert's test/c benchmarks
# ($COMPCERT_TESTS/c, default $COMPCERT_X86/test/c): when that directory is
# missing the run fails instead of silently testing fewer programs; set
# E2E_LOCAL_ONLY=1 to run on the in-tree corpora only.
#
# Without -o, the results go to a fresh directory under
# ${E2E_TMPDIR:-${TMPDIR:-/tmp}}, removed at the end of a passing run unless -k
# is given (kept, and printed, when the run fails).
#
# Results: OUTDIR/results.tsv (6 columns: status, file, asm, detail, ast,
# times) and one directory per
# program with all intermediate files (kept with -k, otherwise only for
# programs whose status is not ok).  Exit status 0 iff no program is in a
# failing class (crash, timeout, behaviour-diff, asm-fail, load-fail,
# import-fail) and,
# with --identical-asm, every program the reference compiles has the
# reference's assembly (a program whose assembly could not be compared, e.g.
# export-fail or port-reject, is then a failure too).  Without
# --identical-asm, printer and pipeline rejections are reported but are not
# failures: they are coverage gaps, never wrong code.
set -uo pipefail

here=$(cd "$(dirname "$0")" && pwd)
root=$(dirname "$here")
x86_ref=${COMPCERT_X86:-$root/.lake/compcert-x86}
c_export=${CEXPORT_X86:-$here/csyntax2sexp-x86}
pass_export=${PASS_EXPORT_X86:-$here/cpass2sexp-x86}
lean_compiler=${COMPCERTLEAN_X86C:-$root/.lake/build/bin/x86c}
asm2s=${ASM2S_X86:-$here/asm2s-x86}
printer=${E2E_PRINTER:-lean}
host_cc=${HOST_CC:-gcc}
run_timeout=${E2E_TIMEOUT:-20}
jobs=${JOBS:-8}
mode=${E2E_MODE:-interp}
outdir=""
keep=false
identical_asm=false
ast_mode=false
identical_ast=false

while [ "$#" -gt 0 ]; do
  case "$1" in
    -j) jobs=$2; shift 2 ;;
    -o) outdir=$2; shift 2 ;;
    -k) keep=true; shift ;;
    -m) mode=$2; shift 2 ;;
    --printer) printer=$2; shift 2 ;;
    --identical-asm) identical_asm=true; shift ;;
    --ast) ast_mode=true; shift ;;
    --identical-ast) ast_mode=true; identical_ast=true; shift ;;
    -h|--help) sed -n '2,/^set -uo pipefail/{/^set/!p}' "$0"; exit 0 ;;
    --) shift; break ;;
    -*) echo "unknown option $1" >&2; exit 2 ;;
    *) break ;;
  esac
done

if [ -z "${COMPCERTLEAN_X86C:-}" ]; then
  (cd "$root" && lake build x86c >/dev/null) || { echo "lake build x86c failed" >&2; exit 2; }
fi
if $ast_mode; then "$here/lake-build-imports.sh" tools/asmcompare.lean || exit 2; fi
if [ -z "${CEXPORT_X86:-}" ] && [ -z "${PASS_EXPORT_X86:-}" ]; then
  "$here/e2e-exporters.sh" $([ "$printer" = ocaml ] && [ -z "${ASM2S_X86:-}" ] && echo asm2s) || exit 2
fi
for executable in "$c_export" "$pass_export" "$x86_ref/ccomp" "$lean_compiler"; do
  [ -x "$executable" ] || {
    echo "missing executable: $executable" >&2
    echo "(tools/build-x86-reference.sh, tools/build-csyntax2sexp-x86.sh," >&2
    echo " PASS_EXPORT_OUT=\$PWD/tools/cpass2sexp-x86 tools/build-pass-exporter.sh, lake build x86c)" >&2
    exit 2
  }
done
[ -f "$x86_ref/runtime/libcompcert.a" ] || { echo "missing $x86_ref/runtime/libcompcert.a" >&2; exit 2; }

if [ "$#" -eq 0 ]; then
  set -- "$root/tests/c" "$root/tests/algo" "$root/tests/e2e"
  ccbench=${COMPCERT_TESTS:-$x86_ref/test}/c
  if [ -d "$ccbench" ]; then set -- "$@" "$ccbench"
  elif [ "${E2E_LOCAL_ONLY:-0}" != 1 ]; then
    echo "missing CompCert's benchmarks $ccbench (part of the default corpus);" >&2
    echo "install CompCert-small-tests under \$COMPCERT_X86/test or set COMPCERT_TESTS," >&2
    echo "or set E2E_LOCAL_ONLY=1 to test the in-tree corpora only" >&2
    exit 2
  fi
fi

files=()
for path in "$@"; do
  if [ -d "$path" ]; then
    for f in "$path"/*.c; do [ -e "$f" ] && files+=("$(cd "$(dirname "$f")" && pwd)/$(basename "$f")"); done
  elif [ -f "$path" ]; then
    files+=("$(cd "$(dirname "$path")" && pwd)/$(basename "$path")")
  else
    echo "missing: $path" >&2; exit 2
  fi
done
[ "${#files[@]}" -gt 0 ] || { echo "no C files" >&2; exit 2; }

tmp_outdir=false
if [ -z "$outdir" ]; then
  outdir=$(mktemp -d "${E2E_TMPDIR:-${TMPDIR:-/tmp}}/e2e.XXXXXX"); tmp_outdir=true
fi
mkdir -p "$outdir"
outdir=$(cd "$outdir" && pwd)
# A reused output directory: drop the results of earlier runs, so that a
# program of this run that leaves no status is detected as missing.
find "$outdir" -mindepth 4 -maxdepth 4 -name status -type f -delete 2>/dev/null
rm -f "$outdir/results.tsv"

case "$mode" in
  interp) export_flags="" ;;
  native) export_flags="-native-calls" ;;
  *) echo "unknown mode $mode (interp or native)" >&2; exit 2 ;;
esac
# Programs that print addresses with `%p` (corpus/base, as in results.tsv).
address_diff_allow=${E2E_ADDRESS_DIFF:-"tests/c/printf2"}
case "$printer" in
  lean) ;;
  ocaml) [ "$mode" = native ] || { echo "--printer ocaml needs -m native (the interp printf builtin has no CompCert expansion)" >&2; exit 2; }
         [ -x "$asm2s" ] || { echo "missing $asm2s (tools/build-asm2s-x86.sh)" >&2; exit 2; } ;;
  *) echo "unknown printer $printer (lean or ocaml)" >&2; exit 2 ;;
esac
export printer asm2s ast_mode root address_diff_allow x86_ref c_export pass_export lean_compiler host_cc run_timeout outdir keep here export_flags

one() {
  src=$1
  # Two directory levels name the corpus (tests/c, test/c, lz4/safec, ...).
  corpus=$(basename "$(dirname "$(dirname "$src")")")/$(basename "$(dirname "$src")")
  base=$(basename "$src" .c)
  dir="$outdir/$corpus/$base"
  rm -rf "$dir"; mkdir -p "$dir"
  srcdir=$(dirname "$src")
  # shellcheck disable=SC2206
  common=( -fall -I "$srcdir" -stdlib "$x86_ref/runtime" ${E2E_CFLAGS:-} )
  # shellcheck disable=SC2206
  port_common=( $export_flags "${common[@]}" )
  export COMPCERT_CONFIG="$x86_ref/compcert.ini"
  input=/dev/null
  [ -f "$srcdir/$base.in" ] && input="$srcdir/$base.in"
  asm=-
  ast=-
  times=""
  now() { date +%s.%N; }
  since() { awk -v a="$1" -v b="$(now)" 'BEGIN {printf "%.1f", b - a}'; }

  report() {
    printf '%s\t%s\t%s\t%s\t%s\t%s\n' "$1" "$corpus/$base" "$asm" "$2" "$ast" "${times# }" > "$dir/status"
    if [ "$1" = ok ] && ! $keep; then
      find "$dir" -type f ! -name status ! -name '*.s' ! -name ast.txt -delete
    fi
  }
  firstline() { grep -v '^\s*$' "$1" | grep -m1 -iE 'error|fatal|rejected|unsupported|outside' \
    || grep -m1 -v '^\s*$' "$1"; }

  # Reference compiler.
  if ! (cd "$dir" && "$x86_ref/ccomp" "${common[@]}" -S -o ref.s "$src") >"$dir/ref.ccomp.err" 2>&1; then
    report ref-reject "$(firstline "$dir/ref.ccomp.err" | cut -c1-160)"; return
  fi

  # Port: Csyntax and the two untrusted certificates, then the certified pipeline.
  if ! "$c_export" "${port_common[@]}" -o "$dir/port.csyntax.sexp" "$src" >"$dir/export.err" 2>&1 ||
     ! "$pass_export" -inline-candidates "${port_common[@]}" -o "$dir/port.inline.sexp" "$src" >>"$dir/export.err" 2>&1 ||
     ! "$pass_export" -ltl "${port_common[@]}" -o "$dir/port.ltl.sexp" "$src" >>"$dir/export.err" 2>&1 ||
     ! "$pass_export" -atoms "${port_common[@]}" -o "$dir/port.atoms.sexp" "$src" >>"$dir/export.err" 2>&1; then
    report export-fail "$(firstline "$dir/export.err" | cut -c1-160)"; return
  fi
  rm -f "$dir/port.asm.sexp"
  port_s_arg="$dir/port.s"; [ "$printer" = ocaml ] && port_s_arg=-
  t0=$(now)
  "$lean_compiler" "$dir/port.csyntax.sexp" "$dir/port.inline.sexp" "$dir/port.ltl.sexp" \
      "$port_s_arg" "$dir/port.atoms.sexp" --asm-out "$dir/port.asm.sexp" >"$dir/x86c.err" 2>&1
  x86c_rc=$?
  times="$times x86c=$(since "$t0")s"
  # Printer-free comparison of the two Asm ASTs (before the printer's verdict:
  # x86c writes the AST before printing).
  if $ast_mode && [ -s "$dir/port.asm.sexp" ]; then
    t0=$(now)
    if ! "$pass_export" -asm "${port_common[@]}" -o "$dir/ref.asm.sexp" "$src" >"$dir/ref.asm.err" 2>&1; then
      ast=error
      echo "cpass2sexp-x86 -asm failed: $(head -c 200 "$dir/ref.asm.err")" > "$dir/ast.txt"
    else
      (cd "$root" && lake env lean --run tools/asmcompare.lean "$dir/ref.asm.sexp" \
         "$dir/port.asm.sexp" "$dir/port.csyntax.sexp") >"$dir/ast.txt" 2>&1
      case $? in
        0) ast=identical ;;
        1) ast="diff:$(grep -c '^  ' "$dir/ast.txt")" ;;
        *) ast=error ;;
      esac
    fi
    times="$times ast=$(since "$t0")s"
  fi
  if [ "$x86c_rc" -ne 0 ]; then
    msg=$(head -c 300 "$dir/x86c.err" | tr '\n' ' ')
    # x86c exit status 3: the Lean printer refused the Asm (fail-closed).
    [ "$x86c_rc" -eq 3 ] && { report printer-unsupported "${msg#GNU assembly printer rejected output: }"; return; }
    case "$msg" in
      "certified pipeline rejected"*) report port-reject "${msg#certified pipeline rejected input: }" ;;
      *"input rejected"*) report load-fail "$msg" ;;
      *) report load-fail "x86c: $msg" ;;
    esac
    return
  fi
  # CompCert's own printer on the verified chain's Asm (--printer ocaml).
  if [ "$printer" = ocaml ]; then
    # Importer validation on CompCert's own Asm export (--ast): import then
    # re-export must give the file back byte for byte.
    if $ast_mode && [ -s "$dir/ref.asm.sexp" ] &&
       ! "$asm2s" -roundtrip "$dir/ref.asm.sexp" 2>&1 | grep -q '^ok .*(byte-identical)$'; then
      report import-fail "asm2s-x86 -roundtrip of CompCert's Asm export failed"; return
    fi
    t0=$(now)
    "$asm2s" "${port_common[@]}" -csyntax "$dir/port.csyntax.sexp" \
         -lean-asm "$dir/port.asm.sexp" -o "$dir/port.s" "$src" >"$dir/asm2s.err" 2>&1
    asm2s_rc=$?
    if [ "$asm2s_rc" -ne 0 ]; then
      times="$times asm2s=$(since "$t0")s"
      msg=$(head -c 300 "$dir/asm2s.err" | tr '\n' ' ')
      # asm2s-x86 exit status 3: CompCert's Asmexpand/PrintAsm refused the
      # program; any other failure is a failed bridge check.
      if [ "$asm2s_rc" -eq 3 ]; then report printer-unsupported "ocaml: $msg"
      else report import-fail "$msg"; fi
      return
    fi
    times="$times asm2s=$(since "$t0")s"
  fi

  # Raw comparison first (independent of the normaliser), then normalised.
  if cmp -s <(grep -v -e '^# File generated by' -e '^# Command line:' "$dir/ref.s") \
            <(grep -v -e '^# File generated by' -e '^# Command line:' "$dir/port.s"); then
    asm=identical
  elif python3 -I "$here/e2e-normalize.py" "$dir/ref.s" > "$dir/ref.norm.s" 2>/dev/null &&
       python3 -I "$here/e2e-normalize.py" "$dir/port.s" > "$dir/port.norm.s" 2>/dev/null; then
    if cmp -s "$dir/ref.norm.s" "$dir/port.norm.s"; then asm=same
    else asm="diff:$(diff "$dir/ref.norm.s" "$dir/port.norm.s" | grep -c '^[<>]')"
    fi
  else
    asm="diff:?"
  fi

  if ! "$host_cc" -o "$dir/ref.exe" "$dir/ref.s" "$x86_ref/runtime/libcompcert.a" -lm >"$dir/ref.cc.err" 2>&1; then
    report ref-link "$(firstline "$dir/ref.cc.err" | cut -c1-160)"; return
  fi
  if ! "$host_cc" -o "$dir/port.exe" "$dir/port.s" "$x86_ref/runtime/libcompcert.a" -lm >"$dir/port.cc.err" 2>&1; then
    report asm-fail "$(firstline "$dir/port.cc.err" | cut -c1-160)"; return
  fi

  # Run one executable; its status goes to $2.status, and the shell's report
  # of a fatal signal ("Segmentation fault", ...) to $2.signal.
  run() {
    (cd "$dir" && timeout "$run_timeout" "./$1" <"$input" >"$2.out" 2>"$2.stderr"
     echo $? > "$2.status") 2>"$dir/$2.signal"
  }
  run ref.exe ref; rs=$(cat "$dir/ref.status")
  run port.exe port; ps=$(cat "$dir/port.status")

  if [ "$ps" -eq 124 ] && [ "$rs" -ne 124 ]; then report timeout "reference exit $rs"; return; fi
  why=""
  [ "$ps" -ne "$rs" ] && why="exit port=$ps reference=$rs"
  cmp -s "$dir/ref.out" "$dir/port.out" || why="${why:+$why; }stdout differs"
  cmp -s "$dir/ref.stderr" "$dir/port.stderr" || why="${why:+$why; }stderr differs"
  if [ -n "$why" ]; then
    if [ -s "$dir/port.signal" ] && [ ! -s "$dir/ref.signal" ]; then
      report crash "port: $(head -c 80 "$dir/port.signal" | tr '\n' ' ')reference exit $rs"; return
    fi
    # A program whose reference executable does not reproduce its own
    # behaviour (undefined behaviour reading the stack, addresses under
    # ASLR, ...) cannot be compared: run the reference again.
    run ref.exe ref2; rs2=$(cat "$dir/ref2.status")
    if [ "$rs2" -ne "$rs" ] || ! cmp -s "$dir/ref.out" "$dir/ref2.out" ||
       ! cmp -s "$dir/ref.stderr" "$dir/ref2.stderr"; then
      report nondeterministic "reference not reproducible ($why)"; return
    fi
    # Programs known to print addresses with `%p` (allow-list below): output
    # that differs only in address-sized hexadecimal tokens reflects the
    # layout of code and data (in interp mode the printf bridge changes the
    # code size), not the computation.
    mask() { sed -E 's/0x[0-9a-fA-F]{6,}/0x?/g' "$1"; }
    if [ "$ps" -eq "$rs" ] && printf '%s\n' $address_diff_allow | grep -qx "$corpus/$base" &&
       cmp -s <(mask "$dir/ref.out") <(mask "$dir/port.out") &&
       cmp -s <(mask "$dir/ref.stderr") <(mask "$dir/port.stderr"); then
      report address-diff "output differs only in printed addresses (%p)"; return
    fi
    report behaviour-diff "$why"; return
  fi
  [ "$rs" -eq 124 ] && { report ok "both timed out"; return; }
  report ok "exit $rs"
}
export -f one

printf '%s\n' "${files[@]}" | xargs -P "$jobs" -I{} bash -c 'one "$1"; exit 0' _ {}
xargs_rc=$?

results="$outdir/results.tsv"
cat "$outdir"/*/*/*/status 2>/dev/null | sort -k2,2 > "$results"
# A worker that died (killed, crashed shell) leaves no status file: its
# program would silently vanish from the results.
missing=$(( ${#files[@]} - $(wc -l < "$results") ))

echo "e2e ($mode mode, $printer printer): ${#files[@]} programs, results in $results"
awk -F'\t' '{n[$1]++} END {for (s in n) printf "  %-20s %d\n", s, n[s]}' "$results" | sort
identical=$(awk -F'\t' '$3 == "identical"' "$results" | wc -l)
same=$(awk -F'\t' '$3 == "identical" || $3 == "same"' "$results" | wc -l)
compared=$(awk -F'\t' '$3 != "-"' "$results" | wc -l)
echo "  asm byte-identical (but the header): $identical / $compared"
echo "  asm identical after normalisation:   $same / $compared"
if $ast_mode; then
  ast_identical=$(awk -F'\t' '$5 == "identical"' "$results" | wc -l)
  ast_compared=$(awk -F'\t' '$5 != "-" && $5 != ""' "$results" | wc -l)
  echo "  Asm AST identical (no printer):      $ast_identical / $ast_compared"
  awk -F'\t' '$5 != "-" && $5 != "" && $5 != "identical" {printf "  ast %-16s %s\n", $5, $2}' "$results"
fi
awk -F'\t' '$1 != "ok" && $1 != "ref-reject" && $1 != "ref-link" {printf "  %-20s %-28s %s\n", $1, $2, $4}' "$results"

failed=false
if [ "$xargs_rc" -ne 0 ] || [ "$missing" -ne 0 ]; then
  echo "  INCOMPLETE RUN: $missing of ${#files[@]} programs have no result (xargs exit $xargs_rc)"
  failed=true
fi
awk -F'\t' '$1 ~ /^(crash|timeout|behaviour-diff|asm-fail|load-fail|import-fail)$/ {bad=1} END {exit !bad}' "$results" &&
  failed=true
# --identical-asm: every program that ccomp compiles must have been compiled
# by the port too, with the reference's assembly byte for byte (but the
# header).
if $identical_asm; then
  awk -F'\t' '$1 != "ref-reject" && $3 != "identical" {
      printf "  asm not identical: %s (%s, %s)\n", $2, $1, $3; bad=1 } END {exit !bad}' "$results" &&
    failed=true
fi
if $identical_ast; then
  awk -F'\t' '$1 != "ref-reject" && $5 != "identical" {
      printf "  Asm AST not identical: %s (%s, ast=%s)\n", $2, $1, $5; bad=1 } END {exit !bad}' "$results" &&
    failed=true
fi
ast_summary=""
$ast_mode && ast_summary=", Asm AST identical $ast_identical / $ast_compared"
summary_line="e2e $mode/$printer: $(awk -F'\t' '$1 == "ok"' "$results" | wc -l) ok of ${#files[@]}, asm identical $identical / $compared$ast_summary"
if $tmp_outdir; then
  if $failed || $keep; then echo "  results kept in $outdir"; else rm -rf "$outdir"; fi
fi
echo "$summary_line"
! $failed
