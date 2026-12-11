# From Asm to an executable: the two compilers, end to end

This document explains how an x86-64 Asm program becomes an executable on both
sides of the end-to-end tests (`tools/e2e.sh`): the reference OCaml CompCert
3.17 (`ccomp`) and the Lean port's certified pipeline (`x86c`). The test
results and the history of the fixes were recorded in the e2e track journals
(not published).

There are two ways to print the port's Asm:
- the untrusted Lean printer `X86AsmPrintELF`, a line-by-line port of
  CompCert's OCaml printer (§3.3);
- CompCert's own OCaml `Asmexpand` and `PrintAsm`, applied to the Asm that
  the verified chain produced, through an untrusted, fail-closed importer
  (§3.5, `tools/asm2s-x86`).

With the second, the binaries of the Lean chain rest on the same untrusted
printer, assembler and linker as CompCert's. §7 compares the whole untrusted
bases of the two compilers.

The Asm ASTs of the two compilers are also compared directly, with no printer
involved (§6, `--ast`). They are identical on every program of every corpus
that both sides compile.

The formal result for x86c, `CompCert.X86Certificate.compileCheckedCorrect`
(built on `compileCorrect`; Rocq's `Prop` `backward_simulation (Csem.semantics S
source.prog) (Asm.semantics S target)`), stops at the Asm
AST (`Asm.program`, semantics `Asm.semantics`). Everything below
the AST (expansion of pseudo-instructions, printing, assembling, linking, the
C runtime) is outside the theorem on both sides; it is what the e2e tests
exercise.

## 1. The two pipelines at a glance

```text
                reference (ccomp -S, then gcc)          port (x86c, then gcc)
foo.c ──gcc -E──► cparser + C2C ──► Csyntax       foo.c ──csyntax2sexp-x86──► foo.csyntax.sexp
                         │  (Compiler.v, Rocq-extracted)       cpass2sexp-x86 ──► foo.inline.sexp, foo.ltl.sexp, foo.atoms.sexp
                         ▼                                      │  (Load, X86Certificate.compileChecked:
                       Asm                                      ▼   SimplExpr … Linearize … Asmgen)
                         │ Asmexpand.expand_program (OCaml)   Asm  ◄── compileCheckedCorrect ends here
                         ▼                                      │ X86AsmPrintELF: expand + print (Lean)
                    expanded Asm                                ▼
                         │ PrintAsm / TargetPrinter (OCaml)   foo.s
                         ▼                                      │
                       foo.s                                    │
                         └──────────── gcc -c (GNU as), gcc (ld) + libcompcert.a + libc/libm ───┘

                printer-free comparison (e2e.sh --ast)   CompCert's printer for the port (--printer ocaml)
cpass2sexp-x86 -asm ──► ref.asm.sexp ─┐                    x86c --asm-out ──► port.asm.sexp
                                      ├─ asmcompare.lean   asm2s-x86: same front end (atom table),
x86c --asm-out ──► port.asm.sexp ─────┘  (structural)        import (ImportSexpAsm.ml), checks,
                                                             Asmexpand + PrintAsm (OCaml) ──► port.s
```

Both sides use the same host `gcc` as assembler and linker driver, the same
CompCert runtime library `.lake/compcert-x86/runtime/libcompcert.a`, the same
glibc start files, libc and libm.

## 2. Reference side: `ccomp`

`driver/Driver.ml`, `compile_c_file`:

1. Preprocessing by `gcc -m64 -U__GNUC__ -U__SIZEOF_INT128__ -E`
   (`compcert.ini`: `prepro`, `prepro_options`), with CompCert's own headers
   (`-stdlib`, `runtime/include`).
2. `cparser` (elaboration, the C-level transformations: bitfields, struct
   passing, unblocking) and `C2C` produce Csyntax. C2C also records per-atom
   information used later by the printer: the C name, `static` or not, the
   alignment (`C2C.atom_alignof`), the sections (`C2C.atom_sections`, chosen
   by `common/Sections.ml`), whether the name is a string literal.
3. `Compiler.transf_c_program` (extracted from `driver/Compiler.v`): the
   verified chain down to `Asm`.
4. `Asmexpand.expand_program` (`x86/Asmexpand.ml`, untrusted OCaml) expands
   the pseudo-instructions that Asm keeps abstract:
   - `Pallocframe sz ofs_ra ofs_link` becomes
     `subq $sz', %rsp; .cfi_adjust_cfa_offset sz'; leaq sz'+8(%rsp), %rax;
     movq %rax, ofs_link(%rsp)` with `sz' = align(sz, 16) - 8`; in a variadic
     function that calls `va_start`, the register save area is filled by
     `leaq save(%rsp), %r10; call __compcert_va_saveregs`;
   - `Pfreeframe` becomes `addq $sz', %rsp`;
   - before every `Pcall_s`/`Pcall_r`/`Pjmp_s`/`Pjmp_r` whose signature is
     variadic or unprototyped, `movl $n, %eax` where `n` is the number of
     arguments passed in XMM registers (`fixup_funcall_elf64`, System V rule);
   - `Pbuiltin`: `EF_builtin` (on x86-64: bswap, clz, ctz, sqrt, fma, the
     reversed loads and stores, `__builtin_va_start`, nop, membar,
     unreachable; `fabs` and `fmin`/`fmax` are selected earlier as
     operations, and the 64-bit arithmetic helpers exist only in the 32-bit
     `BA_splitlong` form), `EF_vload`,
     `EF_vstore`, `EF_memcpy` (inline `movsq`/`movsb` sequences or
     `rep movsl`), `EF_annot_val` are expanded into real instructions;
     `EF_annot`, `EF_debug`, `EF_inline_asm` stay for the printer; any other
     builtin (in particular `EF_external`) is an internal error
     (`assert false`).
5. `PrintAsm.print_program` with `TargetPrinter.ELF_System`
   (`backend/PrintAsm.ml`, `x86/TargetPrinter.ml`) prints GNU syntax:
   - per function: `.text`, `.align 16`, `.globl name` unless static,
     `name:`, `.cfi_startproc`, the instructions, `.cfi_endproc`,
     `.type name, @function`, `.size name, . - name`, then the function's
     64-bit and 32-bit literal pool (`.section .rodata.cst8,"aM",@progbits,8`,
     labels `.Ln: .long lo, hi`) and its jump tables (`.section .rodata`,
     `.long .Lcase - .Ltable`);
   - Asm labels are renumbered into fresh `.L<n>` labels, global to the file;
   - 64-bit immediates that do not fit in 32 bits (`addq`, `andq`, `orq`,
     `xorq`, `cmpq`, `imulq`, `subq`, `testq`) become RIP-relative memory
     operands in the literal pool; float constants (`Pmovsd_fi`,
     `Pmovss_fi`) too; `Pmovq_ri` uses `movl`, `movq` or `movabsq` depending on
     the value;
   - `Pnegd`/`Pabsd`/`Pnegs`/`Pabss` use the masks `__negd_mask`, … emitted
     once at the end of the file in `.rodata.cst16`;
   - `Pjmptbl r tbl`: `leaq .Ltbl(%rip), tmp1; movslq (tmp1, r, 4), tmp2;
     addq tmp2, tmp1; jmp *tmp1`;
   - calls to symbols that may be preempted get `@PLT`; `Pmov_rs` uses
     `movq sym@GOTPCREL(%rip), r` (position-independent code is the default);
   - variables: `C2C.atom_sections` chooses `.data`, `.section .rodata`,
     `.bss` or `COMM` (uninitialised, non-static: `.comm name, size, align`;
     static: `.local name` + `.comm`), with the alignment from
     `C2C.atom_alignof` (default 8); string literals (`__stringlit_<n>`) go to
     the mergeable `.section .rodata.str1.1,"aMS",@progbits,1` as `.ascii`;
     `Init_int64`/`Init_float64` print as two `.long` words; variables with
     an empty initialiser (extern declarations) print nothing;
   - the file ends with `.section .note.GNU-stack,"",%progbits`.
6. `ccomp -c` runs `gcc -m64 -c` (`asm`, `asm_options`); `ccomp` without `-c`
   links with `gcc -m64` and `libcompcert.a` (`linker`, `linker_options`).

## 3. Port side: `x86c`

1. The same front end, as untrusted exporters linked with CompCert's OCaml
   objects: `tools/csyntax2sexp-x86` prints the Csyntax AST together with the
   name table (`(names ((id "name") …))`) and `first-unused-ident`;
   `tools/cpass2sexp-x86 -inline-candidates` and `-ltl` print the two
   certificates (inlining decisions and CompCert's register allocation), and
   `tools/cpass2sexp-x86 -atoms` prints the part of C2C's atom table that the
   assembly printer consults and that the Csyntax AST does not carry:
   static or not, ISO C99 inline definition (`atom_is_iso_inline_definition`),
   alignment (`atom_alignof`) and sections (`atom_sections`, including user
   sections from `__attribute__((section))` and `#pragma section`). The atom
   table must come from the same front-end invocation (same file, same
   flags) as the Csyntax and the certificates. `x86c` rejects a table whose
   names differ from the Csyntax name table, that lacks an entry for a
   defined function or variable, whose `static` flag disagrees with
   `prog_public`, or that marks as ISO inline (not printed) a function the
   printed code or data still refers to; a table from the same file with
   other flags can still pass these checks and change sections or alignment.
   By default both set `Clflags.option_interp`, as `ccomp -interp` does:
   - a call to `printf` becomes `Ebuiltin (EF_external "printf" sg)` with the
     types of the actual arguments, because a plain call to a variadic
     function is stuck in CompCert C's semantics;
   - `StructPassing` passes and returns structs by reference
     (`SP_ref_callee`, `SR_ref`) instead of the x86-64 configuration's
     convention.
   `ccomp -S` sets neither. With `-native-calls` (added on this branch to
   both exporters) `option_interp` is cleared, so the port starts from exactly
   the Csyntax that `ccomp -S` compiles; the end-to-end theorem then says
   nothing about the `printf` calls (stuck in `Csem`), but the compiled code
   can be compared instruction for instruction (§6, native mode).
2. `x86c SOURCE INLINE ALLOCATION OUTPUT.s|- [ATOMS] [--asm-out ASM.sexp]`
   (`X86C.lean`):
   - loads the files: the Csyntax with the round trip of item 6
     (`loadChecked`), the certificates with `X86Certificate.loadStrings`, the
     atoms with `X86AsmPrintELF.parseAtoms`;
   - runs `X86Certificate.compileChecked`: it checks the side condition
     `hfirst` (and the composite-environment check `wfCheck`, which can no
     longer fail), then runs `X86Certificate.compile`, the verified
     chain (the allocation certificate is checked by the proved validator);
   - with `--asm-out`, writes the resulting Asm with the Csyntax digest
     (item 5);
   - unless `OUTPUT.s` is `-`, prints the Asm with `X86AsmPrintELF.program
     source assembly atoms`.

   The atom table is read by the untrusted Lean printer only. Exit status:
   0 success, 1 rejected input or pipeline rejection, 2 usage, 3 the Lean
   printer refused the Asm.
3. `X86AsmPrintELF` (`CompCert/lean/exec/X86AsmPrintELF.lean`, untrusted) follows
   the three OCaml files of §2.4–5:
   - `expandFunction` is `Asmexpand.expand_function` without `-g`
     (`Pallocframe`/`Pfreeframe` including the variadic register save area,
     `fixup_funcall_elf64`, the inlined `EF_builtin`s, `EF_vload`,
     `EF_vstore`, `EF_memcpy`, `EF_annot_val`, `__builtin_va_start`), with
     `Asmexpandaux.new_label`'s numbering of fresh labels;
   - `program` is `PrintAsm.print_program` with `TargetPrinter.ELF_System`:
     the same instruction syntax, label numbering (file-global counter from
     100, `transl_label`), literal pools (`intconst64`, float constants and
     their `%.18g` comments), masks, jump tables, `@PLT`/`@GOTPCREL` for
     relocatable symbols, sections, alignment and `.comm`;
   - atom information (`AtomInfo.ofProgram`): names from the name table of the
     Csyntax export (checked against the atom table); static, ISO inline,
     alignment and sections from the atom table; relocatable = the port's
     `Selection.programSymbolIsRelocatable` (CompCert's
     `atom_needs_GOT_access` under `-fpie`), which the port's selection also
     uses. Without the atom table (four arguments), static is "not in
     `prog_public`", alignment is `alignof` of the variable's C type (string
     literals: the character size), sections are reconstructed from
     `gvar_readonly`/`gvar_volatile`, the initialiser (a single `Init_space`
     is an uninitialised definition, `Init_addrof` makes it relocatable) and
     the `__stringlit_<n>` names (mergeable only without an inner zero
     element), and two things are approximated: ISO C99 inline definitions
     are printed and user sections are ignored;
   - the port's `printf` builtin (interp mode only) has no CompCert
     counterpart: it is printed as a System V call
     (`movl $nfloat, %eax; call printf@PLT`) inside a call area that saves and
     restores every caller-saved register except the result, because the Asm
     semantics of `Pbuiltin` (`exec_step_builtin`) changes only the result
     register (`destroyedByBuiltin (EF_external ..)` is empty);
   - fail-closed otherwise: inline assembly (`EF_inline_asm`), aiT
     annotations (`__builtin_ais_annot`) and debug sections are errors.
   Not reproduced: the debug information of `-g`.
   The older fail-closed printers `X86AsmPrint` and `X86AsmPrintExtended`
   remain for the native tests on CompCert's own Asm snapshots
   (`tools/x86-native-smoke.sh`, `tools/x86-native-extended-smoke.sh`).
4. The `.s` file is assembled and linked by `gcc` with `libcompcert.a` and
   `-lm`, exactly as on the reference side.
5. **CompCert's printer for the Lean chain** (`scm/port-e2e2`). `x86c ...
   OUTPUT.s|- [ATOMS] --asm-out ASM.sexp` writes the Asm returned by
   `X86Certificate.compileChecked` (the program `compileCheckedCorrect` is
   about) in the
   canonical s-expression of `lean/exec/AsmDump.lean`. This is the format of
   CompCert's own Asm export (`tools/ExportSexpAsm.ml`, `cpass2sexp-x86 -asm`),
   with its `\xHH` string escapes. The dump is wrapped as `(lean-asm
   (csyntax-fnv1a64 "HEX") (asm ...))`, where HEX is the FNV-1a 64-bit digest
   of the bytes of the Csyntax file x86c compiled. This binds the dump to its
   Csyntax: a guard against miswired files, not a cryptographic one. An
   `OUTPUT.s` of `-` skips the Lean printer.

   `tools/asm2s-x86` (`tools/Asm2sDriver.ml`, `tools/ImportSexpAsm.ml`, built
   by `tools/build-asm2s-x86.sh` against the built x86 CompCert tree, like the
   exporters) runs:

   ```text
   asm2s-x86 -native-calls -fall [flags] -csyntax PORT.csyntax.sexp -lean-asm PORT.asm.sexp -o OUT.s foo.c
   ```

   It runs CompCert's front end on `foo.c`, which fills C2C's atom table (the
   names, static, sections and alignment that `PrintAsm` consults). Then it
   fails closed on each of the following checks:
   1. its own Csyntax, re-exported by `ExportSexp`, must be byte-identical to
      the `port.csyntax.sexp` that x86c compiled (same file, same flags, same
      identifiers);
   2. the imported Asm, re-exported by `ExportSexpAsm`, must be structurally
      equal to the dumped s-expression, so the OCaml `Asm.program` is the one
      CompCert's exporter prints as exactly that text;
   3. the dump's Csyntax digest must be that of `PORT.csyntax.sexp`, so the
      Asm was compiled from that Csyntax (a dump from another x86c run is
      refused);
   4. every identifier of the program must be an atom. This check is weak by
      design (any atom, including field and local names, passes); it is the
      Csyntax identity and digest that tie identifiers to names.

   Exit status: 0 success; 1 a failed check; 3 CompCert's `Asmexpand` or
   `PrintAsm` refused the program; 2 usage.

   It then runs `Asmexpand.expand_program` and `PrintAsm.print_program`
   (`TargetPrinter.ELF_System`) exactly as `Driver.compile_c_file` does after
   `Compiler.transf_c_program`. `Asmexpand`'s errors and assertion failures
   are reported as unsupported, and no output is left behind.

   This works in native mode only. In interp mode the port compiles `printf`
   as `Pbuiltin (EF_external "printf")`, which CompCert never produces in
   `-S` mode and which `Asmexpand` rejects (`assert false`). The Lean
   printer's bridge (item 3) remains the only way to print interp-mode
   programs.

   The whole chain in one command: `tools/x86c-ocaml.sh [front-end flags]
   foo.c -o foo.s` (native mode). On `tests/c/arith.c` its output is
   byte-identical to `ccomp -S` (header lines aside).

   `asm2s-x86 -roundtrip FILE...` imports and re-exports each file and
   compares them; CompCert's own exports come back byte for byte. Negative
   tests: `tools/e2e-bridges.sh` (§6).
6. **Fail-closed Csyntax bridge.** x86c decodes the Csyntax s-expression with
   `Load.decProgram`, re-encodes it with `Dump.program` and requires the two
   to be structurally equal. Otherwise it rejects the input ("round trip
   (Load, Dump) differs"). Every run checks this, so every e2e campaign
   validates the bridge on its whole corpus.

## 4. Runtime, start-up and conventions

- Start-up is glibc's: `crt1.o` (`_start`) calls `__libc_start_main`, which
  calls `main(argc, argv, envp)` and passes its result to `exit`. Neither
  compiler emits start-up code. The Asm semantics starts at `main` with
  `signatureMain` (`int main(void)`), which is compatible with the System V
  call made by glibc (extra arguments in `%rdi`, `%rsi`, `%rdx` are ignored).
  The exit status observed by the shell is the low 8 bits of `main`'s result.
- `libcompcert.a` holds the helpers referenced by compiled code:
  `__compcert_i64_dtou`, `__compcert_i64_utod`, `__compcert_i64_utof`
  (unsigned 64-bit conversions, `EF_runtime`), and the variadic support
  `__compcert_va_int32`, `__compcert_va_int64`, `__compcert_va_float64`,
  `__compcert_va_composite`, `__compcert_va_saveregs`.
- Calling convention: System V x86-64 for scalar arguments and results
  (`Conventions1`), the stack 16-byte aligned at calls (`Pallocframe`
  rounds frames so that `%rsp ≡ 0 mod 16` in the body), no red zone use,
  `%al` = number of vector registers for variadic calls. Struct arguments and
  results follow CompCert's own convention (`-fstruct-passing`), which is not
  gcc's: both pipelines agree with each other but not necessarily with
  gcc-compiled callers; libc is only called with scalars.
- External functions (`EF_external`) are called by name; the linker resolves
  them in libc/libm (`call puts` from a PIE executable goes through the PLT
  automatically for function symbols).

## 5. Known differences between the two `.s` files

In native mode (§6), with the atom table, the port's `.s` is byte-identical
to `ccomp -S`'s except for the two header comment lines, on every compiled
program of the corpora and of the reviewers' probes. Below the printers, the Asm ASTs
themselves are identical in both modes on every program both sides compile
(§6 `--ast`). With CompCert's own printer
(`--printer ocaml`, §3.5) the `.s` is byte-identical too, on the same programs.
The remaining differences, with the Lean printer, are:

| aspect | reference | port | effect |
|---|---|---|---|
| header | `# File generated by CompCert 3.17`, `# Command line: …` | `# File generated by CompCertLean …` | none |
| without the atom table only | C2C's atom table | ISO C99 inline definitions printed, user sections ignored | a second unit defining the function fails to link; layout |
| `printf` (interp mode only) | `call printf@PLT` | `Pbuiltin EF_external` + call bridge saving registers | longer code around each `printf`, so different addresses (`%p`) |
| struct arguments/results (interp mode only) | x86-64 configuration | by reference (`SP_ref_callee`, `SR_ref`) | different code, same behaviour within the program |
| `Ptestq_ri` | `testl` (rejected by GNU as) | `testq` | none: Asmgen never emits it |

## 6. The e2e harness

`tools/e2e.sh [-j N] [-o OUTDIR] [-k] [-m interp|native] [--identical-asm] [--ast] [--identical-ast] [--printer lean|ocaml] [PATH...]`
compiles every C file with both pipelines, links both with the same tools,
runs both on the same input (`foo.in` if present, else `/dev/null`; 20 s
timeout), and compares exit status, stdout and stderr. It also compares the
two `.s` files: `identical` (byte for byte but the header), `same` (equal
after `tools/e2e-normalize.py`: comments, whitespace, label and symbol
spelling) or `diff:N`.

- `-m interp` (default): the port compiles the Csyntax its theorem is about
  (exporters in interpreter mode, §3.1). Behaviour is compared; the assembly
  differs around `printf`.
- `-m native`: the exporters get `-native-calls`; both compilers start from
  the same Csyntax; with `--identical-asm`, every program that `ccomp`
  compiles must have been compiled by the port too, with the reference's
  assembly byte for byte (but the header): an `export-fail`,
  `port-reject` or `printer-unsupported` program fails this check.
- `--ast` is the printer-free structural comparison:
  - x86c always dumps its Asm (`--asm-out port.asm.sexp`);
  - with `--ast`, CompCert's own final Asm is exported from the same front
    end with the same flags (`cpass2sexp-x86 -asm`, `ref.asm.sexp`);
  - `tools/asmcompare.lean` decodes both with `AsmLoad` (fail-closed),
    checks the codec round trip of each, and compares them structurally;
  - column 5 of `results.tsv`: `identical`, `diff:N` (the differing
    definitions with their first differing instruction, in `DIR/ast.txt`) or
    `error`;
  - it runs before the Lean printer's verdict and in both modes: in interp
    mode CompCert's Asm contains the same `printf` builtin;
  - `--identical-ast` (implies `--ast`) fails on every program that ccomp
    compiles whose ASTs are not identical.
- `--printer ocaml` (native mode only; `E2E_PRINTER`):
  - `port.s` is printed by CompCert's OCaml printer through `asm2s-x86`
    (§3.5) instead of the Lean printer;
  - a failed check of `asm2s-x86` gives the failing status `import-fail`, a
    refusal by `Asmexpand`/`PrintAsm` gives `printer-unsupported`;
  - with `--ast`, CompCert's own `ref.asm.sexp` must also survive
    `asm2s-x86 -roundtrip` byte for byte.
- Column 6 of `results.tsv` gives the wall times of `x86c`, of the AST
  comparison and of `asm2s-x86`.

The harness always passes the atom table (`cpass2sexp-x86 -atoms`) to `x86c`.
It rebuilds the exporters first when they are missing or older than
`tools/*.ml` (`tools/e2e-exporters.sh`); a failed rebuild stops it with the
command to run.

Each program gets one status, the first failing stage: `ok`, `ref-reject`
(ccomp refuses it), `ref-link` (the reference does not link, typically no
`main`: not run, assembly still compared), `export-fail`, `load-fail`,
`port-reject` (the certified pipeline refuses), `printer-unsupported`,
`asm-fail`, `crash`, `timeout`, `behaviour-diff`, and two explained,
non-failing classes detected from the runs and the source, never from the
file name: `nondeterministic` (two runs of the reference differ: undefined
behaviour, ASLR; checked after the crash test) and `address-diff` (a program
of an explicit allow-list, `E2E_ADDRESS_DIFF`, today only `tests/c/printf2`,
which prints addresses with `%p`, whose outputs differ only in hexadecimal
tokens of at least 6 digits). `crash`, `timeout`, `behaviour-diff`, `asm-fail` and
`load-fail` make the script fail. Each executable is linked by
`gcc -o exe foo.s libcompcert.a -lm` (not by ccomp's own link command).

`tools/testall.sh` runs the following under `ONLY=e2e` or `ONLY=x86`:
- interp mode with `--identical-ast`;
- native mode with `--identical-asm --identical-ast`;
- native mode with `--printer ocaml --identical-asm --identical-ast`;
- `tools/e2e-bridges.sh`, the negative tests of the two bridges. Each
  tampered input must be refused with its expected message:
  - x86c: a Csyntax re-encoding mismatch;
  - asm2s: a Csyntax from another front-end invocation (`-DALT`);
  - asm2s: an Asm re-export mismatch;
  - asm2s: an identifier that is not an atom;
  - asm2s: an unknown instruction;
  - asm2s: a wrong arity.

It is skipped when the x86 reference is missing, which is a failure under
`STRICT=1`. `ONLY=floatops` (also under `ONLY=x86`) runs the float-operation
oracle of §7.

Other inputs: any files or directories (`E2E_CFLAGS` adds front-end flags
for both compilers, e.g. `-I` directories, as absolute paths). The SafeC
libraries' whole test programs `$E2E_LIBS_DIR/*/safec/test_main*.c` (zlib, miniz,
lz4, xxhash, stb_image, cJSON, FastLZ, Monocypher) run with
`E2E_CFLAGS="-I…/cjson/upstream -I…/fastlz/upstream -I…/monocypher/upstream"`.
`tools/e2e-libs.sh [LIB...|all]` compiles a library's SafeC unit separately
with both compilers and links it with the library's native driver (gcc -O2).
The libraries:
- fastlz, lz4, cjson: `difftest/driver.c`;
- zlib (inflate): `difftest/driver.c` plus puff, on a fresh `mkcorpus`
  corpus;
- zlib-deflate: `difftest/deflate_driver.c`;
- miniz (inflate) and miniz-comp (compressor): `difftest/driver.c` and
  `driver_comp.c`, with zlib;
- heatshrink: `tests/e2e-libs/heatshrink_driver.c`, a deterministic
  round-trip driver written for this test.

Variants: `native` (Lean printer), `native-ocaml` (CompCert's printer on the
same x86c run's Asm) and `interp`, plus the AST comparison in native mode.
The interp variant is skipped, and reported as such, when its exports are
byte-identical to native mode's; that is the case for all 8 units, which
call no variadic function. Stdout, stderr and exit statuses must equal the
reference's, and the native assemblies of both printers must be
byte-identical to ccomp's.

Before the validator speed-up of `scm/port-e2e2`, x86c spent minutes in the
allocation validator (lz4: 5.3 min and 6.3 GB per mode; a serial `all` run
took about 17 min). After it, lz4 takes 44 s and 180 MB, every other unit at
most 3 s and 90 MB, and the whole `all` run 2.3 min. These runs are still not part of
`testall.sh`.

The default corpus is `tests/c`, `tests/algo`, `tests/e2e` (printer
regressions) and CompCert's benchmarks
`.lake/compcert-x86/test/c` (not vendored: present when the x86 reference
tree has its `test` directory); CompCert's `test/regression` can be given
as an argument. Prerequisites: the x86 reference
(`tools/build-x86-reference.sh`), the exporters
(`tools/build-csyntax2sexp-x86.sh`,
`PASS_EXPORT_OUT=$PWD/tools/cpass2sexp-x86 tools/build-pass-exporter.sh`: the
path must be absolute, the script changes directory before linking); `x86c`
and stale exporters are rebuilt by the script.

## 7. Untrusted base: CompCert-Rocq vs the Lean chain

What a binary produced by each compiler relies on beyond its machine-checked
proof, for a C file compiled to an executable. "Shared" means the same code
runs on both sides. The proved part is meant to be
`Compiler.transf_c_program_correct` (Rocq) on one side and
`X86Certificate.compileCorrect` (Lean) on the other, both from Csyntax to the
Asm AST.

**Hypotheses of the backward Lean theorem (all satisfiable).** `compileCorrect`
takes the program-side hypothesis `hfirst : 0 < source.firstUnusedIdent`, plus
the `ExtSpec` hypotheses. (The composite environment needs no hypothesis: the
proof fields of `Ctypes.composite` and `Ctypes.program` are Rocq's.)
- `hfirst` holds for every program decoded by `Load`
  (`X86Certificate.loadString_sideConditions`). `x86c` also checks it at run
  time through `X86Certificate.compileChecked`, whose successes are covered by
  `compileCheckedCorrect` with no program-side hypothesis.
- The `ExtSpec` hypotheses are `S.Properties`, `S.SingleEvents` and
  `S.ReceptiveDeterminate` (CompCert's receptiveness and determinacy of
  external calls up to `match_traces`). They are jointly satisfiable
  (`EventsDeterminacyWitness.hypotheses_satisfiable`, also with an input
  external: `hypotheses_satisfiable_with_input`).
- So `compileCorrect`, `compileCheckedCorrect` and the theorems of
  `driver/Compiler.lean` (`transf_c_program_correct`,
  `cstrategy_semantic_preservation`, which also gives the forward simulation
  from `Cstrategy`) and `driver/Complements.lean` are non-vacuous. What remains outside
  Lean: successful compilation of a given program (the campaigns of this
  document only).
- "Proved" on the Lean side below means the backward statement from `Csem`,
  as in CompCert.

The table describes native mode with
`--printer ocaml` (§3.5); the last rows list what differs in the other
configurations.

| component | CompCert-Rocq (`ccomp`) | Lean chain (`x86c` + `asm2s-x86`) | status on the Lean side |
|---|---|---|---|
| preprocessor, parser, elaboration, C2C (C text → Csyntax, atom table) | OCaml, unverified | the same OCaml code, run in the exporters (`csyntax2sexp-x86`, `cpass2sexp-x86`) and again in `asm2s-x86` | shared. The front end runs once per tool: its determinism is checked by `asm2s-x86` (its Csyntax must be byte-identical to the one x86c compiled). The certificates from the other runs are either validated (allocation) or harmless (inlining choices) |
| Csyntax → Asm | extracted from Rocq (`Compiler.v`), proved | Lean definitions (`X86Certificate.compile`, run by x86c through `compileChecked`, which checks `hfirst`); forward simulation from `Cstrategy` (`Compiler.cstrategy_semantic_preservation`) and backward `compileCorrect`/`compileCheckedCorrect` from `Csem`, with satisfiable hypotheses (list above) | **proved (backward `compileCorrect`/`compileCheckedCorrect`, forward `cstrategy_semantic_preservation`)**; the Asm ASTs are identical to CompCert's on every corpus (§6 `--ast`) |
| heuristics and untrusted helpers inside the chain | OCaml: register allocation (`Regalloc`, checked by the proved validator), inlining choice (`Inliningaux`, any choice is proved correct), linearization order (`Linearizeaux`, validated), switch compilation, if-conversion and branch heuristics (validated, or proved correct for any result) | register allocation and inlining choices: the same OCaml code, run by `cpass2sexp-x86` as certificates (`-ltl`, `-inline-candidates`), consumed by Lean's proved validator and by the parametric inlining theorem (DESIGN.md §5); the other heuristics are Lean code covered by the theorem | shared producers, validated on both sides |
| Csyntax bridge (OCaml → Lean) | none (in-process) | `ExportSexp.ml` (OCaml printer) + `lean/exec/Load.lean` (decoder) | **extra**. Fail-closed: each run requires `Dump.program (Load.decProgram e) = e` structurally (§3.6). Residual trust: the two encoders `ExportSexp` and `Dump` map corresponding constructors to the same tags (a reviewed table). A systematic, consistent swap in both would not be seen by the round trip; the end-to-end AST identity with CompCert (§6) and the behaviour comparisons would see it if it changed the code |
| Asm bridge (Lean → OCaml) | none | `lean/exec/AsmDump.lean` (Lean printer, `x86c --asm-out`) + `tools/ImportSexpAsm.ml` (OCaml decoder) | **extra**. Fail-closed: each run requires `ExportSexpAsm (import e) = e` structurally; CompCert's own Asm exports round-trip byte for byte (`asm2s-x86 -roundtrip`, every `--ast --printer ocaml` run); negative tests in `tools/e2e-bridges.sh`. Residual trust: `AsmDump` and `ExportSexpAsm` encode corresponding constructors alike, the same kind of correspondence as for Csyntax. `asmcompare` decodes CompCert's export with `AsmLoad`, so it checks that `AsmLoad`/`AsmDump` agree with `ExportSexpAsm`'s tags on every instruction the corpora use; a consistent tag mismatch between the two encoders would still not be seen. The per-run checks compare trees, so the text codecs are outside them: Lean `Sexp.parse` vs `ExportSexp.str` on the Csyntax side, `renderSexp` (x86c) vs `ImportSexpAsm.parse_string` on the Asm side (reviewed: the same escapes) |
| atom table for the printer | in-process C2C tables | in-process C2C tables of `asm2s-x86`'s own front-end run, tied to x86c's input by the Csyntax identity check | shared (the `-atoms` side channel is used only by the Lean printer) |
| driver | `driver/Driver.ml` (OCaml), one process | `X86C.lean` (load with the Csyntax round trip, compile, dump, optional Lean printer) + `asm2s-x86`'s driver (OCaml), and the shell wiring of five processes (`csyntax2sexp-x86`, `cpass2sexp-x86 -inline-candidates`/`-ltl`, `x86c --asm-out`, `asm2s-x86`) in `tools/e2e.sh` and `tools/e2e-libs.sh`, or in one command, `tools/x86c-ocaml.sh [flags] foo.c -o foo.s` | **extra**: the wiring. A wrong certificate is refused by the validator (allocation) or harmless (inlining choices); a wrong Csyntax/atom-table pairing is refused by the Csyntax identity; a dump from another x86c run is refused by the digest (§3.5). Left: the scripts pass the right flags and files |
| Asm expansion and printing | `Asmexpand`, `PrintAsm`, `TargetPrinter` (OCaml) | the same OCaml code (§3.5) | shared |
| assembler, linker, runtime | `gcc -c`/GNU as, `ld`, `libcompcert.a`, glibc | the same (same commands) | shared |
| proof checking | Rocq kernel | Lean kernel (and `leanchecker` replay) | comparable |
| from proved definitions to running code | Rocq extraction + `ocamlopt` + OCaml runtime | the Lean compiler (to C, then clang) + Lean runtime (C/C++, GMP, mimalloc); the `@[extern]` primitives of Lean core (`Nat`, `Int`, `Array`, `String`, `Float`, `UInt64`, ...) are trusted to implement their logical definitions | comparable in kind: both are large unverified compilers and runtimes. Lean has no separate extraction step; `@[extern]` is the analogue of extraction directives. The port itself uses no `@[extern]`/`@[implemented_by]` |
| floating point in the compiler (compile-time evaluation: constant propagation, conversions of constants) | Flocq in Rocq, proved against a real-number specification of IEEE 754; extracted, computed exactly on `Z` | `CFloat`/`CFloat32` (`CompCert/lib/Floats.lean`) store bit patterns; NaN results, negation, absolute value, comparisons, float-to-integer truncation and the single/double conversions are bit-level Lean code; the arithmetic and integer-to-float conversions call Lean's `Float`/`Float32`, defined in the logic by Lean core's IEEE model (see below) | **extra**: see below |

### Floating point on the Lean side

Which operations go through Lean's `Float`/`Float32`:
- `CFloat.add`, `sub`, `mul`, `div` (except `mul` by exactly 2.0, defined as
  `add x x`, and `div` by a power of two with an exact inverse, defined as
  `mul` by the inverse), `sqrt`;
- `ofInt` (except 2), `ofIntu`, `ofLong`, `ofLongu`;
- `CFloat32.add`, `sub`, `mul`, `div`, `ofInt`, `ofLong`, `ofLongu`.

Everything else is bit-level Lean code:
- NaN results, negation, absolute value, comparisons, float-to-integer
  truncation, `exactInverse`;
- since `scm/port-e2e2` (maintainer decision), the single/double
  conversions on non-NaN values: `toSingleBitsNonNaN`, which rounds to
  nearest with ties to even and overflows to infinity, and
  `ofSingleBitsNonNaN`, which is exact;
- by extension `CFloat32.ofIntu` and the float32-to-integer conversions,
  which go through them.

What that means, in Lean 4.33.1:
- **In the logic**, `Float.add`, `sub`, `mul`, `div`, `sqrt`, `ofBits`,
  `toBits`, `ofNat`/`ofInt` (through `ofScientific` and `UInt64.toFloat`) and
  their `Float32` counterparts are definitions over Lean core's own IEEE
  model (`Float.Model`, `Init/Data/Float/Model`, pure Lean).
- The kernel therefore evaluates every float operation of the port: `decide
  +kernel` proves `(CFloat.add 0.1 0.2).bits = 0x3fd3333333333334`, and the
  kernel stage of the oracle below covers all 31 operations.
- **No float operation of the semantics is opaque.** Before `scm/port-e2e2`,
  `toSingle`/`ofSingle` called `Float.toFloat32`/`Float32.toFloat`, which are
  `opaque` in Lean core (no model). Those conversions were therefore
  uninterpreted in proofs; they are now defined by the bit-level code above.
  No theorem statement changed: declaration hashes of the whole port were
  compared.
- The semantics thus defines float results, as CompCert's does, but through
  Lean core's model and the port's bit-level code rather than Flocq. Neither
  is proved here against an independent IEEE specification.
- **At run time** (x86c's compile-time constant folding, the interpreter),
  most model-backed functions are `@[extern]` C primitives (`double`/`float`
  arithmetic compiled by clang with SSE2, libm `sqrt`). Lean trusts them to
  agree with the model, and with the hardware that runs the compiled
  program.
- The integer-to-float conversions are the exception. `Float.ofInt` and
  `Float32.ofInt` (through `ofNat` and `ofScientific`) are not extern:
  - below 2^53 (binary64) or 2^23 (binary32) in magnitude, they call the
    extern `UInt64.toFloat`/`toFloat32`;
  - above, they run Lean core's pure-Lean `Float.Model.ofScientific`,
    compiled by the Lean compiler, which is then the trusted element for
    those cases.
- The oracle's runtime stage runs under `lake env lean --run`, i.e. the
  interpreter calling the runtime's compiled primitives. The compiled x86c
  inlines the same C primitives from `lean.h`.
- `x86/Op.lean` (x86 NaN variants of the arithmetic) uses the same
  model-backed operations.
- **Compared with CompCert**, the extra trusted elements are:
  - Lean core's `Float.Model` and the port's bit-level conversions as the
    definition of IEEE 754 (CompCert's Flocq is proved against real
    arithmetic);
  - agreement between the Lean runtime's float primitives and that model.

  The hardware's IEEE arithmetic for operations executed at run time is
  trusted on both sides.

Reductions:

| element | done | possible next step | cost |
|---|---|---|---|
| runtime float primitives vs IEEE | `tools/floatopscheck.sh` (`ONLY=floatops` in `testall.sh`): 594,861 cases, port on the Lean runtime vs CompCert's extracted Flocq, bit for bit: 0 mismatches. The cases are edge values crossed with each other, fixed-seed random values, and targeted conversions (doubles over the binary32 subnormal, normal and overflow ranges with their rounding boundaries, binary32 subnormals); they cover every operation above at both widths, plus the bit-level ones | more random cases (cheap; about 20 s per 600,000 cases) | minutes |
| Lean core's `Float.Model` and the bit-level code vs IEEE | the second stage of `floatopscheck.sh` checks a sample (every 100th case: 5,967 cases in 31 operations, all of them) with `decide +kernel`, i.e. through the definitions the theorems are about, against Flocq: 0 mismatches | larger samples (about 10 s per 1,000 cases) | minutes |
| model instead of Flocq | — | a pure-Lean softfloat inside the port, or a proof that `Float.Model` and the conversions meet an IEEE specification (Flocq-scale) | 1–2 agent-days without proofs; weeks with |
| bridges | per-run round trips, corpus-wide validation, negative tests | generate each encoder pair (`ExportSexp`/`Dump`, `ExportSexpAsm`/`AsmDump`) and the decoders from one constructor table, so that the correspondence is by construction | 1–2 days |

### Other configurations

- **Lean printer** (`--printer lean`, the default of `x86c`): replace the
  shared OCaml expansion and printer by `lean/exec/X86AsmPrintELF.lean` (a
  line-by-line port, untrusted) and the `-atoms` side channel. In native mode
  its output is byte-identical to CompCert's printer on every corpus.
- **Interp mode** (the Csyntax the theorem is about for programs that call
  `printf`): `printf` is `Pbuiltin (EF_external "printf")`. Only the Lean
  printer prints it (a call bridge that saves the caller-saved registers);
  it has no CompCert counterpart, so this bridge is an extra untrusted
  element of interp-mode binaries. In native mode a call to `printf` is
  stuck in `Csem`, so the theorem says nothing past such a call. The
  library units of §6 call no variadic function: their Csyntax, and hence
  their code, is the same in both modes.
