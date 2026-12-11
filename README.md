# lean-compcert

A Lean 4 port of CompCert 3.17 (Lean core only, no external dependencies): the CompCert C
semantics, its reference interpreter, and the full compilation chain down to x86-64 assembly with
its proof of semantic preservation.

Each Rocq file `<dir>/<F>.v` of CompCert's x86-64 configuration has a corresponding Lean file
`CompCert/<dir>/<F>.lean` mirroring its declarations, names, statements, and order
([`docs/mirror/`](docs/mirror/)). For the design method, theorem meanings, trust boundary, and
validation strategy, see [DESIGN.md](DESIGN.md).

**Related repositories:** [facebookresearch/proofcert](https://github.com/facebookresearch/proofcert)
(C verification core) and [facebookresearch/code-proof](https://github.com/facebookresearch/code-proof)
(coding-agent verification skill).

## Main theorems

All of them are proved without `sorry`, project axiom or native decision procedure;
`#print axioms` shows only `propext`, `Classical.choice` and `Quot.sound` (`tools/proof-audit.sh`
checks the list `tools/mirror/proof-audit.tsv`).

**CompCert's theorems, in Rocq's form** (`CompCert/driver/Compiler.lean`, `Complements.lean`). They
hold for every value of the extraction parameters `O : Compiler.Oracles`. These parameters are the
pass-selection flags, the first unused identifier, switch compilation, the if-conversion heuristic,
the branch-prediction heuristic, the inlining analysis, the register allocator and the block
enumeration. The `Compopts` flags read inside the passes are constants at their `-O` values
(`docs/mirror/ADAPTATIONS.md` §5). The theorems are:

- `Compiler.transf_c_program_correct`: if `transf_c_program O p = OK tp`, then
  `backward_simulation (Csem.semantics S p) (Asm.semantics S tp)` (Rocq's `Prop` record, with
  `bsim_public_preserved`);
- `Compiler.separate_transf_c_program_correct`: separately compiled units link, and the linked Asm
  program is in backward simulation with the linked C program;
- `Complements`: preservation of behaviours (`transf_c_program_preservation`,
  `transf_c_program_is_refinement`, `bigstep_cstrategy_preservation`,
  `transf_c_program_preserves_spec`, ...) and their separate-compilation versions.

Their hypotheses: `0 < O.first_unused_ident ()` (identifiers are positive, see below) and three
properties of the external-call specification `S : ExtSpec` (CompCert's `Parameter
external_functions_sem` and its axioms): `S.Properties`, `S.SingleEvents`, `S.ReceptiveDeterminate`.

**The certified compiler `x86c`** (`CompCert/lean/exec/X86Certificate.lean`):

```lean
theorem compileCorrect (S : ExtSpec) (hS : S.Properties)
    (externalSingleEvents : S.SingleEvents)
    (externalReceptiveDeterminate : S.ReceptiveDeterminate)
    (source : Load.LoadedProgram) (certificate : ExactCertificate)
    (target : Asm.program)
    (hfirst : 0 < source.firstUnusedIdent)
    (hcompile : compile source certificate = .OK target) :
    Smallstep.backward_simulation (Csem.semantics S source.prog)
      (Asm.semantics S target)
```

`compile` is `Compiler.transf_c_program` with the oracles supplied by an untrusted certificate
(CompCert's inlining candidates and register allocation, the latter checked by the proved
validator of `backend/Allocation`; the block enumeration is the Lean port of CompCert's heuristic). The hypotheses are satisfiable:

- `hfirst` holds for every program decoded by `Load` (`X86Certificate.loadString_sideConditions`)
  and is checked again at run time by `compileChecked`, the entry point of `x86c`
  (`compileCheckedCorrect` has no program-side hypothesis);
- the three `ExtSpec` hypotheses are jointly satisfiable
  (`EventsDeterminacyWitness.hypotheses_satisfiable`, also with an input external:
  `hypotheses_satisfiable_with_input`); they are defined in
  `CompCert/lean/support/ExtSpecHypotheses.lean` (text unchanged by the mirror refactor) and implied
  by Rocq's `extcall_properties` (`lean/support/EventsPropertiesBridge.lean`).

`compileCorrectOfLoad` (hypothesis: the source was decoded by `Load`) and `compileCheckedCorrect`
(hypothesis: `compileChecked` succeeded) state the same Rocq `backward_simulation` with no
program-side hypothesis.

**The interpreter.** `Cexec` (`cfrontend/Cexec.lean`) is CompCert's reference interpreter, proved
against the relational semantics `Csem` (`Cexec.do_step_sound`, `do_step_complete`,
`step_expr_sound`, ...).

## Layout

| path | content |
|---|---|
| `CompCert/{lib,common,cfrontend,backend,x86,x86_64,driver}/` | the mirror files, one per Rocq file (139, 5 of them stubs by design) |
| `CompCert/lean/exec/` | Lean-only executable code: s-expression codecs and loaders, printers, the interpreter driver, `SwitchCompile` (port of `Switchaux.ml`), the certificate consumer `X86Certificate` and `compileCorrect`, the composite-environment check `CompositeEnvWf` |
| `CompCert/lean/support/` | Lean-only proof support: the `compileCorrect` hypotheses and their consequences, positivity invariants, satisfiability witnesses (see docs/mirror/ADAPTATIONS.md §8.2, §9) |
| `CompCert.lean` | library root; the tests check that every module under `CompCert/` is reachable from it |
| `Main.lean`, `X86C.lean` | roots of the executables `interp` and `x86c` |
| `Test/` | Lean tests and examples (library `Test`) |
| `tools/` | CompCert exporters, per-pass oracles, differential harnesses, test tiers (`tools/tiers/`), mirror metrics (`tools/mirror/`), kernel replay, cold build |
| `tests/` | local corpora and discrepancy registers |
| `docs/` | `E2E.md` (Asm to binary, e2e harness); `mirror/` (conventions, reading guide, adaptations, exceptions, status) |

## Build

All commands run from the repository root. The Lean build needs nothing else. The mirror metrics
read the CompCert 3.17 sources from the release archive `v3.17.tar.gz` at the root, which is not
shipped here: `curl -LO https://github.com/AbsInt/CompCert/archive/refs/tags/v3.17.tar.gz`.

```sh
lake build                    # library CompCert, executables interp and x86c
lake build CompCert interp x86c Test
./tools/proof-audit.sh        # axioms of the main theorems, absence of holes
```

A warm build only rebuilds what changed; never delete `.lake/`. `tools/cold-build.sh` times a cold
build in a throwaway copy of the directory. `lake env lean CompCert/<dir>/<F>.lean` elaborates one
file against the built imports.

To install the isolated x86-64 CompCert reference and its exporters (needed by the oracles and the
e2e tests):

```sh
./tools/build-x86-reference.sh
```

It is placed under `.lake/compcert-x86` without modifying the source CompCert checkout;
`COMPCERT_SOURCE`, `COMPCERT_X86` and `JOBS` select the source, the destination and the
parallelism.

## Tests and gates

| command | cost (warm) | content |
|---|---|---|
| `tools/tiers/t0.sh` | ≈ 30 s | build, reachability, proof audit, pass matrix, a 20-program sub-corpus through every per-pass checker, the interpreter and the e2e chain |
| `tools/tiers/t1.sh` | ≈ 7 min | every check of `tools/testall.sh` on the full corpora (21 passes on 93 programs, 3 e2e modes on 125 programs, ccregression, floats, ...) |
| `tools/tiers/t2.sh` | ≈ 7 min | T1 with canonical traces, all e2e libraries, CompCert's `test/regression`, and `declhashes` (statements unchanged up to the rename map) |
| `tools/mirror/check-gates.sh [--declhashes]` | ≈ 8 min | merge gates: build, holes, modules table, T0, T1, axioms, mirror metrics (no regression), stale markers, compile times |
| `tools/replay-kernel.sh -j 8` | ≈ 30 s | re-checks every declaration of the library and of both executables with the Lean kernel (`leanchecker`, one process per module) |
| `tools/testall.sh` | ≈ 30 min | the sequential suite (`ONLY=...`, `FAST=1`, `STRICT=1`) |

The tiers are described in [tools/tiers/README.md](tools/tiers/README.md), the gates and metrics in
[tools/mirror/README.md](tools/mirror/README.md). `STRICT=1` makes the absence of an oracle or of an
external corpus fatal. The output of the tiers, not numbers copied into documents, is the
authoritative quantitative status.

CompCert-small-tests stays in its own repository under its own licence:

```sh
source tools/compcert-env.sh
git -C "$COMPCERT" submodule update --init test
# or: export COMPCERT_TESTS=/path/to/CompCert-small-tests
```

## Interpreter

The C text is parsed by the CompCert front end, then exported as a `Csyntax` AST:

```text
foo.c -- cparser + C2C + csyntax2sexp --> foo.sexp
foo.sexp -- interp --------------------> output, events and trace
```

```sh
source tools/compcert-env.sh
./tools/build-exporter.sh
tools/csyntax2sexp -o foo.sexp foo.c
.lake/build/bin/interp -trace foo.sexp
```

`interp` accepts `-quiet`, `-trace`, `-random`, `-all` and `-fuel N`. The C parser is not ported: the
theorems start from the loaded `Csyntax` AST. Known divergences of the interpreter have a detector
and a checked prediction ([tests/divergent/README.md](tests/divergent/README.md)).

## x86-64 compilation with CompCert certificates

`x86c` starts from the same `Csyntax` AST, consumes the inlining decisions and the allocated LTL
program from CompCert, then produces GNU assembly:

```sh
source tools/compcert-env.sh
export COMPCERT_CONFIG="$COMPCERT/compcert.ini"

tools/csyntax2sexp-x86 -fall -o foo.csyntax.sexp foo.c
tools/cpass2sexp-x86 -fall -inline-candidates -o foo.inline.sexp foo.c
tools/cpass2sexp-x86 -fall -ltl -o foo.ltl.sexp foo.c
tools/cpass2sexp-x86 -fall -atoms -o foo.atoms.sexp foo.c   # optional

.lake/build/bin/x86c \
  foo.csyntax.sexp foo.inline.sexp foo.ltl.sexp foo.s [foo.atoms.sexp]
```

The certificate producer is untrusted: the theorem holds for any inlining choice, and every LTL
function is checked by the proved allocation validator before it enters the pipeline. The optional
atom table (static, inline, alignment and section of each global) is read only by the untrusted
assembly printer ([docs/E2E.md](docs/E2E.md) §3). `x86c ... --asm-out ASM.sexp` writes the Asm AST
the theorem is about.

### End-to-end tests

`tools/e2e.sh` compiles each C program with `ccomp -S` and with `x86c`, links both `.s` files with
the same `gcc` and `libcompcert.a`, runs both and compares exit status, stdout and stderr; it also
compares the two `.s` files and, with `--ast`, the two Asm ASTs (identical on every program of every
corpus). With `-m native` both compilers start from the same Csyntax and the port's assembly is
byte-identical to `ccomp -S`'s except for the header comment. The classified, non-failing
differences are `nondeterministic` (undefined behaviour the reference does not reproduce) and
`address-diff` (programs printing `%p`). Details, the Asm-to-binary path and the harness:
[docs/E2E.md](docs/E2E.md).

```sh
./tools/e2e.sh                            # interp mode: the Csyntax of the theorem
./tools/e2e.sh -m native --identical-asm  # both compilers from the same Csyntax
./tools/e2e.sh -m native --ast --printer ocaml --identical-asm
./tools/e2e-libs.sh all                   # 8 library units + native drivers (slow)
```

Corpus documents: [tests/x86-frontend.md](tests/x86-frontend.md),
[tests/clight/README.md](tests/clight/README.md), [tests/divergent/README.md](tests/divergent/README.md).

## Reading the port against CompCert

- [docs/mirror/READING.md](docs/mirror/READING.md): how to compare a Lean file with its Rocq file,
  with worked examples;
- [docs/mirror/CONVENTIONS.md](docs/mirror/CONVENTIONS.md): the binding transcription rules;
- [docs/mirror/ADAPTATIONS.md](docs/mirror/ADAPTATIONS.md): every systematic difference
  (representations, positivity premises, extraction parameters, Lean-only modules, trusted
  definitions and their equivalence evidence);
- [docs/mirror/EXCEPTIONS.md](docs/mirror/EXCEPTIONS.md): the declarations not ported, renamed, or
  with another body;
- `docs/mirror/STATUS.md` (generated by `tools/mirror/status.py`): per-file coverage and order.

## Limitations

- The theorems start from the `Csyntax` AST: the C parser, the preprocessor, the Asm printer, the
  assembler, the linker and the loader are outside them. That compilation succeeds for a given
  program is shown by the e2e campaigns, not by a proof.
- The faithfulness of the Rocq→Lean transcription is supported by the mirror (side-by-side review),
  the oracles and the equivalence evidence for the changed trusted definitions
  (docs/mirror/ADAPTATIONS.md §9), not proved in a meta-system.
- Only the x86-64 System V target with the tested options (CompCert 3.17 `-O`) is closed end to end;
  `x86c` compiles one whole program, although separate compilation is proved
  (`separate_transf_c_program_correct`).
- The certificate generator remains CompCert: Lean does not reimplement the register allocator or
  the inlining heuristic; their outputs are validated or covered by the theorem.
- As in CompCert, external functions and inline assembly are abstract (`ExtSpec`) and their
  properties are hypotheses, not axioms. No concrete `ExtSpec` with libc functions is provided: the
  witnesses in `lean/support/EventsDeterminacyWitness.lean` are a specification without externals and
  one with a `getchar` that may return any `int`. Receptiveness requires every external whose event
  records a result (`getchar`, but also `putchar` or `printf`, which record their return value) to
  accept every valid result of that type; a specification that fixes those results (such as the
  verifier's libc specifications) does not satisfy `S.ReceptiveDeterminate` (DESIGN §2).
- `positive` is `Nat`: statements that would be false at `0` carry a premise `0 < x`, and a few
  executable definitions test `0` explicitly (`docs/mirror/ADAPTATIONS.md`, `EXCEPTIONS.md`).

## License

This repository is a derivative of CompCert 3.17, distributed under CompCert's INRIA Non-Commercial License Agreement only. Files derived from CompCert's dual-licensed `lib/` and `common/` modules retain their verbatim upstream headers; this repository exercises and distributes the whole under the INRIA Non-Commercial License Agreement. See [LICENSE](LICENSE) and [NOTICE](NOTICE).
