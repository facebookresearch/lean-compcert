# LeanifiedCompCert: design and assurance method

"LeanifiedCompCert" is this document's name for the CompCert port: directory `compcert-port/`, Lake
package `compcertlean`.

This document is the architectural reference of the project. The `README.md` remains the
practical entry point; the documents under `tests/` describe only particular
corpora or protocols.

## 1. Goal and scope

LeanifiedCompCert ports to Lean 4 a CompCert 3.17 chain complete enough
to formally relate the semantics of CompCert C to that of
x86-64 assembly:

```text
C text
  │  CompCert cparser + C2C, outside the theorem
  ▼
Csyntax / Csem
  ├── Cexec: executable interpreter, proved correct with respect to Csem
  │
  └── SimplExpr → Clight1 → SimplLocals → Clight2
      → Csharpminor → Cminor → CminorSel → RTL
      → LTL → Linear → Mach → x86-64 Asm
```

The main result is of the same kind as `compiler_correct` in CompCert:
if the complete translation succeeds, the `Csem` semantics of the source program
is in backward simulation with the `Asm` semantics of the produced program. The
corollaries carry this simulation over to CompCert's four complete behaviours:
termination, silent divergence, infinite reaction and error.
For a safe source program, one obtains equality of behaviours rather
than just the improvement relation.

The formal starting point is a `Csyntax` AST, not a C file. The parser,
the preprocessor, the assembler, the linker and the system loader are
therefore not part of the current theorem. The certified chain `compileCorrect` is a
whole-program transformation; Rocq's separate-compilation theorem
(`Compiler.separate_transf_c_program_correct`, linking in Lean's `common/Linking.lean`) is
proved too, but the system linker is not modelled.

The end-to-end target is `x86_64-linux`, System V ABI: the `Csem → Asm`
theorem, `x86c` and the backend oracles are about x86-64. The result must not
be presented as architecture-independent.

## 2. Design principles

### Faithfulness before idiomatic rewriting

The port is a *mirror* of the Rocq sources: each Rocq file `<dir>/<F>.v` of the x86-64
configuration has one Lean file `CompCert/<dir>/<F>.lean` with the same comments,
declarations, names, statements and order; only proof scripts differ. This makes
side-by-side review practicable and limits translation errors. The rules are
`docs/mirror/CONVENTIONS.md`, the reader's guide is `docs/mirror/READING.md`, and every
departure is recorded: systematic ones in `docs/mirror/ADAPTATIONS.md`, single
declarations (not ported, renamed, or with another body) in `docs/mirror/EXCEPTIONS.md`.
Material with no Rocq counterpart lives only under `CompCert/lean/` (`exec/`: executable
tools; `support/`: proof support).

Representations sometimes differ (maintainer decisions): machine integers are `BitVec`s,
`positive` is `Nat`, floats are IEEE bit patterns; the Rocq API (names and lemmas) is
layered on top. Rocq's proof fields of `mem`, `composite`, `program`, `Genv.t` and `Senv.t`
are Lean `Prop` fields, as in Rocq. These differences never become implicit hypotheses:
a statement that would be false at `0` because `positive` is `Nat` carries an explicit
premise `0 < x`, and the positivity of blocks, registers and nodes is established in the
state relations or in Lean-only lemmas (`lean/support/*Positive*`).

### One executable definition and its local theorem

Each pass is handled as a unit:

1. port its ASTs and auxiliary functions;
2. port its executable transformation, including its errors;
3. state the relation between source and target states;
4. prove the local simulation theorem;
5. only then compose this pass into the global pipeline.

The public pipeline does not accept a "proof that the pass is correct" supplied by
the caller. It invokes the concrete theorems of the repository. This prevents an
end-to-end statement from being true only because its conclusion was
reintroduced as a parameter.

### Respecting the direction of simulations

Simulations are not made artificially uniform. The relation
`Csem → Cstrategy` is a backward simulation, whereas the compilation
passes are naturally proved as forward simulations:

```text
BackwardSimulation  Csem      Cstrategy
ForwardSimulation   Cstrategy Clight1
ForwardSimulation   Clight1   Clight2
ForwardSimulation   ...       Asm
```

A backward simulation followed by a forward simulation does not compose
directly. Like CompCert, the project goes through the atomic semantics,
uses the strong receptiveness of the source and the determinism of the target, then
converts the forward suffix into a backward simulation. The necessary hypotheses
remain visible: `S.SingleEvents` and `S.ReceptiveDeterminate` are not
improperly derived from the memory properties of `ExtSpec`.

Receptiveness and determinacy are those of CompCert, stated up to
`match_traces` (`Events.match_traces`): two steps from the same state may emit
different traces when an input (a volatile load, an external call) returns
another valid value of the same type. `common/Smallstep.lean` is Rocq's
`Smallstep.v`: `semantics` carries its `symbolenv`, `forward_simulation`
carries `fsim_public_preserved`, and `receptive`, `determinate`,
`strongly_receptive`, `atomic` and `forward_to_backward_simulation` are
Rocq's. The external-call properties are CompCert's
`external_call_receptive`/`external_call_determ`, proved for the builtins and
assumed of the two opaque semantics of `S` through
`ExtSpec.ReceptiveDeterminate`, as CompCert assumes them in
`extcall_properties` (`lean/support/ExtSpecTraceProps.lean` derives Rocq's
statements from it).

An exact-trace variant of the same theory (`Smallstep.Exact`: trace equality
instead of `match_traces`) was kept in `lean/support/SmallstepExact.lean` until
commit bf5914d1b and deleted on 2026-12-08 (maintainer decision: it had no user
in the port and will live in the verifier, which needs it with a determinacy
hypothesis restricted to its own programs). It cannot serve CompCert's theorem:
exact-trace determinacy of all external calls at all environments,
`ExternalCallDeterminate S`, is false for every `S` (`externalCallDeterminate_false`,
`lean/support/ClightDeterminacy.lean` at bf5914d1b). The backward theorems assume
`S.ReceptiveDeterminate`, which is satisfiable, also by an input external such
as `getchar` (`lean/support/EventsDeterminacyWitness.lean`).

Receptiveness, as in CompCert, requires every external call whose event
records a result to accept any valid result of that type: `match_traces`
lets the result of a syscall event vary, whether the call is an input
(`getchar`) or an output that reports a value (`putchar`, `puts`, `printf`
record their return value). A specification that fixes or restricts such
results, like the verifier's `LibcSpec.libc` (getchar returns EOF or
0..255) and `LibcSpec.libcNoInput` (putchar records `EVint 1`, puts and
printf the byte count), does not satisfy `S.ReceptiveDeterminate`, so the
backward theorems cannot be instantiated with it directly. The faithful
route, a possible future track, is CompCert's reading of the environment as
a filter on traces: a receptive variant `libcR` whose entries accept any
result of their type in the event (same memory effect), proved to satisfy
the three hypotheses; the identity `libc.sem = libcR.sem ∩ Allowed(event)`
together with the existence of an allowed result whenever `libcR` can step;
a transfer of behaviours (`Behaves L(libc) b ↔ Behaves L(libcR) b ∧
Allowed(trace b)` for Csem and Asm); then `compileCorrect` at `libcR`
gives the compiler theorem for `libc`.

### Keeping non-semantic choices out of the trusted base

Some decisions improve the code without being necessary for its correctness:
inlining policy, register allocation, block order. They can
be produced by unverified code if the certified consumer handles them
in one of the following ways:

- the theorem holds for every choice, as for the set of inlining
  candidates;
- the choice is checked by a proved validator, as for RTL→LTL allocation;
- a validation failure stops compilation.

This separation makes it possible to mimic CompCert's choices without adding its
extracted heuristic to the trusted base.

## 3. Semantics and interpreter

`cfrontend/Csem.lean` is the relational semantics of `Csem.v`, and
`cfrontend/Cexec.lean` the reference interpreter of `Cexec.v` with its
correctness proof (`do_step_sound`, `do_step_complete`): every computed step
is a step of the semantics, and every possible semantic step is discovered by
the interpreter, under the same hypotheses on external calls as in CompCert.

The external world is not hidden in a global constant: `ExtSpec`
groups the external-call oracles and their laws. Proofs that need
additional properties request them explicitly. This discipline
makes it possible to distinguish:

- the semantics of the language;
- a concrete realisation of `printf`, `malloc`, volatile accesses, etc.;
- the properties required for simulation or determinism.

Infinite behaviours are represented coinductively, as in
CompCert. The simulations carry complete behaviours, and not
only terminating executions. The interpreter is an executable tool; the
proof is about the transition relation and does not depend on a fuel
bound used by the driver.

## 4. Composition of the compiler

### Front-end down to RTL

`SimplExpr` extracts the effects of expressions and produces `Clight1`.
`SimplLocals` moves variables whose address is not taken into
temporaries and produces `Clight2`. Both Clight semantics are kept
because they correspond to the two parameter conventions present
in the CompCert proof.

The pipeline continues with:

```text
Clight2 --Cshmgen--> Csharpminor --Cminorgen--> Cminor
         --Selection--> CminorSel --RTLgen--> RTL
```

The whole pipeline, its relational specification `match_prog` and the
semantic-preservation theorems are in `driver/Compiler.lean`, the mirror of
CompCert's `driver/Compiler.v` (`transf_c_program`, `transf_c_program_match`,
`cstrategy_semantic_preservation`, `c_semantic_preservation`,
`transf_c_program_correct`, `separate_transf_c_program_correct`); the
behaviour corollaries are in `driver/Complements.lean`.

### x86-64 backend

The executable order is fixed in `driver/Compiler.lean` (`transf_rtl_program`)
as in `driver/Compiler.v` of CompCert 3.17:

```text
RTL
 → Tailcall → Inlining → Renumber → Constprop → Renumber
 → CSE → Deadcode → Unusedglob
 → Allocation → LTL → Tunneling → Linearize
 → CleanupLabels → Debugvar → Stacking → Mach → Asmgen → x86-64 Asm
```

Rocq's extraction parameters that the pipeline reads (the pass-selection
flags of `Compopts.v`, `first_unused_ident`, `compile_switch`,
`if_conversion_heuristic`, `more_likely`, `inlining_analysis`, `regalloc`,
`enumerate_aux`) are the fields of the structure `Compiler.Oracles`, so every
theorem of `Compiler.lean` and `Complements.lean` holds for every value of
them, as in Rocq. The `Compopts` flags read inside the passes
(`optim_for_size`, the float-constant and `va_strict` flags, `debug` in
SimplLocals) are constants with their `-O` values, and the theorems hold at
those values (`docs/mirror/ADAPTATIONS.md` §5). `x86c` sets the flags to the values
of the CompCert 3.17 oracle (`-O`); it does not claim to reproduce all the
combinations of the `ccomp` command line.

`Compiler.transf_c_program_correct` composes the forward simulations of all
these passes (Rocq's Prop `forward_simulation`, with `fsim_public_preserved`)
and converts them to Rocq's `backward_simulation` from Csem to Asm, as
CompCert does; `driver/Complements.lean` gives its consequences on
behaviours.

## 5. Inputs coming from CompCert and certificates

### Csyntax boundary

The project does not reimplement the roughly 13,000 lines of CompCert's C
preprocessor, parser and elaborator. `csyntax2sexp` runs `cparser + C2C`
and serialises the `Csyntax` AST. Lean reloads this representation losslessly:
integers use their unsigned representative and floats their IEEE
bit pattern.

The header contains `first-unused-ident`. This value depends on the OCaml
atom table and cannot be reconstructed from the AST alone. Supplying it
allows `SimplExpr` to create exactly the same temporary identifiers
as CompCert. It is part of the loaded input, not of a global state.

### x86 certificate consumer

`x86c` receives four paths, plus an optional atom table read only by the
printer:

```text
x86c SOURCE.csyntax.sexp INLINE-CANDIDATES.sexp ALLOCATION.ltl.sexp OUTPUT.s [ATOMS.sexp]
```

The exact-CompCert certificate contains:

- the set of functions chosen by the inlining policy;
- the LTL program proposed by CompCert's register allocator.

The certificate producer is untrusted. The inlining choices are covered
by a parametric theorem (the field `inlining_analysis` of the oracles). For
each function, the LTL candidate is returned by the oracle `regalloc` of
`Allocation.transf_program`, whose validator and theorem are in Lean. Modifying, permuting or associating the certificate with another program must
therefore lead either to a still-valid candidate or to a rejection — never to
the loss of the theorem.

`X86Certificate.compileCorrect` directly concludes:

```text
backward_simulation (Csem.semantics S source)
                    (X86_64.Asm.semantics S target)
```

(CompCert's record, a `Prop`, with `bsim_public_preserved`) from the success
of `compile` and the usual public hypotheses; it is
`Compiler.transf_c_program_correct` applied to the certificate's oracles
(`compileCorrectOfLoad` and `compileCheckedCorrect` state the same `Prop`;
the port's earlier Type-valued record was removed with
`lean/support/SmallstepRecords` on 2026-12-08). Its
program-side hypothesis `hfirst : 0 < firstUnusedIdent` holds for every
program decoded by `Load` (`loadString_sideConditions`) and is checked
again by x86c, which calls `compileChecked`; `compileCheckedCorrect` has
no program-side hypothesis.
Its `ExtSpec` hypotheses (`S.Properties`, `S.SingleEvents`,
`S.ReceptiveDeterminate`) are jointly satisfiable
(`EventsDeterminacyWitness.hypotheses_satisfiable`, §2). `x86c ...
--asm-out ASM.sexp` writes that `target` (the Asm AST the theorem is about)
in the canonical `AsmDump` format, for the printer-free comparison with
CompCert and for CompCert's own printer (docs/E2E.md §3.5); x86c also
rejects a Csyntax input whose decoding does not re-encode to the same
s-expression. There is
no standalone certificate-generation mode in Lean: for now,
CompCert produces them and Lean consumes them.

## 6. Differential validation strategy

The proof and the tests answer two different questions:

- the proofs relate the Lean definitions for all executions that
  satisfy their hypotheses;
- the differential tests assess the faithfulness of these definitions to their
  CompCert counterparts on concrete programs.

The Rocq→Lean transcription is not itself proved. It is therefore treated
as an explicit risk and covered by several independent oracles.

### Oracle pyramid

1. **Codec round-trip.** Each AST exported by CompCert is read and then
   re-emitted canonically by Lean. A format problem is separated from a
   pass problem.
2. **Interpreter.** Exit codes, stdout, diagnostics, events and the complete
   sequence of reduction rules are compared with `ccomp -interp`. An
   oracle with a canonical trace disables the ellipses of the OCaml printer.
3. **AST per pass.** Each stable pass, from Clight to Asmgen, receives
   the CompCert snapshot of its input and its result is compared
   structurally with the next snapshot. This decomposition localises the first
   divergence without confusing it with an earlier pass. The matrix
   `tools/x86-pipeline-oracles.tsv` must contain exactly all the passes
   of the pipeline; adding a pass without an oracle makes the tests fail.
4. **Numerical algorithms.** The sensitive operations — floats, NaN,
   comparisons, division reduction — have bit-for-bit campaigns and dedicated
   edge cases.
5. **Native execution.** The assembly files produced by Lean and CompCert are
   assembled and linked with the same GCC and the same runtime library.
   Exit codes, stdout and stderr are compared byte for byte
   (`tools/e2e.sh`, [docs/E2E.md](docs/E2E.md)). When both compilers start
   from the same Csyntax (`-m native`), the `.s` files themselves are
   required to be byte-identical except for the header comment.
6. **Negative tests.** An allocation certificate coming from another
   program must be rejected.

Isolated AST comparisons are preferred whenever exact equality is
expected. On their own, however, they do not prove that their composition
remains identical; the complete path is therefore tested separately. The native
tests also cover the Asm printer and the integration with the system tool,
which are outside the theorem.

<a id="binary-identity"></a>

### Why ELF files are not yet compared byte for byte

It is not the current criterion, but the obstacles are now outside the
verified chain. `Linearize` is Rocq's: the block enumeration produced by the
oracle (a port of CompCert's `Linearizeaux.enumerate_aux`) is checked by
`check_reachable` against Rocq's reachability analysis, so the blocks laid
out, and the dead blocks left by Tunneling that are dropped, are CompCert's
(`tools/linearizecheck.sh` compares Linearize both on the allocated LTL and
after Tunneling).

The remaining differences are in the untrusted layers below the Asm AST
(printer, `printf` compiled as a builtin by the interpreter-mode front end);
they are measured by `tools/e2e.sh` and described in
[docs/E2E.md](docs/E2E.md). A binary-identity requirement would also need a
reproducible link chain. It would complement the execution tests; it would
replace neither the proofs nor all the semantic tests.

### No silent discrepancy

An export error, a differing AST, an omitted program or a new
divergence is a failure. The only accepted interpreter divergences are
classes registered with a detector that is independent of the file name and an
exact prediction of the difference. `tests/divergent/README.md` documents the
current class. A registered case that stops diverging also makes the
test fail, in order to detect a register that has become stale.

`STRICT=1` also turns the absence of an oracle or of the external corpus into a
failure. Without this mode, a missing dependency is reported as a skipped test;
it is never counted as a success.

## 7. Trusted base

### Required for the formal result

- the Lean kernel and the definitions/theorems actually imported;
- the faithfulness of the transcription of the Rocq definitions into Lean;
- the hypotheses explicitly present in the theorem: properties of
  `ExtSpec` (`S.Properties`), single external events (`S.SingleEvents`),
  receptiveness and determinacy of external calls up to `match_traces`
  (`S.ReceptiveDeterminate`), and the positivity of `firstUnused`. The three
  hypotheses on `S` are jointly satisfiable
  (`EventsDeterminacyWitness.hypotheses_satisfiable`) and are defined in
  `lean/support/ExtSpecHypotheses.lean`; the last holds for every program
  decoded by `Load` (`X86Certificate.loadString_sideConditions`) and is
  checked by `x86c` (`compileChecked`).

The trusted definitions, whose faithfulness to Rocq the theorem's meaning
rests on, are those of Csyntax/Csem, Ctypes/Cop, AST, Values,
Memdata/Memtype/Memory, Events, Globalenvs, Smallstep and x86 Asm, with what
they read (x86 Conventions1, Machregs, Stacklayout, `x86_64/Archi`,
lib/Integers, lib/Floats, lib/Coqlib). Where the refactor changed the text of
one of them, a Lean proof related the new definition to its former text; the
proofs formed a chain across files (a copy calls the other files' current
definitions, closed by their own links), with per-file baselines. They were kept
in `CompCert/lean/support/MirrorEquiv/<F>.lean` until commit bf5914d1b
(kernel-replayed with the full gates) and deleted by maintainer decision on
2026-12-08; `docs/mirror/ADAPTATIONS.md` §9 lists the changed definitions per
file and how to retrieve the proofs.

The audit rejects `sorry`, `admit`, project axioms and native decision
shortcuts in the proof layer. `#print axioms` on the end-to-end
results must show only `propext`, `Classical.choice` and `Quot.sound`.

### Outside the trusted base of the theorem

- CompCert used as a test oracle;
- the S-expression exporters and the certificate producer;
- the inlining and allocation heuristics;
- the interpreter and the command-line drivers;
- the expansion and printing of Asm (`lean/exec/X86AsmPrintELF.lean`, which
  follows CompCert's untrusted `Asmexpand`/`PrintAsm`/`TargetPrinter`, or
  CompCert's own OCaml printer applied to the dumped Asm through the
  fail-closed importer `tools/asm2s-x86`), GCC, the assembler, the linker,
  the runtime library and the C library used by the native tests.

[docs/E2E.md](docs/E2E.md) §7 compares, component by component, the
untrusted base of a binary produced by CompCert and by the Lean chain. It
covers the front end, the certificate producers, the s-expression bridges,
the driver, the printer, the toolchain, the proof checker and compiler, and
floating point.

These components can invalidate a test or a concrete execution, but not
the `Csem → Asm` theorem, which stops at the Asm AST. When starting from C
text rather than from an AST, the CompCert front-end naturally becomes a
trusted dependency of that concrete use.

## 8. Workflow for extending the port

Every new pass, option or architecture follows the same order:

1. fix the reference CompCert version and configuration;
2. inventory the Rocq files, the extracted code and the OCaml parameters;
3. port the types and the semantics without premature optimisation;
4. make explicit the invariants that Rocq obtained for free from its types;
5. port the transformation and its error paths;
6. port the local theorem with the same simulation direction;
7. add the codec and the reference snapshot at the exact point of the pass;
8. compare the AST on all accepted corpora and add edge cases;
9. compose the theorem into the higher-level wrapper;
10. add negative tests, the axiom audit and an entry in the matrix;
11. document only new hypotheses or lasting divergences.

One does not move on to the next pass until the current discrepancy is
localised. A discrepancy can lead to fixing the port, strengthening the invariant,
improving the codec or registering an intrinsic divergence; it does not lead
to ignoring the test.

<a id="representation-gaps"></a>

## 9. Known representation gaps

The complete list, with the Lean declarations concerned, is
`docs/mirror/ADAPTATIONS.md`; the main ones:

- `float`/`float32` (`CFloat`, `CFloat32`) store the IEEE bit pattern and use
  native floats only for computation; the Rocq operations are bit-level Lean
  code or Lean's IEEE model (no Flocq). This preserves the sign and payload of
  NaNs. The `Floats.v` theorems that need Flocq's real-number semantics are not
  ported (`docs/mirror/EXCEPTIONS.md`).
- Machine integers are `BitVec`s. `Ptrofs` and `Int64` are both `BitVec 64`
  and are therefore definitionally equal, unlike CompCert's distinct modules.
- `positive` is `Nat`. The key `0`, absent from the Rocq type, is ignored by
  the trees (`PTree.set 0` is a no-op) and rejected by the loader. Rocq
  statements that would be false at `0` carry a premise `0 < x`; a few
  executable definitions test `0` explicitly (Tailcall, Cshmgen's
  `make_funcall`, Inlining's `shiftpos`, NeedDomain's register map).
- The proof fields of `mem`, `composite`, `program`, `Genv.t` and `Senv.t` are
  Lean `Prop` fields, as in Rocq, erased at run time. The pinned hypotheses of
  `compileCorrect` are still stated over the port's earlier relations and the
  predicate `Mem.Wf` (now true of every memory, `Mem.wf_of_fields`), with
  bridges to Rocq's relations (`lean/support/ExtSpecHypotheses.lean`).
- `name_of_function` uses structural equality, for lack of OCaml physical
  equality; this can only affect the printed name of two syntactically
  identical functions.
- The active builtins and conventions are those of x86-64 System V
  (`Archi.win64 = false`). Adding a target requires its own tables,
  conventions, operations, proofs and oracles.
- The backend options read inside passes (`va_strict`,
  `generate_float_constants`, the if-conversion flags) and the relocation
  predicate of Constprop are constants at the tested configuration, not
  parameters.

Three sometimes surprising formatting behaviours are deliberately
faithful to `ccomp -interp`: `%s` ignores width and precision, `%ld` receives a
`Vlong` that this interpreter does not treat as the expected integer, and `%p`
prints `<block+offset>` rather than a native address.

## 10. Acceptance criteria and documentation responsibilities

A change to the main chain is ready when:

- `lake build` builds all reachable modules;
- `tools/proof-audit.sh` passes with no new axiom;
- the pass matrix contains no missing entry;
- the relevant differential oracles pass with no new omission;
- the relevant negative tests fail as expected;
- this document is updated if the trust boundary, the main
  theorem or the method changes.

The documentation is deliberately split as follows:

- `DESIGN.md`: architecture, proof method, trust and criteria;
- `README.md`: current status, installation and commands;
- `docs/mirror/`: the mirror's conventions, reading guide, adaptations,
  exceptions and generated status;
- `tests/x86-frontend.md`: protocol and formats of the x86 snapshots;
- `tests/clight/README.md`: coverage specific to the Clight corpus;
- `tests/divergent/README.md`: specification of the registered divergences.

Test counts change over time and must be copied into the specialised documents
only if they are part of their protocol. The output of
`tools/testall.sh` is the authoritative quantitative status.
