# Mirror conventions: Lean port ⇄ CompCert 3.17 Rocq (DRAFT, frozen by the coordinator after pilot P1b)

Goal: a reader puts `CompCert-3.17/<dir>/<F>.v` next to `CompCert/<dir>/<F>.lean` and sees the same file. Comments,
declarations, names, statements and order are the same; only proof scripts differ, plus the recorded adaptations
(ADAPTATIONS.md) and exceptions (EXCEPTIONS.md).

## 1. Files and directories
- **Mirror directories.** `CompCert/{lib,common,cfrontend,backend,x86,x86_64,driver}/` hold one Lean file
  per Rocq `.v`/`.vp` file of the x86_64 configuration, with the same stem. `.vp` maps to `.lean`. Module name:
  `CompCert.backend.RTLgen`.
- **Stubs.** A Rocq file that is not ported still gets its mirror file, as a stub: the Rocq header comment,
  then a module doc saying why there is no content. Examples:
  - `lib/BoolEqual.lean`: Rocq tactics generating Boolean equalities; Lean derives them (`deriving
    DecidableEq`, `BEq`);
  - `common/Subtyping.lean`: not used on the x86-64 path (no Rocq file of the x86_64 configuration
    requires it).

  The stubs make directory listings identical.
- **Lean-only material** lives only in `CompCert/lean/`:
  - `lean/support/`: proof support with no Rocq counterpart, e.g. positivity invariants (a consequence of
    `positive = Nat`), the exact-trace determinacy variant, satisfiability witnesses, `MirrorEquiv/`
    equivalence proofs (temporary);
  - `lean/exec/`: untrusted executable code: s-expression codecs, printers, Interp, Pretty, SwitchCompile (port
    of `Switchaux.ml`), X86Certificate and `compileCorrect`'s packaging, `x86c`.

  Each file there starts with a module doc saying why it has no Rocq counterpart. A lemma that some pass needs
  and that Rocq states belongs in the Rocq file that states it, never in `lean/`.
- **The old directories** (`Lib/`, `Common/`, `Cfrontend/`, `Backend/`, `Target/`, `Driver/`, `Compiler/`) are
  emptied track by track. A track absorbs the old modules for its Rocq files into the mirror file, then
  deletes them and updates the importers' `import` lines. They disappear at the end of phase 3.
- **Big files.** When a mirror file exceeds the compile-time cap (§8), it keeps every Rocq declaration in
  Rocq order. The long proofs move to `CompCert/<dir>/<F>/<RocqSectionName>.lean`, which the mirror file
  imports, and the mirror file states each such theorem with its full statement, proved by reference.
  Recorded in EXCEPTIONS.md.

## 2. Namespaces and imports (Rocq file = module)
- **One namespace per file.** A Rocq file is a module: `RTLgen.v` defines `RTLgen.transl_expr`. Each Lean file
  wraps its content in `namespace CompCert.<Stem>` (`namespace CompCert.RTLgen`). This is required because
  Rocq reuses the same names in many files (`transl_expr`, `transf_program`, `match_states`,
  `transf_program_correct`, ...).
- **Requires.** Rocq `Require Import A B C.` maps to `import CompCert.<dir>.A ...` plus `open CompCert.A
  CompCert.B CompCert.C` in the same order. Rocq `Require A.` (qualified use) maps to import without open.
- **Name clashes with Lean core.** Exception, recorded in ADAPTATIONS.md: the integer and float modules
  that clash with Lean core names (`Int`, `Int64`, `Byte`, `Ptrofs`, `Float`, `Float32`) are declared at
  `CompCert.Int`, ..., not `CompCert.Integers.Int`. Every file lives under `namespace CompCert.…`, so `Int.add`
  resolves to them first. Do not refer to Lean core's `Int` by the bare name `Int` inside the port: use `ℤ`
  or `_root_.Int`.
- **Overlapping opens.** Rocq shadows on overlapping `Require Import`, while Lean reports an ambiguity.
  Disambiguate by qualification (`RTL.transf_function`) at the use site, and only there.
- **Rocq `Module X. ... End X.`** maps to `namespace X ... end X`. `Module Type` and functors: §5.

## 3. Names
- **Rocq identifiers verbatim.** snake_case, primes and case are kept: `transl_expr_correct`, `Val.add`,
  `Mem.storev`, `match_states`, `Tint`, `I32`. No camelCase for a declaration with a Rocq counterpart.
- **Clashes with Lean keywords or reserved names** get a trailing `_` (`fun_`, `end_`, `at_`, `from_`).
  The list is kept in ADAPTATIONS.md.
- **Constructors and fields.** Rocq uses constructors and record fields unqualified. After each Lean
  `inductive`/`structure`, `export T (C1 C2 ...)` the names that Rocq uses unqualified, so that the text
  reads `Eval v ty`, `mem_contents m`.
- **Lean-only helper declarations** are `private`, placed just before their first use, with a `-- Lean:`
  comment line saying why. The metric counts them.

## 4. Statements and definitions
- **Same statement.** Same binders in the same order, same hypotheses, same conclusion. `Prop` stays `Prop`.
  Rocq `bool` maps to `Bool`, `sumbool` `{P}+{~P}` to `Decidable P` or `Bool` with a spec lemma, and
  `option`/`list`/`prod` to their Lean equivalents. `res`/`Errors` use the port's `Res`.
- **Same definition structure.** `Fixpoint` maps to a structural recursion `def` with the same clauses in the
  same order. `Function`/`Program`/`{measure}` maps to `def` with `termination_by`, plus the Rocq equation
  lemmas if Rocq states them. `Definition` maps to `def`/`abbrev`.
- **`Inductive` predicates and types** keep the same constructors in the same order, with the same premises
  in the same order. `CoInductive` uses the port's greatest-fixed-point encoding in Smallstep, with a
  constructor-like lemma per Rocq constructor, named after it.
- **Sections.** `Section S. Variable x : T. Hypothesis H : P. Let f := ...` maps to Lean
  `section S`, `variable (x : T)`, `variable (H : P)`, with `include H` where Rocq's proofs use it, then a
  local `def`/`abbrev` for `Let` (or `local notation`), with the same names in the same order.
- **Hints, Ltac, Notations.** Rocq `Hint`/`Ltac` lines become comments `-- Rocq: Hint Resolve ...`,
  or Lean `attribute [simp]`/`macro` where useful. Rocq `Notation` becomes Lean `notation`/`infix` when
  the Rocq text uses it in statements (e.g. `a ! x` for `PTree.get`); otherwise a comment.
- **Do not port Rocq `Axiom`/`Parameter`** as Lean `axiom`. A Module Type's `Parameter`/`Axiom` becomes a
  field of a structure or class (§5). An extraction `Parameter` (an OCaml oracle, e.g. `regalloc`) becomes
  an explicit argument or a structure field with the same name. Exception: the `Compopts` flags read
  inside the passes are constants with their `-O` values (ADAPTATIONS §5).

## 5. Module types and functors
- **`Module Type S`** maps to `structure S` (or `class S`) whose fields are the `Parameter`s and `Axiom`s, in
  order, with the Rocq names.
- **`Module M <: S`** maps to `namespace M` with the definitions and theorems in Rocq order, then a
  `def M.instS : S` (or `instance`) at the place of Rocq's `End M` that packages them.
- **Functor `Module F (X: S)`** maps to `section` with `variable (X : S)`, or with a class argument. An
  application `Module N := F(A)` maps to `namespace N` with abbrevs specialising the section's declarations,
  only for the names that the Rocq text uses as `N.x`.
- **Fixed patterns per family:**
  - Maps (`PTree`, `PMap`, `ZMap`, `IMap`, `EMap`, `ITree`): the port's 3-constructor PTree is kept, with
    the Rocq API on top;
  - `Lattice` (`SEMILATTICE`, `SEMILATTICE_WITH_TOP`, `LPMap`, ...);
  - `Ordered`;
  - `Kildall` (`DATAFLOW_SOLVER` ...);
  - `Integers.Make` over the width, with `Int`/`Int64`/`Byte`/`Ptrofs` specialisations at `CompCert.*`;
  - `Memtype.MEM` with `Memory.Mem`.

  The pilot fixes each pattern once, and the conventions file shows it.

## 6. Comments
- **Header.** Rocq's file header (copyright and licence comment) is reproduced at the top of the Lean file,
  followed by `-- Lean port of CompCert 3.17 <dir>/<F>.v; differences: see docs/mirror/ADAPTATIONS.md`.
- **Comment mapping:**
  - `(** * T *)` maps to `/-! # T -/`, `(** ** T *)` to `/-! ## T -/`, `(** *** T *)` to `/-! ### T -/`;
  - `(** text *)` before a declaration maps to `/-- text -/` (or `/-! text -/` when it is not attached);
  - `(* text *)` maps to `/- text -/`.

  The text stays verbatim, except `[x]` code spans, which become `` `x` ``.
- **Placement.** Comments sit at the same place relative to the declarations.

## 7. Proofs
- **Proof style.** Proofs are free, but robust and fast: no `simp` that normalises huge terms, type
  ascriptions against unification storms, one induction per lemma when possible
  (docs/agents/PROOF_PERF.md lessons). `bv_omega` is allowed.
- **Forbidden:** `bv_decide` (it brings the `Lean.ofReduceBool` axiom), `native_decide`, `sorry`, new
  axioms, kernel bypass.
- **`Int` division.** Lean's `/` on `Int` is Euclidean (`7 / -2 = -3`), while Rocq's `Z.div` floors
  (`-4`). Every `Z.div`/`Z.modulo` maps to the port's floor versions (`Int.fdiv`/`Int.fmod` via `zdiv`), never
  to `/` or `%` on `ℤ`. `Z.quot`/`Z.rem` map to `Int.tdiv`/`Int.tmod`.

## 8. Compile time
- **Caps.** A mirror file targets ≤ 120 s at `-j1` (soft cap). Above 300 s it must be split per §1 "Big
  files".
- **Warm rebuild.** The full warm rebuild wall time must not regress more than 25 % over the baseline without
  a recorded reason.

## 9. Metrics (tools/mirror)
- **Per Rocq file:**
  - name coverage: % of Rocq top-level names (and constructors) present with the same name in the mirror
    file, its `<F>/` sub-modules, or its recorded adaptations;
  - order agreement: the longest increasing subsequence ratio;
  - the count of Lean-only declarations;
  - stub or ported.
- **Targets.** 100 % / 1.00, except the exceptions recorded in EXCEPTIONS.md (each with a reason). A merge
  never decreases a file's numbers.

## 10. Amendments from the pilot (port-pilot, 2026-12-05)

Each amendment says which rule it changes and why. **All accepted (frozen by the coordinator,
2026-12-05); where an amendment and §1–§9 disagree, the amendment wins.**

- **P1 (rule 4 of TRACK-common, §3): aliases.** Use real name-resolution aliases instead of
  deprecated wrappers:
  - a declaration that only moves to the per-file namespace (`CompCert.zdiv` →
    `CompCert.Coqlib.zdiv`): `export Coqlib (zdiv ...)` inside `namespace CompCert`, at the end of
    the mirror file;
  - a declaration renamed to its Rocq name: `mirror_alias old => new` (Lean-only command,
    `CompCert/lean/support/MirrorAlias.lean`), written in the namespace of the old name.

  Why: an alias is the same constant, so `simp [old]`, `unfold old`, `rw [old]`, patterns,
  `open ... in` and dot notation keep working. A `@[deprecated] abbrev old := @new` breaks
  `simp [old]` on recursive definitions (no equation lemmas), and a `theorem old := @new` is a
  second constant. Keep a deprecated wrapper theorem only when the statement shape changes (e.g. an
  added positivity hypothesis), since `rw`/`simp` with a theorem do not care about the constant.
  Limitation: `{ s with oldField := v }` does not follow field aliases; rename those uses.
  Aliases carry no deprecation warning: `grep -rn 'mirror_alias\|^export' CompCert` lists them.
- **P2 (§4): decision procedures.** `{P}+{~P}` is `Decidable P`; the Rocq decider keeps its name
  as an `abbrev` of the Lean instance (`peq := Nat.decEq`). Rocq `if peq x y then a else b` is
  written `if x = y then a else b` (Lean's `if` takes the decider as an instance). When the decider
  is a variable, name it: `@ite _ (x = y) (dec_eq x y) a b`.
- **P3 (§4): `positive = Nat`.** Add `0 < x` where the Rocq statement would be false at 0 (right
  after the binder), and always in premises (negative positions), never in a conclusion, so that the
  Lean theorem is not weaker. (A private Lean-only variant may carry it in a conclusion, e.g.
  SimplLocalsproof's `match_envs_alloc_variables_np`; the Rocq-named theorem keeps Rocq's conclusion.) `omega` does not unfold `positive`: use the `extlia` macro (Coqlib), or
  `simp only [positive] at *` first.
- **P4 (§4): binders.** Type parameters are implicit (`{A : Type}`) even where Rocq has them
  explicit; every other binder keeps Rocq's order and explicitness.
- **P5 (§2): `ℤ`.** Lean core has no `ℤ` notation (it is Mathlib's). Until a track adds
  `notation "ℤ" => _root_.Int` (Coqlib prelude would be the place), write `Int` for Rocq's `Z`.
- **P6 (§6): file header and comments.** The header box is transcribed line by line,
  `(* ... *)` → `/- ... -/` (one Lean comment per Rocq line). `tools/mirror/rocq_skel.py`
  produces the skeleton (comments transcribed, sections, opens, placeholders `/-ROCQ ... -/` for the
  declarations), which is the recommended starting point.
- **P7 (§1): the Rocq standard library.** The few stdlib names CompCert relies on and Lean core lacks
  (`positive`, `Z.div` as `zdiv`, `two_power_nat`, `two_p`, ...) are public Lean-only declarations
  in a marked block at the top of `lib/Coqlib.lean` (Rocq gets them through Coqlib's
  `Require Export ZArith`), not in `lean/`.
- **P8 (§4, amends P4): implicit binders where Lean must infer them anyway.** Two exceptions to
  "Rocq's explicitness": (a) the binders of an `Inductive` constructor (`forall pc r, ...` →
  `{pc r}`), because Rocq's proofs build them with `econstructor`/`eauto` and Lean proofs write
  `.is_return_nop h1 h2 h3`; (b) section `Variable`s that a following `Hypothesis` determines
  (`Variable prog tprog` + `Hypothesis TRANSL: match_prog prog tprog` → `variable {prog tprog}`
  `(TRANSL : ...)`), so that uses read `symbols_preserved TRANSL s`. Lemma binders keep Rocq's
  explicitness (one documented exception: the CONSTRUCTORS section of Cshmgenproof, ADAPTATIONS §4).
- **P9 (§4): sections.** `Hypothesis H` → `variable (H : P)` plus `include H in` before each
  declaration whose *proof* uses `H` (Lean 4 does not include proof-only variables otherwise);
  `include ... in` goes before the doc comment. `Let x := e` → `local notation "x" => e` when the
  Rocq statements use `x` (e.g. `ge`, `tge`: the statements then read like Rocq's; the identifier
  `x` must be written `«x»` inside the section), else a `private def`. Extra Lean-only section
  variables (the port's `S : ExtSpec`, `hS`) are declared after Rocq's, with a `-- Lean:` comment.
- **P10 (§2): opens.** Lean's `open` fails on a namespace that does not exist yet. Until every Rocq
  file is mirrored, the `Require Import` line is kept as a `-- Rocq:` comment and the `open` lists
  only the existing namespaces (mirrored files, plus the port's `CompCert.X86_64` for `Op` and
  `CompCert.X86_64.Conventions` for `Conventions`); the others are reached through `namespace
  CompCert`. Revisit at the end of the migration. (Revisited: outcome in §12.)
- **P11 (§3): constructors.** Constructor renames break `cases h with | old ...` and `| @old ...`
  alternatives (Lean checks alternative names against the real constructor names; an alias does not
  help). Rename those uses (1 file in the pilot). `.old` term uses through an aliased type also
  fail: aliases are for constants, not for constructors.
- **P12 (§4): Rocq operators.** Lean's `++` is `infixl`, Rocq's `infixr`: write the parentheses
  (`a ++ (b ++ c)`) when transcribing a statement.
- **P13 (§5): functor applications** whose operations the port's proofs unfold
  (`simp only [ZMap.get, PMap.get]`) are specialised bodies (`@[reducible] def get i m := ...`), not
  abbrevs of the functor's declarations. A type named after the Rocq module (`PTree.t`) is the
  inductive `_root_.CompCert.Maps.PTree` with `abbrev t := PTree`, so that dot notation works.
  Rocq `Definition t := ...` is always an `abbrev` (instances, whnf cost).
- **P14 (P1): auxiliary names.** `mirror_alias` aliases one constant: the auxiliary names used
  downstream (`f.eq_def`, `f.eq_1`, `f.induct`) need their own alias.
- **P15 (§4): Rocq `Type`-valued motives** (`P : ... -> Type`) are `Sort u` (Lean has no
  cumulativity); such recursors are `noncomputable def`s.
- **P16 (§4): statements stronger than the old port's.** When the old port proved a weaker
  statement than Rocq's (Tailcallproof: plus/star instead of one step or a measured stutter), the
  mirror proves Rocq's and derives the old shape for the old users.

## 11. Coordinator rules added at the freeze (2026-12-05)

- **C1 (definition bodies).** A definition renamed to its Rocq name gets Rocq's body. If Rocq's body
  breaks downstream proofs, prove the equation `new = old` (or the old unfolding lemma) and fix the
  proofs. Keeping the old body (Rocq's body as a `-- Rocq:` comment) is a temporary exception: it
  needs an EXCEPTIONS.md row (action `omitted` is wrong for it; use the reason column, prefix
  `BODY:`) and is revisited before wave D.
- **C2 (aliases).** P1 replaces the TRACK-common alias forms: use `mirror_alias old => new` for
  renamed constants, `export` for namespace moves, and a wrapper theorem only when the statement
  shape changed. Every alias is removed in wave D (`tools/mirror/aliases.py` lists them; append the
  renames to `tools/mirror/renames.tsv` with `aliases.py --append`, used by the declhashes check).
- **C3 (EXCEPTIONS.md format).** Only the table format of `tools/mirror/README.md` is
  machine-read: `| rocq file | declaration | action | reason |` with action `omitted`,
  `lean-name <FullName>`, `namespace <LeanNS|->`, `stub`, `extra-file <path>`, `body` (C1: a kept
  non-Rocq body; the reason starts with `BODY:`; a row with another action whose reason starts
  with `BODY:` is counted as a kept body too). Free text and other tables are allowed around it but
  are not counted. (The `body` action was added by port-fix2, matching `tools/mirror/README.md`.)
- **C4 (generated files).** Tracks never commit `docs/mirror/STATUS.md`; the coordinator regenerates
  it after each merge.
- **C5 (equivalence proofs).** They live in `CompCert/lean/support/MirrorEquiv/<RocqStem>.lean`.
  (Deleted by maintainer decision on 2026-12-08; last present at commit bf5914d1b: ADAPTATIONS §9.)
- **C6 (`Z`).** P5 stands: Rocq's `Z` is written `Int`; Rocq's `Z.f` functions map to Lean core's
  `Int.f` or the Coqlib prelude. Beware the core-name clash rule: inside `namespace CompCert…`,
  `Int.add`, `Int.repr`, ... are the *machine* integers (lib/Integers); for ℤ operations write the
  operators (`a + b`) or `_root_.Int.f`.
- **C7 (registers).** Lemmas that belong to `backend/Registers.v` (`regs_lessdef`,
  `set_reg_lessdef`, ...) move to `backend/Registers.lean` when that file is mirrored; until then
  they stay where they are, marked `-- Lean: belongs to Registers.v`.
- **C8 (case).** Development is Linux-only until the old capitalised directories are gone (end of
  phase 3); case-insensitive file systems are not supported meanwhile.

## 12. Final note (end of the refactor, 2026-12-07)

The rules above are frozen. This section records how they read in the final tree, where the text above
speaks of a transition.

- **Directories (§1, C8).** The old capitalised directories are gone; `CompCert/` contains only the
  seven mirror directories and `lean/`. Case-insensitive file systems work again. No mirror file is split
  into sub-modules (§1 "Big files": no file needed it).
- **What `CompCert/lean/` contains (§1).** `lean/exec/`: the untrusted executable code (codecs,
  printers, interpreter driver, `SwitchCompile`, the certificate consumer `X86Certificate` with
  `compileCorrect`). `lean/support/`: the pinned hypotheses of `compileCorrect` and their
  consequences (`ExtSpecHypotheses`, `ExtSpecProps`, `ExtSpecTraceProps`, `EventsPropertiesBridge`,
  `EventsDeterminacyWitness`), the positivity modules, shared proof helpers (`SenvEq`,
  `ValueAnalysisProps`, `AsmgenTranslOp`, `Coinduction`), representation support (`IntegersPort`,
  `FSetAVL`, `MirrorSpecialize`) and `MirrorAlias`. The run-time composite-environment check of
  `x86c` is `lean/exec/CompositeEnvWf`; its evaluation checks are the test `Test/CompositeEnvWf.lean`.
  The keep list with the reason of each module is ADAPTATIONS.md §8.2. Two former parts of
  `lean/support/` were deleted by maintainer decision on 2026-12-08 (last present at commit
  bf5914d1b): `MirrorEquiv/`, the evidence for the trusted-definition changes (C5; ADAPTATIONS §9
  says how to retrieve it), and the exact-trace cluster (`SmallstepExact`, `SemanticsExact`,
  `CstrategyExact`, `ClightDeterminacy`, `RTLDeterminacy` and the Type-valued records
  `SmallstepRecords`), which had no user in the port and will live in the verifier.
- **Aliases (P1, C2).** The transitional aliases and the deprecated wrappers are removed; the rename map
  `tools/mirror/renames.tsv` keeps the correspondence from the pre-refactor names. The remaining
  `mirror_alias` lines are the kept classes of ADAPTATIONS.md §2.5 (dot-notation conveniences and Zbits'
  standard-library names).
- **Bodies (C1).** Every kept non-Rocq body has its `BODY:` row in EXCEPTIONS.md with its final reason
  (representation, positivity test, port's solver, extraction parameter, or the same function written
  differently).
- **Markers.** No `-- ccport:` marker and no "not mirrored yet" comment is left (`stale_markers.py`).
- **Registers (C7).** Done: `regs_lessdef` and the related lemmas are in `backend/Registers.lean`.
- **`ℤ` (P5, C6).** No `ℤ` notation was introduced: Rocq's `Z` is written `Int`.
- **Opens (P10).** Revisited at the end of the refactor. In each file with Rocq `Require Import`/
  `Require Export` lines (kept as `-- Rocq:` comments), the `open` line lists Rocq's modules in Rocq's
  order (those with a Lean namespace), followed, when needed, by one `open` of the port's split modules
  that Rocq reaches through re-exports (`Memdata`/`Memtype` for Rocq's `Memory`, `Builtins0`/`Builtins1`,
  `Machregs`/`Conventions1`, ...). No proof was edited and no name qualified to obtain it.
  - **Rocq's list in full: 79 files.** backend/Allocation, Asmgenproof0, CSEdomain, CleanupLabels,
    CleanupLabelsproof, Cminor, Cminortyping, Constprop, Constpropproof, Deadcode, Debugvar,
    Debugvarproof, Inlining, Inliningproof, Inliningspec, Kildall, LTL, Liveness, Locations, Mach,
    NeedDomain, RTL, RTLgen, RTLgenproof, RTLtyping, SplitLong, Stacking, Tailcall, Tunneling,
    Tunnelingproof, ValueAnalysis, ValueDomain; cfrontend/Cexec, Csem, Csharpminor, Cstrategy,
    SimplLocals; common/AST, Behaviors, Builtins, Builtins0, Determinism, Errors, Events, Globalenvs,
    Linking, Separation, Smallstep, Switch, Unityping; driver/Compiler, Complements; lib/FSetAVLplus,
    Heaps, Integers, Intv, IntvSets, Iteration, Lattice, Ordered, Postorder, UnionFind, Wfsimpl, Zbits;
    x86/Asm, Asmgenproof1, Builtins1, CombineOp, CombineOpproof, ConstpropOp, ConstpropOpproof,
    Conventions1, Machregs, NeedOp, Op, SelectLong, SelectOp, Stacklayout, ValueAOp.
  - **Partially: 44 files**, a namespace left out where opening it makes a name ambiguous in Lean
    (Rocq shadows): AST (`transf_fundef`, `typesize`, `transform_program`, `Internal`/`External`, `Tint`)
    in Bounds, Conventions, Renumberproof, Stackingproof, SimplLocalsproof, Unusedglobproof, Clight,
    Csyntax, Ctypes, Cop, Ctyping, Deadcodeproof, Allocproof, Tailcallproof, Linearizeproof, Cshmgen,
    ClightBigstep, Initializers, Initializersproof (the last two open AST's initialization data only);
    LTL (`code`, `function`, `fn_sig`) in Linear, Lineartyping, Linearize; Cminor (`Evar`, `program`,
    `genv`) in CminorSel, SplitLongproof, SelectOpproof, SelectDivproof, SelectLongproof, Cshmgen,
    Cshmgenproof; CombineOp (`valnum`) in CSE, CSEproof; Csyntax (`expr`, `statement`) in SimplExpr,
    SimplExprspec, SimplExprproof; Errors (`bind` against Lean's in `simp` lists) in Allocproof,
    Selectionproof, Cminorgenproof; Ordered (not imported: the port's sets do not use it) in Registers,
    Unusedglob, Unusedglobproof, Cminorgen, Cminorgenproof; Axioms (not imported: `env_ext` uses Lean's
    `funext`, Rocq's `extensionality`) in Parmov; Mach (`code`, `find_label`) in x86/Asmgen,
    Asmgenproof; and the namespaces opened with `hiding` (SplitLong in SelectDiv and Selection,
    CminorSel and RTL in RTLgenspec, Csem `hiding state initial_state` in Initializersproof). The full
    per-file detail is in the wd-polish track journal (item 4); the files of the stubs wave
    (2026-12-08) in their track journals (not published).
  - **Not attempted: 8 trusted files** whose headers open selected names only, by design:
    common/Memdata, Memory, Memtype, Values, lib/Coqlib, Floats, Maps, x86_64/Archi.
  - **Impossible:** Rocq modules with no Lean namespace: `Memory` (the port's `Mem`, `Memdata`,
    `Memtype`), the stubs `Decidableplus`, `BoolEqual`, and Coq library modules
    (`Zquot`, `FunInd`).
  - One statement changed, a correction: under the former opens, `Inliningspec.tr_moves` was
    universe-polymorphic in an auto-bound implicit type named `reg`; with `Registers` opened it is
    Rocq's `tr_moves` over `Registers.reg` (its users used it only at that type).
