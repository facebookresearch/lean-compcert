# Reading guide: comparing a Lean mirror file with its Rocq file

Every Rocq file of the x86-64 configuration of CompCert 3.17 has exactly one Lean file in this port,
written so that a reader can put the two side by side and follow them line by line: same comments,
same declarations, same names, same statements, same order. Proof scripts differ. The departures are
recorded in two places: `ADAPTATIONS.md` for the systematic ones (representations, positivity
premises, extraction parameters, ...) and `EXCEPTIONS.md` for single declarations (not ported,
another name, another body). The binding rules are `CONVENTIONS.md`; this guide explains how to use
them as a reader.

## 1. Find the two files

Extract the Rocq sources shipped with the port into a scratch directory, and read them there (never
run anything from it):

    mkdir -p /tmp/rocq && tar -C /tmp/rocq -xf compcert-port/CompCert-3.17.tar

| Rocq | Lean | Lean module | Lean namespace |
|---|---|---|---|
| `CompCert-3.17/<dir>/<F>.v` | `compcert-port/CompCert/<dir>/<F>.lean` | `CompCert.<dir>.<F>` | `CompCert.<F>` |
| `CompCert-3.17/<dir>/<F>.vp` (`backend/SelectDiv`, `SplitLong`; `x86/SelectOp`, `SelectLong`, `ConstpropOp`) | `compcert-port/CompCert/<dir>/<F>.lean` | `CompCert.<dir>.<F>` | `CompCert.<F>` |

`<dir>` is one of `lib`, `common`, `cfrontend`, `backend`, `x86`, `x86_64`, `driver`: the directory
listings of the two trees are identical (139 files). The table `tools/mirror/mapping.tsv` gives the
pair for every file. Five files are stubs by design (Rocq header plus a module doc saying why
there is no content: `lib/BoolEqual`, `lib/Decidableplus`, `common/Subtyping`, ...; list and reasons in
`EXCEPTIONS.md`, "Stubs").

Everything under `CompCert/lean/` is Lean-only and has no Rocq counterpart: `lean/exec/` (the
executable tools: s-expression codecs, printers, the interpreter driver, the certificate consumer and
`compileCorrect`) and `lean/support/` (proof support, equivalence evidence; `ADAPTATIONS.md`,
"Lean-only modules"). A lemma that Rocq states lives in the Rocq file that states it, never in
`lean/`.

## 2. The layout of a mirror file

From top to bottom:

1. The Rocq header box, transcribed line by line (`(* ... *)` becomes `/- ... -/`).
2. The Lean `import` lines (Lean requires them before anything else), then the line
   `-- Lean port of CompCert 3.17 <dir>/<F>.v; differences: see docs/mirror/ADAPTATIONS.md`.
3. `namespace CompCert.<F>`: a Rocq file is a module, and Rocq reuses names across files
   (`transf_program`, `match_states`, `transf_program_correct`), so each Lean file has its own
   namespace. The file's first Rocq comment (the one-line title) follows the `namespace` line.
4. Rocq's `Require Import A B C.` lines, in place, either as Lean `open CompCert.A CompCert.B
   CompCert.C` or as a `-- Rocq: Require Import ...` comment followed by the `open` line that Lean
   accepts (the `open` lists and their exceptions: `CONVENTIONS.md` §2 and the final note).
5. The Rocq text, declaration by declaration, in Rocq order, with Rocq's comments at the same
   places. Lean-only helpers sit just before their first use, marked by a `-- Lean:` line.
6. Occasionally, after the last Rocq declaration: a short Lean-only block (a few documented
   declarations used by other files, or kept name aliases), then `end CompCert.<F>`.

## 3. Line-level correspondences

### Comments

| Rocq | Lean |
|---|---|
| `(** * Title *)`, `(** ** T *)`, `(** *** T *)` | `/-! # Title -/`, `/-! ## T -/`, `/-! ### T -/` |
| `(** text *)` before a declaration | `/-- text -/` (or `/-! text -/` when not attached) |
| `(* text *)` | `/- text -/` |
| `[x]` inside a comment | `` `x` `` |
| `(**r text *)` (end-of-line remark) | `-- text` |

Two kinds of line comments are added by the port:

- `-- Rocq: ...` keeps a piece of Rocq text that has no Lean code counterpart: a `Require`, a `Hint`,
  an `Ltac`, a `Notation` the Lean text does not need, the original body of a declaration whose Lean
  body differs, or a declaration recorded as omitted in `EXCEPTIONS.md`.
- `-- Lean: ...` (or a `Lean:` sentence in a doc comment) explains a Lean-only declaration or a
  departure from the Rocq text: why it exists and, when it replaces Rocq material, which
  `ADAPTATIONS.md` entry or `EXCEPTIONS.md` row covers it. Entry codes such as `ADAPTATIONS O3` or
  `X9` are listed in the appendix of `ADAPTATIONS.md`.

### Declarations

| Rocq | Lean |
|---|---|
| `Definition`, `Fixpoint` | `def` (structural recursion, same clauses in the same order) or `abbrev` |
| `Function`, `Program Fixpoint`, `{measure ...}` | `def ... termination_by`, with Rocq's equation lemmas where Rocq states them |
| `Inductive` | `inductive`, same constructors and premises in the same order; constructor binders implicit (`{pc r}`, CONVENTIONS P8), then `export T (C1 ...)` so that the text reads `Eval v ty` as in Rocq |
| `CoInductive` | a greatest fixed point (lean/support/Coinduction) plus one constructor-like lemma per Rocq constructor, with the constructor's name (`EXCEPTIONS.md` `lean-name` rows) |
| `Record` | `structure`, same fields in the same order; Rocq's proof fields are `Prop` fields |
| `Lemma`, `Theorem`, `Remark`, `Corollary` | `theorem`, same name, same statement |
| `Module Type S` | `structure S` (or `class S`) whose fields are the `Parameter`s and `Axiom`s |
| `Module M <: S` | `namespace M`, then an instance `M.instS : S` at Rocq's `End M` |
| functor application `Module N := F(A)` | `namespace N` of abbreviations specialising `F` (only the names the Rocq text uses) |
| `Section S`, `Variable x : T`, `Hypothesis H : P` | `section S`, `variable (x : T)`, `variable (H : P)` plus `include H in` before each declaration whose proof uses `H` |
| `Let x := e` | `local notation "x" => e` (statements then read like Rocq's) or a `private def` |
| `{P}+{~P}` decider `peq` | the `Decidable` instance, with an `abbrev peq` of it; `if peq x y then a else b` is written `if x = y then a else b` |
| extraction `Parameter` (an OCaml oracle) | an explicit argument or a structure field with the same name (`ADAPTATIONS.md`, "Extraction parameters") |

Two Lean behaviours change the surface of the text without changing its meaning:

- **Section variables are arguments.** Inside a Lean `section`, a definition that uses `variable
  (pnum : ...)` takes it as an explicit argument, and the uses inside the section pass it: Rocq's
  `renum_pc s` reads `renum_pc pnum s`. Variables that a following `Hypothesis` determines are
  implicit (`variable {prog tprog}` + `(TRANSL : match_prog prog tprog)`), so that the uses read
  `symbols_preserved TRANSL id`.
- **Qualified names where Lean reports an ambiguity.** Rocq shadows on overlapping imports; Lean
  rejects an ambiguous name. Such a use is qualified in place (`Maps.PTree.get pc pnum`,
  `RTL.transf_function`), and only there. Rocq notations the port does not define are written out
  (`pnum!pc` is `Maps.PTree.get pc pnum` or `pnum ! pc` where the notation is open).

### Names

Rocq identifiers are kept verbatim (snake_case, primes, case): `transl_expr_correct`, `Val.add`,
`Tint`. The exceptions:

- a Rocq name that is a Lean keyword gets a trailing `_` (`from_`, `Sort_`, `extends_`, `public_`;
  the full list is in `ADAPTATIONS.md`);
- the modules `Int`, `Int64`, `Byte`, `Ptrofs`, `Float`, `Float32` live at `CompCert.Int` ..., not
  under their file's namespace (core-name clash rule): `Int.add` is CompCert's machine addition, and
  Lean core's integers are written `_root_.Int` (Rocq's `Z` operations are the operators or `_root_.Int.f`, CONVENTIONS C6);
- the `lean-name` rows of `EXCEPTIONS.md`.

### Statements

Same binders in the same order, same hypotheses, same conclusion; `Prop` stays `Prop` (simulations
are Rocq's `Prop` records). Systematic differences, all recorded:

- **Positivity premises (P3).** `positive` is `Nat`, so a Rocq statement that would be false at `0`
  gets a premise `0 < x` right after its binder; premises are only ever added in negative positions,
  so the Lean theorem is not weaker in any use the compiler makes (the list is in `ADAPTATIONS.md`).
- **The external-call specification.** The port's semantics are parameterised by `S : ExtSpec`
  (Rocq's `Parameter external_functions_sem` and its axioms); proof files declare `variable (S :
  ExtSpec)` (and `hS : S.Properties` where Rocq uses the axioms) after Rocq's section variables,
  with a `-- Lean:` comment.
- **Implicit type parameters** (`{A : Type}`, P4) and implicit constructor binders (P8).
- Rocq's infix `++` is right-associative and Lean's left-associative: transcribed statements carry
  the parentheses (`a ++ (b ++ c)`).

### Proofs

Proofs are free: a Lean theorem proves Rocq's statement with Lean tactics, usually following Rocq's
case structure, but not tactic for tactic. A proof file therefore contains Lean-only `private`
lemmas (each with a `-- Lean:` line) that Rocq does not need: positivity facts, unfolding lemmas,
one-case lemmas that split a long Rocq proof. `tools/mirror/coverage.py -v` lists them as
`lean-only`. A Rocq `Ltac` used by the proofs is recorded as a `-- Rocq: Ltac ...` comment, and the
Lean proofs use the corresponding tactics directly.

## 4. Departures: where they are recorded and where the evidence is

| what you see | where it is explained | evidence |
|---|---|---|
| a Rocq name absent from the Lean file | `EXCEPTIONS.md` row `omitted` | the reason (stub, Flocq, `Combined Scheme`, extraction parameter, ...) |
| a Rocq name under another Lean name | `EXCEPTIONS.md` row `lean-name` or `namespace` | coverage counts it as matched under that name |
| a definition with a different body | `EXCEPTIONS.md` row whose reason starts with `BODY:`; Rocq's body as a `-- Rocq:` comment or in the doc comment | the reason names the equation lemma (`Wrd.sub_rocq_body`, `Mem.permb_iff`, ...) or why the two agree |
| a different representation (BitVec, `Nat` positives, bit-pattern floats, three-constructor trees) | `ADAPTATIONS.md`, "Representation choices" | the Rocq API is layered on top with Rocq's names and lemmas |
| a trusted definition whose text changed during the refactor | `ADAPTATIONS.md`, "Trusted definitions" | theorems relating each changed definition to its former text, chained across files, kept in `CompCert/lean/support/MirrorEquiv/<F>.lean` until commit bf5914d1b and deleted on 2026-12-08 (ADAPTATIONS §9: the files that changed and how to retrieve the evidence with `git show`) |
| a statement with an extra premise | `ADAPTATIONS.md` (positivity list; external calls) | `0 < x` premises only; no other hypothesis is added |
| the executable behaviour | `tools/tiers/` (T0, T1, T2) | the passes and the interpreter are compared with CompCert's outputs byte for byte or structurally |
| statements across the refactor | `tools/tiers/declhashes-check.sh` | fingerprints of every statement, compared with a base up to the rename map `tools/mirror/renames.tsv` |

## 5. Measuring a pair

`tools/mirror/coverage.py` compares the declaration names of a pair (text level, no build needed;
it extracts the Rocq sources into `~/.cache/ccport/` on first use):

    cd compcert-port
    python3 -I tools/mirror/coverage.py -v backend/Renumber.v

    backend/Renumber.v               ported         7/7               100.0%  order 1.00  lean-only 1 (private 0)
        lean-only def          CompCert.Renumber.pnum  (CompCert/backend/Renumber.lean:87)

- `7/7`: Rocq names (declarations, constructors, record fields) matched by a public Lean declaration
  of the same full name, over all Rocq names (`(omitted k)` when `EXCEPTIONS.md` omits some);
- `order`: the fraction of matched names that appear in Rocq order (longest increasing
  subsequence);
- `lean-only`: Lean declarations with no Rocq name (here the numbering `pnum`, named for the
  proofs); `-v` lists them with file and line, and lists missing names, private Rocq names and names
  out of order;
- status `ported` (every name, no `BODY:` row), `ported-body` (every name, some `BODY:` rows),
  `stub-x` (declared stub).

The table for all files is the generated `docs/mirror/STATUS.md`; the metric's exact definition is
in `tools/mirror/README.md`, "Metrics".

## 6. Worked examples

### 6.1 A definition file: `backend/Renumber.v`

Rocq:

```coq
(** Postorder renumbering of RTL control-flow graphs. *)

Require Import Coqlib.
Require Import Maps.
Require Import Postorder.
Require Import RTL.

(** CompCert's dataflow analyses (module [Kildall]) are more precise ... *)

Section RENUMBER.

Variable pnum: PTree.t positive.   (**r a postorder numbering *)

Definition renum_pc (pc: node) : node :=
  match pnum!pc with
  | Some pc' => pc'
  | None => 1%positive          (**r impossible case, never exercised *)
  end.

Definition renum_instr (i: instruction) : instruction :=
  match i with
  | Inop s => Inop (renum_pc s)
  ...
```

Lean (`CompCert/backend/Renumber.lean`):

```lean
import CompCert.lib.Coqlib
import CompCert.lib.Maps
import CompCert.lib.Postorder
import CompCert.backend.RTL

-- Lean port of CompCert 3.17 backend/Renumber.v; differences: see docs/mirror/ADAPTATIONS.md

namespace CompCert.Renumber

/-! Postorder renumbering of RTL control-flow graphs. -/

open RTL

/-! CompCert's dataflow analyses (module `Kildall`) are more precise ... -/

section RENUMBER

variable (pnum : Maps.PTree positive)   -- a postorder numbering

def renum_pc (pc: node) : node :=
  match Maps.PTree.get pc pnum with
  | some pc' => pc'
  | none => 1          -- impossible case, never exercised

def renum_instr (i: instruction) : instruction :=
  match i with
  | .Inop s => .Inop (renum_pc pnum s)
  ...
```

What to notice:

- the four `Require Import`s are the four `import`s; the `open RTL` makes RTL's names (`node`,
  `instruction`, `function`) read as in Rocq;
- the title comment moved below `namespace`, `[Kildall]` became `` `Kildall` ``, `(**r ... *)`
  became `-- ...`;
- `PTree.t positive` is `Maps.PTree positive` (`positive` is `Nat`; the same three-constructor tree
  type), `pnum!pc` is `Maps.PTree.get pc pnum`, `1%positive` is `1`;
- the section variable `pnum` is passed explicitly at the uses (`renum_pc pnum s`);
- constructors are written with a leading dot (`.Inop s`), which Lean resolves from the expected
  type;
- after the Rocq text, one Lean-only definition `pnum` (the numbering computed by
  `transf_function`, named for the positivity proofs in lean/support), reported by coverage as
  `lean-only`.

### 6.2 A proof file: `backend/Renumberproof.v`

Rocq:

```coq
Definition match_prog (p tp: RTL.program) :=
  match_program (fun ctx f tf => tf = transf_fundef f) eq p tp.

Lemma transf_program_match:
  forall p, match_prog p (transf_program p).
Proof.
  intros. eapply match_transform_program; eauto.
Qed.

Section PRESERVATION.

Variables prog tprog: program.
Hypothesis TRANSL: match_prog prog tprog.
Let ge := Genv.globalenv prog.
Let tge := Genv.globalenv tprog.

Lemma functions_translated:
  forall v f,
  Genv.find_funct ge v = Some f ->
  Genv.find_funct tge v = Some (transf_fundef f).
Proof (Genv.find_funct_transf TRANSL).
```

Lean (`CompCert/backend/Renumberproof.lean`):

```lean
-- Rocq: Require Import Coqlib Maps Postorder.
-- Rocq: Require Import AST Linking.
-- Rocq: Require Import Values Memory Globalenvs Events Smallstep.
-- Rocq: Require Import Op Registers RTL Renumber.
-- (Lean: AST is not opened: its `transf_fundef` clashes with Renumber's.)
open CompCert.Coqlib CompCert.Maps CompCert.Postorder CompCert.Linking CompCert.Values
  CompCert.Globalenvs CompCert.Events CompCert.Smallstep CompCert.Op CompCert.Registers CompCert.RTL
  CompCert.Renumber

def match_prog (p tp : RTL.program) :=
  Linking.match_program (fun _ctx f tf => tf = transf_fundef f) Eq p tp

theorem transf_program_match :
    ∀ p, match_prog p (transf_program p) := by
  intro p; exact Linking.match_transform_program transf_fundef p

-- Lean: Rocq infers `TransfLink match_prog` from Linking's `TransfTotalLink` (no declaration in
-- Rocq's file); Lean's instance resolution does not unfold `match_prog`, so the instance is declared.
private instance TransfRenumberLink : Linking.TransfLink match_prog :=
  Linking.TransfTotalLink Renumber.transf_function

section PRESERVATION

variable {prog tprog : RTL.program}
variable (TRANSL : match_prog prog tprog)

local notation "ge" => Genv.globalenv prog
local notation "tge" => Genv.globalenv tprog

-- Lean: the port's semantics take the external-call specification `S`.
variable (S : ExtSpec)

include TRANSL in
theorem functions_translated :
    ∀ v f,
    Genv.find_funct ge v = some f →
    Genv.find_funct tge v = some (transf_fundef f) :=
  Globalenvs.Genv.find_funct_transf TRANSL
```

What to notice:

- the `Require Import` lines are kept as `-- Rocq:` comments, and the `open` line lists Rocq's
  modules in Rocq's order, those with a Lean namespace (`Memory` has none), except AST, left out
  with a comment because opening it makes `transf_fundef` ambiguous (CONVENTIONS §12, "Opens");
- `Variables prog tprog` + `Hypothesis TRANSL` become an implicit `variable {prog tprog}` and an
  explicit `variable (TRANSL : ...)` (P8), with `include TRANSL in` before each theorem whose proof
  uses it (P9); the `Let`s become `local notation`, so the statements are Rocq's text;
- the Lean-only section variable `S : ExtSpec` comes after Rocq's, with its `-- Lean:` line;
- the theorem's statement is Rocq's; Rocq's `Proof (term).` is the same term;
- a Lean-only instance fills a gap of Lean's type-class resolution (Rocq finds it by unfolding).

At the end of both files, the main theorem has the same name and statement, Rocq's `Prop`
`forward_simulation`:

```coq
Theorem transf_program_correct:
  forward_simulation (RTL.semantics prog) (RTL.semantics tprog).
```

```lean
theorem transf_program_correct :
    Smallstep.forward_simulation (RTL.semantics S prog) (RTL.semantics S tprog) := by
  apply Smallstep.forward_simulation_step _ _ (senv_preserved TRANSL).2.1 match_states
  ...
```

In between, `coverage.py -v backend/Renumberproof.v` reports 25/25 Rocq names and four private
Lean-only declarations, each before its first use with a `-- Lean:` line; for example
`postorder_positive` (the numbers of `postorder` are positive: automatic in Rocq, where `positive`
has no zero), needed because `renum_cfg_nodes` carries the premise `0 < y` (P3).

### 6.3 A file with an adaptation: `backend/Tailcall.v`

Rocq:

```coq
      | Some(Iop op args dst s) =>
          match is_move_operation op args with
          | None => false
          | Some src =>
              if Reg.eq rret src
              then is_return n' f s dst
              else false
          end
```

Lean:

```lean
      | some (.Iop op args dst s) =>
          match is_move_operation op args with
          | none => false
          | some src =>
              -- Lean: `0 < dst` (registers are `positive = Nat`), see EXCEPTIONS.md (`BODY:`)
              if rret == src && decide (0 < dst)
              then is_return n' f s dst
              else false
```

The executable body differs: register `0` exists in the port's RTL but not in Rocq's (`positive`),
and the proof's relation `is_return_spec` needs the positivity of the move's destination. The
departure is recorded in three places a reader can check:

- the `-- Lean:` line at the changed code;
- the `EXCEPTIONS.md` row `backend/Tailcall.v | is_return, transf_instr | body | BODY: ...`, which
  says what differs and why it does not change the generated code (only a call whose result or
  return-chain register is `0` stays a call, and RTL generation produces no register `0`; the
  per-pass oracle `tools/rtltailcallcheck.sh` compares the RTL after Tailcall with CompCert's);
- the statement side in `backend/Tailcallproof.lean`: the constructor `is_return_move` of
  `is_return_spec` carries the premise `0 < r'` (P3), marked by its own `-- Lean:` line.

`coverage.py` reports the file as `ported-body` (every name present, two `BODY:` declarations).

## 7. Checklist for a reviewer

1. Same file list: `tools/mirror/mapping.tsv`; stubs in `EXCEPTIONS.md`.
2. For the file: `coverage.py -v <dir>/<F>.v`: missing names must be `omitted` rows, `order` 1.00
   (or the exception explained), Lean-only declarations each with a `-- Lean:` reason.
3. Walk the two files in parallel: comments, sections, declarations, statements. Every difference
   in a statement is a P3 premise, the `S : ExtSpec` parameter, or an entry of `ADAPTATIONS.md`.
4. Every `BODY:` row: read the reason and check the equation lemma or the argument it gives.
5. For a trusted file (Csyntax/Csem, Ctypes/Cop, AST, Values, Memdata/Memory, Events, Globalenvs,
   Smallstep, x86 Asm and what they read), ADAPTATIONS §9 lists the definitions whose text changed
   during the refactor; their equivalence evidence is at commit bf5914d1b
   (`git show bf5914d1b:compcert-port/CompCert/lean/support/MirrorEquiv/<F>.lean`).
