import CompCert.driver.Compiler
import CompCert.lean.exec.Load
import CompCert.lean.exec.RTLDump
import CompCert.lean.exec.LTLLoad
import CompCert.lean.exec.CompositeEnvWf

/-! Lean-only module (`CompCert/lean/exec/`, CONVENTIONS §1). It has no Rocq counterpart file: it
packages the compiler as run by `x86c` (the certificate consumer `compile`/`compileChecked`,
which takes the OCaml allocation and inlining certificates as the extraction parameters
`Compiler.OraclesP` of `driver/Compiler.lean`) and states the end-to-end theorem `compileCorrect` over
it, proved from Rocq's whole-compiler theorem `Compiler.transf_c_program_correct` through its
corollary `Compiler.transf_c_program_correctP` for oracles whose allocator receives the program. -/

/-!
# Exact-CompCert certificate input for the x86 compiler

The producer is deliberately untrusted.  It supplies the inlining choices and
the LTL functions chosen by CompCert's register allocator.  Inlining choices
are semantically arbitrary, and every LTL function is checked by
`Allocation.transf_program` before it can enter the verified pipeline.

`firstUnusedIdent` is already carried by `Load.LoadedProgram`, exactly as
reported by the CompCert front-end exporter.
-/

namespace CompCert.X86Certificate

private abbrev M := Except String

structure ExactCertificate where
  candidates : Inlining.inlining_info
  allocation : LTL.program

private def decodePositive : Sexp → M positive
  | .atom value =>
      match value.toNat? with
      | some n => if n = 0 then .error "positive identifier cannot be zero" else .ok n
      | none => .error s!"invalid positive identifier '{value}'"
  | _ => .error "expected a positive identifier"

def decodeCandidates : Sexp → M Inlining.inlining_info
  | .node outer =>
      if h : outer.size = 2 then
        match outer[0], outer[1] with
        | .atom "inline-candidates", .node entries => do
            let ids ← entries.toList.mapM decodePositive
            return ids.foldl (fun set id => set.set id ()) Maps.PTree.empty
        | _, _ => .error "expected (inline-candidates (...))"
      else .error "expected (inline-candidates (...))"
  | _ => .error "expected (inline-candidates (...))"

def loadStrings (candidateText allocationText : String) : M ExactCertificate := do
  let candidateSexp ← Sexp.parse candidateText
  let candidates ← decodeCandidates candidateSexp
  let allocation ← LTLLoad.loadString allocationText
  return { candidates, allocation }

private def sameFunction (left right : RTL.function) : Bool :=
  Dump.render (RTLDump.func left) == Dump.render (RTLDump.func right)

/-- Recover the CompCert-chosen LTL function corresponding to the RTL function
requested by the verified allocation wrapper.  The association itself is not
trusted: `Allocation.transf_program` subsequently validates the result. -/
def findOracleFunction :
    List (AST.ident × AST.globdef RTL.fundef Unit) →
    List (AST.ident × AST.globdef LTL.fundef Unit) → RTL.function → Errors.res LTL.function
  | [], _, _ | _, [], _ =>
      .Error [.MSG "allocation certificate has no matching internal function"]
  | (sourceId, .Gfun (.Internal sourceFn)) :: sourceDefs,
      (targetId, .Gfun (.Internal targetFn)) :: targetDefs, requested =>
      if sameFunction sourceFn requested then
        if sourceId == targetId then .OK targetFn
        else .Error [.MSG "allocation certificate changed an internal function identifier"]
      else findOracleFunction sourceDefs targetDefs requested
  | _ :: sourceDefs, _ :: targetDefs, requested =>
      findOracleFunction sourceDefs targetDefs requested

/-- An untrusted register-allocation certificate provider (the field `regalloc` of
`Compiler.OraclesP`, the oracles whose allocator also receives the program it allocates).  It sees the post-`Unusedglob` RTL program and returns one candidate LTL
function at a time.  `Allocation.transf_program` validates every candidate before it is used. -/
def allocationOracle (allocation : LTL.program) :
    RTL.program → RTL.function → Errors.res LTL.function :=
  fun source => findOracleFunction source.prog_defs allocation.prog_defs

/-- The extraction parameters of `Compiler.transf_c_programP` supplied by the certificate: the
pass-selection flags at the CompCert 3.17 `-O` values of `driver/Compopts.lean` (the options of the
differential oracle), the first unused identifier reported by the front-end exporter, the switch
compilation and the if-conversion heuristic of CompCert's OCaml `Switchaux.compile_switch` and
`Selectionaux.if_conversion_heuristic` (`Selection.compile_switch`,
`Selection.if_conversion_heuristic`), the branch
prediction heuristic of CompCert's OCaml `RTLgenaux.more_likely` (`RTLgen.more_likely`), the inlining
candidates, the allocation oracle and the block enumeration heuristic of CompCert's OCaml
`Linearizeaux.enumerate_aux` (`Linearize.enumerateHeuristic`). -/
def oracles (source : Load.LoadedProgram) (certificate : ExactCertificate) : Compiler.OraclesP where
  optim_tailcalls := Compopts.optim_tailcalls
  optim_constprop := Compopts.optim_constprop
  optim_CSE := Compopts.optim_CSE
  optim_redundancy := Compopts.optim_redundancy
  debug := Compopts.debug
  first_unused_ident := fun _ => source.firstUnusedIdent
  compile_switch := Selection.compile_switch
  if_conversion_heuristic := Selection.if_conversion_heuristic
  more_likely := RTLgen.more_likely
  inlining_analysis := fun _ => certificate.candidates
  regalloc := allocationOracle certificate.allocation
  enumerate_aux := Linearize.enumerateHeuristic

/-- Execute the complete Csyntax-to-Asm pipeline with exact CompCert choices.
The allocation certificate remains outside the trusted base because the
pipeline invokes the proved executable validator on every supplied function. It is Rocq's
`Compiler.transf_c_program` for the oracles `(oracles source certificate).toOracles q`, `q` the input
program of the register allocation (`Compiler.transf_c_programP_eq`). -/
def compile (source : Load.LoadedProgram) (certificate : ExactCertificate) :
    Errors.res Asm.program :=
  Compiler.transf_c_programP (oracles source certificate) source.prog

/-- The end-to-end theorem, in Rocq's form (`backward_simulation (Csem.semantics p)
(Asm.semantics tp)`, as `transf_c_program_correct` of `driver/Compiler.v`): a `Prop`, including
`bsim_public_preserved`. Maintainer-approved strengthening of the port's former
Type-valued statement (ADAPTATIONS.md). The certificate producer is not trusted: the allocation
answers are accepted only by the verified validator. -/
theorem compileCorrect (S : ExtSpec) (hS : S.Properties)
    (externalSingleEvents : S.SingleEvents)
    (externalReceptiveDeterminate : S.ReceptiveDeterminate)
    (source : Load.LoadedProgram) (certificate : ExactCertificate)
    (target : Asm.program)
    (hfirst : 0 < source.firstUnusedIdent)
    (hcompile : compile source certificate = .OK target) :
    Smallstep.backward_simulation (Csem.semantics S source.prog)
      (Asm.semantics S target) :=
  Compiler.transf_c_program_correctP (oracles source certificate) S hS externalSingleEvents
    externalReceptiveDeterminate hfirst source.prog target hcompile

/-! ## Side conditions of `compileCorrect`

The only program-side hypothesis is `hfirst`.  It holds for every program decoded by `Load`
(`loadString_sideConditions`): `decPos` rejects identifier `0`; `x86c` also checks it at run time
(`compileChecked`).  The composite-environment hypothesis `CompositeEnv.Wf` was removed with
decision M5 (the proof fields of `Ctypes.composite` and `Ctypes.program` are restored, so it holds
for every environment: `CompositeEnv.Wf.of_env`); the second conjunct of
`decProgram_sideConditions`/`loadString_sideConditions` and the run-time `wfCheck` of
`compileChecked` are kept (statements and `x86c`'s behaviour unchanged), but no longer carry
information. -/

private theorem bind_eq_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : x >>= f = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

private theorem decPos_pos {e : Sexp} {n : positive} (h : Load.decPos e = .ok n) : 0 < n := by
  unfold Load.decPos at h
  obtain ⟨k, _, h⟩ := bind_eq_ok h
  split at h
  · cases h; exact ‹n ≥ 1›
  · cases h

theorem decProgram_sideConditions {e : Sexp} {source : Load.LoadedProgram}
    (h : Load.decProgram e = .ok source) :
    0 < source.firstUnusedIdent ∧ source.prog.prog_comp_env.Wf := by
  unfold Load.decProgram at h
  repeat (obtain ⟨_, _, h⟩ := bind_eq_ok h)
  split at h
  · cases h
  · rename_i p hp
    cases h
    exact ⟨by apply decPos_pos; assumption, CompositeEnv.makeProgram_compEnv_wf hp⟩

theorem loadString_sideConditions {text : String} {source : Load.LoadedProgram}
    (h : Load.loadString text = .ok source) :
    0 < source.firstUnusedIdent ∧ source.prog.prog_comp_env.Wf := by
  unfold Load.loadString at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  exact decProgram_sideConditions h

/-- `compileCorrect` for a program decoded by `Load.loadString`: no program-side hypothesis
(`hfirst`) remains.  The `ExtSpec` hypotheses remain (`S.Properties`, `S.SingleEvents`,
`S.ReceptiveDeterminate`); they are jointly satisfiable
(`EventsDeterminacyWitness.hypotheses_satisfiable`). -/
theorem compileCorrectOfLoad (S : ExtSpec) (hS : S.Properties)
    (externalSingleEvents : S.SingleEvents)
    (externalReceptiveDeterminate : S.ReceptiveDeterminate)
    (text : String) (source : Load.LoadedProgram) (certificate : ExactCertificate)
    (target : Asm.program)
    (hload : Load.loadString text = .ok source)
    (hcompile : compile source certificate = .OK target) :
    Smallstep.backward_simulation (Csem.semantics S source.prog)
      (Asm.semantics S target) :=
  compileCorrect S hS externalSingleEvents externalReceptiveDeterminate source certificate
    target (loadString_sideConditions hload).1 hcompile

/-- The side conditions of `compileCorrect`, checked at run time: a positive
first unused identifier and a well-formed composite environment
(`CompositeEnv.wfCheck`, a decision procedure for `CompositeEnv.Wf`; since M5
it always succeeds, `CompositeEnv.wfCheck_true`, and is kept so that `x86c`'s
behaviour is unchanged). -/
def compileChecked (source : Load.LoadedProgram) (certificate : ExactCertificate) :
    Errors.res Asm.program :=
  if 0 < source.firstUnusedIdent then
    if CompositeEnv.wfCheck source.prog.prog_comp_env then
      compile source certificate
    else .Error [.MSG "ill-formed composite environment (CompositeEnv.wfCheck failed)"]
  else .Error [.MSG "first unused identifier must be positive"]

/-- Every program accepted by `compileChecked` (the entry point of `x86c`) is
covered by the end-to-end theorem, with no program-side hypothesis
(`hfirst`).  The `ExtSpec` hypotheses remain (`S.Properties`, `S.SingleEvents`,
`S.ReceptiveDeterminate`); they are jointly satisfiable
(`EventsDeterminacyWitness.hypotheses_satisfiable`). -/
theorem compileCheckedCorrect (S : ExtSpec) (hS : S.Properties)
    (externalSingleEvents : S.SingleEvents)
    (externalReceptiveDeterminate : S.ReceptiveDeterminate)
    (source : Load.LoadedProgram) (certificate : ExactCertificate)
    (target : Asm.program)
    (hcompile : compileChecked source certificate = .OK target) :
    Smallstep.backward_simulation (Csem.semantics S source.prog)
      (Asm.semantics S target) :=
  if hfirst : 0 < source.firstUnusedIdent then
    if hce : CompositeEnv.wfCheck source.prog.prog_comp_env = true then
      compileCorrect S hS externalSingleEvents externalReceptiveDeterminate source
        certificate target hfirst
        (by simpa [compileChecked, hfirst, hce] using hcompile)
    else False.elim (by simp [compileChecked, hfirst, hce] at hcompile)
  else False.elim (by simp [compileChecked, hfirst] at hcompile)

/-! The run-time check of the first unused identifier is effective: a
hand-made source (not produced by `Load`) whose first unused identifier is `0`
is refused whatever the certificate.  (The composite-environment check can no
longer fail: since M5 an ill-formed composite cannot be built, see
`CompositeEnv.wfCheck_true`.) -/

private def handMadeSource (firstUnused : AST.ident) : Load.LoadedProgram :=
  { source := "hand-made", firstUnusedIdent := firstUnused, names := [],
    prog := { prog_defs := [], prog_public := [], prog_main := 1, prog_types := [],
              prog_comp_env := Maps.PTree.empty, prog_comp_env_eq := rfl } }

theorem compileChecked_refuses_zero_firstUnused (certificate : ExactCertificate) :
    compileChecked (handMadeSource 0) certificate =
      .Error [.MSG "first unused identifier must be positive"] := by
  simp [compileChecked, handMadeSource]

end CompCert.X86Certificate
