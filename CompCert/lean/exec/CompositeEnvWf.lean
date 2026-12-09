import CompCert.cfrontend.Ctypes
import CompCert.lean.support.MirrorAlias

/-! Lean-only module (`CompCert/lean/exec/`, CONVENTIONS §1). It has no Rocq counterpart: the run-time
check of composite environments that `X86Certificate.compileChecked` (the entry point of `x86c`)
performs, and the predicate `CompositeEnv.Wf` that it decides. Untrusted, outside the theorem. -/

/-!
# The composite-environment check `CompositeEnv.wfCheck`

Before the mirror refactoring, the port's `Composite` record erased CompCert's three proof fields
(`co_sizeof_pos`, `co_alignof_two_p`, `co_sizeof_alignof`) and `CProgram` erased
`prog_comp_env_eq`; the facts the proofs needed were collected in `CompositeEnv.Wf`, a hypothesis
of the front-end and end-to-end theorems, checked at run time by `x86c`. Decision M5 restored the
Rocq fields (`Ctypes.composite`, `Ctypes.program`), so `CompositeEnv.Wf` holds for every composite
environment (`Wf.of_env`) and the check always succeeds (`wfCheck_true`). Both are kept so that the
statements of `X86Certificate.decProgram_sideConditions`/`loadString_sideConditions` and the
behaviour of `x86c` are unchanged.

Moved from `lean/support/MirrorEquiv/Ctypes.lean` when that equivalence evidence was deleted
(maintainer decision of 2026-12-08; the evidence is retrievable with
`git show bf5914d1b:compcert-port/CompCert/lean/support/MirrorEquiv/Ctypes.lean`).
-/

namespace CompCert

open CompCert.Coqlib CompCert.Maps CompCert.Ctypes

namespace CompositeEnv

/-- The fragment of CompCert's composite invariants (the proof fields of the
`composite` record) used by the proofs, for the composites present in `env`.
Since M5 it holds for every environment (`Wf.of_env`). -/
structure Wf (env : composite_env) : Prop where
  blockcopyAlign : ∀ id co, env.get id = some co →
    min 8 co.co_alignof = 1 ∨ min 8 co.co_alignof = 2 ∨
      min 8 co.co_alignof = 4 ∨ min 8 co.co_alignof = 8
  blockcopySize : ∀ id co, env.get id = some co →
    zdivides (min 8 co.co_alignof) co.co_sizeof = true
  sizeofNonneg : ∀ id co, env.get id = some co → 0 ≤ co.co_sizeof

end CompositeEnv

/- Lean: `env.Wf` for `env : composite_env` (dot notation looks in the namespace of the type). -/
namespace Ctypes.composite_env
mirror_alias Wf => CompositeEnv.Wf
end Ctypes.composite_env

namespace CompositeEnv

/-- The three proof fields of CompCert's `composite` record, stated on the data fields. -/
structure RocqCompositeFields (co : composite) : Prop where
  sizeofPos : 0 ≤ co.co_sizeof
  alignofTwoP : ∃ n : Nat, co.co_alignof = 2 ^ n
  sizeofAlignof : co.co_alignof ∣ co.co_sizeof

/-- Every composite satisfies them (they are its proof fields). -/
theorem rocqCompositeFields (co : composite) : RocqCompositeFields co :=
  ⟨co.co_sizeof_pos, co.co_alignof_two_p, co.co_sizeof_alignof⟩

private theorem zdivides_of_dvd {a b : Int} (ha : a ≠ 0) (h : a ∣ b) :
    zdivides a b = true := by
  simp only [zdivides, zmod, beq_iff_eq]
  exact Int.fmod_eq_zero_of_dvd h

private theorem min8_two_pow (n : Nat) :
    (min 8 ((2 : Int) ^ n) = 1 ∨ min 8 ((2 : Int) ^ n) = 2 ∨
      min 8 ((2 : Int) ^ n) = 4 ∨ min 8 ((2 : Int) ^ n) = 8) ∧
    min 8 ((2 : Int) ^ n) ∣ (2 : Int) ^ n := by
  match n with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | k + 4 =>
      have hk : (2 : Int) ^ (k + 4) = 2 ^ k * 16 := by
        rw [Int.pow_add]; rfl
      have hpos : 0 < (2 : Int) ^ k := Int.pow_pos (by decide)
      have hmin : min 8 ((2 : Int) ^ (k + 4)) = 8 := by
        rw [hk]; omega
      rw [hmin]
      exact ⟨Or.inr (Or.inr (Or.inr rfl)), hk ▸ ⟨2 ^ k * 2, by omega⟩⟩

/-- CompCert's record invariants imply `Wf`. -/
theorem Wf.of_rocqFields {env : composite_env}
    (h : ∀ id co, env.get id = some co → RocqCompositeFields co) : env.Wf where
  blockcopyAlign id co hget := by
    obtain ⟨n, hn⟩ := (h id co hget).alignofTwoP
    rw [hn]; exact (min8_two_pow n).1
  blockcopySize id co hget := by
    obtain ⟨n, hn⟩ := (h id co hget).alignofTwoP
    have hdvd := (h id co hget).sizeofAlignof
    rw [hn] at hdvd ⊢
    rcases (min8_two_pow n).1 with h1 | h1 | h1 | h1 <;>
      exact zdivides_of_dvd (by omega) (Int.dvd_trans (min8_two_pow n).2 hdvd)
  sizeofNonneg id co hget := (h id co hget).sizeofPos

/-- Since M5, every composite environment satisfies `Wf`. -/
theorem Wf.of_env (env : composite_env) : env.Wf :=
  Wf.of_rocqFields (fun _ co _ => rocqCompositeFields co)

/-- The check of one composite. -/
def compositeOk (co : composite) : Bool :=
  (min 8 co.co_alignof == 1 || min 8 co.co_alignof == 2 ||
    min 8 co.co_alignof == 4 || min 8 co.co_alignof == 8) &&
  zdivides (min 8 co.co_alignof) co.co_sizeof &&
  decide (0 ≤ co.co_sizeof)

theorem compositeOk_iff (co : composite) :
    compositeOk co = true ↔
      (min 8 co.co_alignof = 1 ∨ min 8 co.co_alignof = 2 ∨
        min 8 co.co_alignof = 4 ∨ min 8 co.co_alignof = 8) ∧
      zdivides (min 8 co.co_alignof) co.co_sizeof = true ∧ 0 ≤ co.co_sizeof := by
  simp only [compositeOk, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
    or_assoc, and_assoc]

/-- The executable check of `Wf`: every composite of the finite `PTree`
passes `compositeOk`.  Since M5 it always succeeds (`wfCheck_true`). -/
def wfCheck (env : composite_env) : Bool :=
  (PTree.elements env).all fun entry => compositeOk entry.2

theorem wfCheck_iff (env : composite_env) : wfCheck env = true ↔ env.Wf := by
  constructor
  · intro h
    have hco : ∀ id co, env.get id = some co → compositeOk co = true := by
      intro id co hget
      exact (List.all_eq_true.1 h) _ (PTree.elements_correct env id co hget)
    exact ⟨fun id co hg => ((compositeOk_iff co).1 (hco id co hg)).1,
      fun id co hg => ((compositeOk_iff co).1 (hco id co hg)).2.1,
      fun id co hg => ((compositeOk_iff co).1 (hco id co hg)).2.2⟩
  · intro h
    refine List.all_eq_true.2 fun entry hmem => ?_
    have hget := PTree.elements_complete env entry.1 entry.2 hmem
    exact (compositeOk_iff _).2 ⟨h.blockcopyAlign _ _ hget, h.blockcopySize _ _ hget,
      h.sizeofNonneg _ _ hget⟩

theorem Wf.of_wfCheck {env : composite_env} (h : wfCheck env = true) : env.Wf :=
  (wfCheck_iff env).1 h

/-- Since M5, the check always succeeds. -/
theorem wfCheck_true (env : composite_env) : wfCheck env = true :=
  (wfCheck_iff env).2 (Wf.of_env env)

/-- Every environment built by `build_composite_env` satisfies `Wf`. -/
theorem buildCompositeEnv_wf {defs : List composite_definition} {env : composite_env}
    (_h : build_composite_env defs = .OK env) : env.Wf := Wf.of_env env

/-- Every program built by `make_program` has a `Wf` composite environment. -/
theorem makeProgram_compEnv_wf {F : Type} {types : List composite_definition}
    {defs : List (AST.ident × AST.globdef (fundef F) type)} {pub : List AST.ident} {main : AST.ident}
    {p : program F} (_hp : make_program types defs pub main = .OK p) :
    p.prog_comp_env.Wf := Wf.of_env _

end CompositeEnv

end CompCert
