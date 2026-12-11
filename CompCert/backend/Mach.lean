/- ********************************************************************-/
/-                                                                     -/
/-              The Compcert verified compiler                         -/
/-                                                                     -/
/-          Xavier Leroy, INRIA Paris-Rocquencourt                     -/
/-                                                                     -/
/-  Copyright Institut National de Recherche en Informatique et en     -/
/-  Automatique.  All rights reserved.  This file is distributed       -/
/-  under the terms of the INRIA Non-Commercial License Agreement.     -/
/-                                                                     -/
/- ********************************************************************-/

-- Lean port: Copyright (c) Meta Platforms, Inc. and affiliates.

import CompCert.backend.Conventions
import CompCert.backend.Linear
import CompCert.common.Smallstep
import CompCert.x86.Stacklayout

-- Lean port of CompCert 3.17 backend/Mach.v; differences: see docs/mirror/ADAPTATIONS.md

namespace CompCert.Mach

/-! The Mach intermediate language: abstract syntax.

  Mach is the last intermediate language before generation of assembly
  code. -/

-- Rocq: Require Import Coqlib.
-- Rocq: Require Import Maps.
-- Rocq: Require Import AST.
-- Rocq: Require Import Integers.
-- Rocq: Require Import Values.
-- Rocq: Require Import Memory.
-- Rocq: Require Import Globalenvs.
-- Rocq: Require Import Events.
-- Rocq: Require Import Smallstep.
-- Rocq: Require Import Op.
-- Rocq: Require Import Locations.
-- Rocq: Require Import Conventions.
-- Rocq: Require Stacklayout.
-- (Stacklayout: `CompCert.Stacklayout`, used qualified.)
open CompCert.Coqlib CompCert.Maps CompCert.AST CompCert.Integers CompCert.Values
  CompCert.Globalenvs CompCert.Events CompCert.Smallstep CompCert.Op CompCert.Locations
  CompCert.Conventions

/-! # Abstract syntax -/

/-! Like Linear, the Mach language is organized as lists of instructions
  operating over machine registers, with default fall-through behaviour
  and explicit labels and branch instructions.

  The main difference with Linear lies in the instructions used to
  access the activation record.  Mach has three such instructions:
  `Mgetstack` and `Msetstack` to read and write within the activation
  record for the current function, at a given word offset and with a
  given type; and `Mgetparam`, to read within the activation record of
  the caller.

  These instructions implement a more concrete view of the activation
  record than the the `Lgetstack` and `Lsetstack` instructions of
  Linear: actual offsets are used instead of abstract stack slots, and the
  distinction between the caller's frame and the callee's frame is
  made explicit. -/

abbrev label := positive

inductive instruction : Type where
  | Mgetstack : Ptrofs → AST.typ → Machregs.mreg → instruction
  | Msetstack : Machregs.mreg → Ptrofs → AST.typ → instruction
  | Mgetparam : Ptrofs → AST.typ → Machregs.mreg → instruction
  | Mop : operation → List Machregs.mreg → Machregs.mreg → instruction
  | Mload : AST.memory_chunk → addressing → List Machregs.mreg → Machregs.mreg → instruction
  | Mstore : AST.memory_chunk → addressing → List Machregs.mreg → Machregs.mreg → instruction
  | Mcall : AST.signature → Machregs.mreg ⊕ AST.ident → instruction
  | Mtailcall : AST.signature → Machregs.mreg ⊕ AST.ident → instruction
  | Mbuiltin : AST.external_function → List (AST.builtin_arg Machregs.mreg) → AST.builtin_res Machregs.mreg → instruction
  | Mlabel : label → instruction
  | Mgoto : label → instruction
  | Mcond : condition → List Machregs.mreg → label → instruction
  | Mjumptable : Machregs.mreg → List label → instruction
  | Mreturn : instruction
  deriving Inhabited

abbrev code := List instruction

structure function : Type where
  mkfunction ::
  fn_sig: AST.signature
  fn_code: code
  fn_stacksize: Int
  fn_link_ofs: Ptrofs
  fn_retaddr_ofs: Ptrofs
  deriving Inhabited

export function (fn_sig fn_code fn_stacksize fn_link_ofs fn_retaddr_ofs)

abbrev fundef := AST.fundef function

abbrev program := AST.program fundef Unit

def funsig (fd: fundef) :=
  match fd with
  | .Internal f => fn_sig f
  | .External ef => (AST.ef_sig ef)

abbrev genv := Globalenvs.Genv.t fundef Unit

/-! # Operational semantics -/

/-! The semantics for Mach is close to that of `Linear`: they differ only
  on the interpretation of stack slot accesses.  In Mach, these
  accesses are interpreted as memory accesses relative to the
  stack pointer.  More precisely:
- `Mgetstack ofs ty r` is a memory load at offset `ofs * 4` relative
  to the stack pointer.
- `Msetstack r ofs ty` is a memory store at offset `ofs * 4` relative
  to the stack pointer.
- `Mgetparam ofs ty r` is a memory load at offset `ofs * 4`
  relative to the pointer found at offset 0 from the stack pointer.
  The semantics maintain a linked structure of activation records,
  with the current record containing a pointer to the record of the
  caller function at offset 0.

In addition to this linking of activation records, the
semantics also make provisions for storing a back link at offset
`f.(fn_link_ofs)` from the stack pointer, and a return address at
offset `f.(fn_retaddr_ofs)`.  The latter stack location will be used
by the Asm code generated by `Asmgen` to save the return address into
the caller at the beginning of a function, then restore it and jump to
it at the end of a function.  The Mach concrete semantics does not
attach any particular meaning to the pointer stored in this reserved
location, but makes sure that it is preserved during execution of a
function.  The `return_address_offset` parameter is used to guess the
value of the return address that the Asm code generated later will
store in the reserved location. -/

def load_stack (m: Mem.mem) (sp: Values.val) (ty: AST.typ) (ofs: Ptrofs) :=
  Mem.loadv (AST.chunk_of_type ty) m (Values.Val.offset_ptr sp ofs)

def store_stack (m: Mem.mem) (sp: Values.val) (ty: AST.typ) (ofs: Ptrofs) (v: Values.val) :=
  Mem.storev (AST.chunk_of_type ty) m (Values.Val.offset_ptr sp ofs) v

namespace RegEq
  abbrev t := Machregs.mreg
  abbrev eq : ∀ (x y : t), Decidable (x = y) := decEq
end RegEq

-- Lean: Rocq's `Module Regmap := EMap(RegEq)`, with the functor's operations as specialised
-- bodies (CONVENTIONS §10 P13).
namespace Regmap
  abbrev t (A : Type) := RegEq.t → A
  def init {A : Type} (v : A) : t A := fun (_ : RegEq.t) => v
  def get {A : Type} (x : RegEq.t) (m : t A) : A := m x
  def set {A : Type} (x : RegEq.t) (v : A) (m : t A) : t A :=
    fun (y : RegEq.t) => if y = x then v else m y
  @[simp] theorem gss : ∀ {A : Type} (i : RegEq.t) (x : A) (m : t A), (set i x m) i = x := by
    intro A i x m; simp [set]
  theorem gso : ∀ {A : Type} (i j : RegEq.t) (x : A) (m : t A), i ≠ j → (set j x m) i = m i := by
    intro A i j x m h; simp [set, h]
end Regmap

abbrev regset := Regmap.t Values.val

scoped notation:max a:max " ## " b:max => List.map a b
scoped notation:max a:max " # " b:max " <- " c:max => Regmap.set b c a

def undef_regs (rl: List Machregs.mreg) (rs: regset) : regset :=
  match rl with
  | [] => rs
  | r1 :: rl' => Regmap.set r1 .Vundef (undef_regs rl' rs)

theorem undef_regs_other :
  ∀ r rl rs, ¬(r ∈ rl) → undef_regs rl rs r = rs r := by
  intro r rl rs hnot
  induction rl with
  | nil => rfl
  | cons head tail ih =>
      simp only [List.mem_cons, not_or] at hnot
      simp only [undef_regs, Regmap.gso _ _ _ _ hnot.1]
      exact ih hnot.2

theorem undef_regs_same :
  ∀ r rl rs, r ∈ rl → undef_regs rl rs r = .Vundef := by
  intro r rl rs hmem
  induction rl with
  | nil => contradiction
  | cons head tail ih =>
      rcases List.mem_cons.mp hmem with rfl | htail
      · exact Regmap.gss _ _ _
      · simp only [undef_regs]
        by_cases heq : r = head
        · subst head; exact Regmap.gss _ _ _
        · rw [Regmap.gso _ _ _ _ heq]
          exact ih htail

def undef_caller_save_regs (rs: regset) : regset :=
  fun r => if Conventions1.is_callee_save r then rs r else .Vundef

def set_pair (p: AST.rpair Machregs.mreg) (v: Values.val) (rs: regset) : regset :=
  match p with
  | .One r => rs#r <- v
  | .Twolong rhi rlo => (rs#rhi <- (Values.Val.hiword v))#rlo <- (Values.Val.loword v)

def set_res (res: AST.builtin_res Machregs.mreg) (v: Values.val) (rs: regset) : regset :=
  match res with
  | .BR r => Regmap.set r v rs
  | .BR_none => rs
  | .BR_splitlong hi lo => set_res lo (Values.Val.loword v) (set_res hi (Values.Val.hiword v) rs)

def is_label (lbl: label) (instr: instruction) : Bool :=
  match instr with
  | .Mlabel lbl' => if lbl = lbl' then true else false
  | _ => false

theorem is_label_correct :
  ∀ lbl instr,
  if is_label lbl instr then instr = .Mlabel lbl else instr ≠ .Mlabel lbl := by
  intro lbl instr
  cases instr <;> simp [is_label]
  rename_i declared
  by_cases h : lbl = declared
  · simp [h]
  · simp [h, Ne.symm h]

def find_label (lbl: label) (c: code) : Option code :=
  match c with
  | [] => none
  | i1 :: il => if is_label lbl i1 then some il else find_label lbl il

theorem find_label_tail :
  ∀ lbl c c', find_label lbl c = some c' → is_tail c' c := by
  intro lbl c
  induction c with
  | nil => intro c' h; simp [find_label] at h
  | cons a c ih =>
      intro c' h
      simp only [find_label] at h
      split at h
      · cases h; exact .is_tail_cons _ _ _ (.is_tail_refl _)
      · exact .is_tail_cons _ _ _ (ih c' h)

theorem find_label_incl :
  ∀ lbl c c', find_label lbl c = some c' → ∀ x, x ∈ c' → x ∈ c := by
  intro lbl c c' h x hx
  exact is_tail_incl _ _ (find_label_tail lbl c c' h) hx

section RELSEM

-- Lean: the external-call specification `S` is the first argument of `step` (ADAPTATIONS BD2).
variable (S : ExtSpec)
variable (return_address_offset: function → code → Ptrofs → Prop)

variable (ge: genv)

def find_function_ptr
        (ge: genv) (ros: Machregs.mreg ⊕ AST.ident) (rs: regset) : Option Values.block :=
  match ros with
  | .inl r =>
      match rs r with
      | .Vptr b ofs => if Ptrofs.eq ofs Ptrofs.zero then some b else none
      | _ => none
  | .inr symb =>
      Globalenvs.Genv.find_symbol ge symb

/-- Extract the values of the arguments to an external call. -/
inductive extcall_arg (rs: regset) (m: Mem.mem) (sp: Values.val): loc → Values.val → Prop where
  | extcall_arg_reg : ∀ r,
      extcall_arg rs m sp (.R r) (rs r)
  | extcall_arg_stack : ∀ ofs ty v,
      load_stack m sp ty (Ptrofs.repr (Stacklayout.fe_ofs_arg + 4 * ofs)) = some v →
      extcall_arg rs m sp (.S .Outgoing ofs ty) v

inductive extcall_arg_pair (rs: regset) (m: Mem.mem) (sp: Values.val): AST.rpair loc → Values.val → Prop where
  | extcall_arg_one : ∀ l v,
      extcall_arg rs m sp l v →
      extcall_arg_pair rs m sp (.One l) v
  | extcall_arg_twolong : ∀ hi lo vhi vlo,
      extcall_arg rs m sp hi vhi →
      extcall_arg rs m sp lo vlo →
      extcall_arg_pair rs m sp (.Twolong hi lo) (Values.Val.longofwords vhi vlo)

def extcall_arguments
    (rs: regset) (m: Mem.mem) (sp: Values.val) (sg: AST.signature) (args: List Values.val) : Prop :=
  list_forall2 (extcall_arg_pair rs m sp) (Conventions1.loc_arguments sg) args

/-! Mach execution states. -/

/-- Mach execution states. -/
inductive stackframe : Type where
  | Stackframe :
      ∀ (f: Values.block)       -- pointer to calling function
        (sp: Values.val)        -- stack pointer in calling function
        (retaddr: Values.val)   -- Asm return address in calling function
        (c: code),       -- program point in calling function
      stackframe

inductive state : Type where
  | State :
      ∀ (stack: List stackframe)  -- call stack
        (f: Values.block)                -- pointer to current function
        (sp: Values.val)                 -- stack pointer
        (c: code)                 -- current program point
        (rs: regset)              -- register state
        (m: Mem.mem),                 -- memory state
      state
  | Callstate :
      ∀ (stack: List stackframe)  -- call stack
        (f: Values.block)                -- pointer to function to call
        (rs: regset)              -- register state
        (m: Mem.mem),                 -- memory state
      state
  | Returnstate :
      ∀ (stack: List stackframe)  -- call stack
        (rs: regset)              -- register state
        (m: Mem.mem),                 -- memory state
      state

def parent_sp (s: List stackframe) : Values.val :=
  match s with
  | [] => Values.Vnullptr
  | .Stackframe _f sp _ra _c :: _s' => sp

def parent_ra (s: List stackframe) : Values.val :=
  match s with
  | [] => Values.Vnullptr
  | .Stackframe _f _sp ra _c :: _s' => ra

-- Lean: constructor binders explicit, Rocq order (ADAPTATIONS BD2).
inductive step : state → Events.trace → state → Prop where
  | exec_Mlabel :
      ∀ s f sp lbl c rs m,
      step (.State s f sp (.Mlabel lbl :: c) rs m)
        Events.E0 (.State s f sp c rs m)
  | exec_Mgetstack :
      ∀ s f sp ofs ty dst c rs m v,
      load_stack m sp ty ofs = some v →
      step (.State s f sp (.Mgetstack ofs ty dst :: c) rs m)
        Events.E0 (.State s f sp c (rs#dst <- v) m)
  | exec_Msetstack :
      ∀ s f sp src ofs ty c rs m m' rs',
      store_stack m sp ty ofs (rs src) = some m' →
      rs' = undef_regs (Machregs.destroyed_by_setstack ty) rs →
      step (.State s f sp (.Msetstack src ofs ty :: c) rs m)
        Events.E0 (.State s f sp c rs' m')
  | exec_Mgetparam :
      ∀ s fb f sp ofs ty dst c rs m v rs',
      Globalenvs.Genv.find_funct_ptr ge fb = some (.Internal f) →
      load_stack m sp .Tptr f.fn_link_ofs = some (parent_sp s) →
      load_stack m (parent_sp s) ty ofs = some v →
      rs' = ((rs#Machregs.temp_for_parent_frame <- .Vundef)#dst <- v) →
      step (.State s fb sp (.Mgetparam ofs ty dst :: c) rs m)
        Events.E0 (.State s fb sp c rs' m)
  | exec_Mop :
      ∀ s f sp op args res c rs m v rs',
      eval_operation ge sp op rs##args m = some v →
      rs' = ((undef_regs (Machregs.destroyed_by_op op) rs)#res <- v) →
      step (.State s f sp (.Mop op args res :: c) rs m)
        Events.E0 (.State s f sp c rs' m)
  | exec_Mload :
      ∀ s f sp chunk addr args dst c rs m a v rs',
      eval_addressing ge sp addr rs##args = some a →
      Mem.loadv chunk m a = some v →
      rs' = ((undef_regs (Machregs.destroyed_by_load chunk addr) rs)#dst <- v) →
      step (.State s f sp (.Mload chunk addr args dst :: c) rs m)
        Events.E0 (.State s f sp c rs' m)
  | exec_Mstore :
      ∀ s f sp chunk addr args src c rs m m' a rs',
      eval_addressing ge sp addr rs##args = some a →
      Mem.storev chunk m a (rs src) = some m' →
      rs' = undef_regs (Machregs.destroyed_by_store chunk addr) rs →
      step (.State s f sp (.Mstore chunk addr args src :: c) rs m)
        Events.E0 (.State s f sp c rs' m')
  | exec_Mcall :
      ∀ s fb sp sig ros c rs m f f' ra,
      find_function_ptr ge ros rs = some f' →
      Globalenvs.Genv.find_funct_ptr ge fb = some (.Internal f) →
      return_address_offset f c ra →
      step (.State s fb sp (.Mcall sig ros :: c) rs m)
        Events.E0 (.Callstate (.Stackframe fb sp (.Vptr fb ra) c :: s)
                       f' rs m)
  | exec_Mtailcall :
      ∀ s fb stk soff sig ros c rs m f f' m',
      find_function_ptr ge ros rs = some f' →
      Globalenvs.Genv.find_funct_ptr ge fb = some (.Internal f) →
      load_stack m (.Vptr stk soff) .Tptr f.fn_link_ofs = some (parent_sp s) →
      load_stack m (.Vptr stk soff) .Tptr f.fn_retaddr_ofs = some (parent_ra s) →
      Mem.free m stk 0 f.fn_stacksize = some m' →
      step (.State s fb (.Vptr stk soff) (.Mtailcall sig ros :: c) rs m)
        Events.E0 (.Callstate s f' rs m')
  | exec_Mbuiltin :
      ∀ s f sp rs m ef args res b vargs t vres rs' m',
      Events.eval_builtin_args (ge : Globalenvs.Senv.t) rs sp m args vargs →
      Events.external_call S ef ge vargs m t vres m' →
      rs' = set_res res vres (undef_regs (Machregs.destroyed_by_builtin ef) rs) →
      step (.State s f sp (.Mbuiltin ef args res :: b) rs m)
         t (.State s f sp b rs' m')
  | exec_Mgoto :
      ∀ s fb f sp lbl c rs m c',
      Globalenvs.Genv.find_funct_ptr ge fb = some (.Internal f) →
      find_label lbl f.fn_code = some c' →
      step (.State s fb sp (.Mgoto lbl :: c) rs m)
        Events.E0 (.State s fb sp c' rs m)
  | exec_Mcond_true :
      ∀ s fb f sp cond args lbl c rs m c' rs',
      eval_condition cond rs##args m = some true →
      Globalenvs.Genv.find_funct_ptr ge fb = some (.Internal f) →
      find_label lbl f.fn_code = some c' →
      rs' = undef_regs (Machregs.destroyed_by_cond cond) rs →
      step (.State s fb sp (.Mcond cond args lbl :: c) rs m)
        Events.E0 (.State s fb sp c' rs' m)
  | exec_Mcond_false :
      ∀ s f sp cond args lbl c rs m rs',
      eval_condition cond rs##args m = some false →
      rs' = undef_regs (Machregs.destroyed_by_cond cond) rs →
      step (.State s f sp (.Mcond cond args lbl :: c) rs m)
        Events.E0 (.State s f sp c rs' m)
  | exec_Mjumptable :
      ∀ s fb f sp arg tbl c rs m n lbl c' rs',
      rs arg = .Vint n →
      list_nth_z tbl (Int.unsigned n) = some lbl →
      Globalenvs.Genv.find_funct_ptr ge fb = some (.Internal f) →
      find_label lbl f.fn_code = some c' →
      rs' = undef_regs Machregs.destroyed_by_jumptable rs →
      step (.State s fb sp (.Mjumptable arg tbl :: c) rs m)
        Events.E0 (.State s fb sp c' rs' m)
  | exec_Mreturn :
      ∀ s fb stk soff c rs m f m',
      Globalenvs.Genv.find_funct_ptr ge fb = some (.Internal f) →
      load_stack m (.Vptr stk soff) .Tptr f.fn_link_ofs = some (parent_sp s) →
      load_stack m (.Vptr stk soff) .Tptr f.fn_retaddr_ofs = some (parent_ra s) →
      Mem.free m stk 0 f.fn_stacksize = some m' →
      step (.State s fb (.Vptr stk soff) (.Mreturn :: c) rs m)
        Events.E0 (.Returnstate s rs m')
  | exec_function_internal :
      ∀ s fb rs m f m1 m2 m3 stk rs',
      Globalenvs.Genv.find_funct_ptr ge fb = some (.Internal f) →
      Mem.alloc m 0 f.fn_stacksize = (m1, stk) →
      -- Lean: Rocq's `let sp := Vptr stk Ptrofs.zero in` is unfolded.
      store_stack m1 (.Vptr stk Ptrofs.zero) .Tptr f.fn_link_ofs (parent_sp s) = some m2 →
      store_stack m2 (.Vptr stk Ptrofs.zero) .Tptr f.fn_retaddr_ofs (parent_ra s) = some m3 →
      rs' = undef_regs Machregs.destroyed_at_function_entry rs →
      step (.Callstate s fb rs m)
        Events.E0 (.State s fb (.Vptr stk Ptrofs.zero) f.fn_code rs' m3)
  | exec_function_external :
      ∀ s fb rs m t rs' ef args res m',
      Globalenvs.Genv.find_funct_ptr ge fb = some (.External ef) →
      extcall_arguments rs m (parent_sp s) (AST.ef_sig ef) args →
      Events.external_call S ef ge args m t res m' →
      rs' = set_pair (Conventions1.loc_result (AST.ef_sig ef)) res (undef_caller_save_regs rs) →
      step (.Callstate s fb rs m)
         t (.Returnstate s rs' m')
  | exec_return :
      ∀ s f sp ra c rs m,
      step (.Returnstate (.Stackframe f sp ra c :: s) rs m)
        Events.E0 (.State s f sp c rs m)

end RELSEM

inductive initial_state (p: program): state → Prop where
  -- Lean: Rocq's `let ge := Genv.globalenv p in` is unfolded.
  | initial_state_intro : ∀ fb m0,
      Globalenvs.Genv.init_mem p = some m0 →
      Globalenvs.Genv.find_symbol (Globalenvs.Genv.globalenv p) p.prog_main = some fb →
      initial_state p (.Callstate [] fb (Regmap.init .Vundef) m0)

inductive final_state: state → I32 → Prop where
  | final_state_intro : ∀ rs m r retcode,
      Conventions1.loc_result AST.signature_main = .One r →
      rs r = .Vint retcode →
      final_state (.Returnstate [] rs m) retcode

-- Lean: the extra first argument `S : ExtSpec` is the external-call semantics (Rocq's `Parameter`s
-- of Events.v); the record is Rocq's `Semantics` (common/Smallstep.lean).
def semantics (S : ExtSpec) (rao: function → code → Ptrofs → Prop) (p: program) :
    Smallstep.semantics :=
  Smallstep.Semantics (step S rao) (initial_state p) final_state (Globalenvs.Genv.globalenv p)

/-! # Leaf functions -/

/-- A leaf function is a function that contains no `Mcall` instruction. -/
def is_leaf_function (f: function) : Bool :=
  List.all
    f.fn_code
    (fun i => match i with | .Mcall _ _ => false | _ => true)

/-! Semantic characterization of leaf functions:
    functions in the call stack are never leaf functions. -/

section WF_STATES

variable (S : ExtSpec)
variable (rao: function → code → Ptrofs → Prop)

variable (ge: genv)

inductive wf_frame : stackframe → Prop where
  | wf_stackframe_intro : ∀ fb sp ra c f
        (CODE: Globalenvs.Genv.find_funct_ptr ge fb = some (.Internal f))
        (LEAF: is_leaf_function f = false)
        (TAIL: is_tail c f.fn_code),
      wf_frame (.Stackframe fb sp ra c)

-- Lean: Rocq's `Forall wf_frame s` is written `∀ fr, fr ∈ s → wf_frame ge fr`.
inductive wf_state : state → Prop where
  | wf_normal_state : ∀ s fb sp c rs m f
        (STACK: ∀ fr, fr ∈ s → wf_frame ge fr)
        (CODE: Globalenvs.Genv.find_funct_ptr ge fb = some (.Internal f))
        (TAIL: is_tail c f.fn_code),
      wf_state (.State s fb sp c rs m)
  | wf_call_state : ∀ s fb rs m
        (STACK: ∀ fr, fr ∈ s → wf_frame ge fr),
      wf_state (.Callstate s fb rs m)
  | wf_return_state : ∀ s rs m
        (STACK: ∀ fr, fr ∈ s → wf_frame ge fr),
      wf_state (.Returnstate s rs m)

-- Lean: helper (Rocq: `eauto with coqlib` on `is_tail`).
private theorem tail_next {c c' : code} {i : instruction} (h : is_tail (i :: c) c') :
    is_tail c c' :=
  is_tail_cons_left i c c' h

theorem wf_step :
  ∀ S1 t S2, step S rao ge S1 t S2 → wf_state ge S1 → wf_state ge S2 := by
  intro S1 t S2 hstep hwf
  cases hstep with
  | exec_Mcall s fb sp sig ros c rs m f f' ra hfind hcode hra =>
      cases hwf with
      | wf_normal_state _ _ _ _ _ _ f0 STACK CODE TAIL =>
          rw [hcode] at CODE; cases CODE
          refine .wf_call_state _ _ _ _ ?_
          intro fr hfr
          rcases List.mem_cons.mp hfr with rfl | hfr
          · refine .wf_stackframe_intro _ _ _ _ f hcode ?_ (tail_next TAIL)
            cases E : is_leaf_function f
            · rfl
            · unfold is_leaf_function at E
              have := List.all_eq_true.mp E (.Mcall sig ros) (is_tail_in _ _ _ TAIL)
              simp at this
          · exact STACK fr hfr
  | exec_Mtailcall => cases hwf with | wf_normal_state _ _ _ _ _ _ _ STACK => exact .wf_call_state _ _ _ _ STACK
  | exec_Mgoto s fb f sp lbl c rs m c' hcode hfind =>
      cases hwf with
      | wf_normal_state _ _ _ _ _ _ f0 STACK CODE TAIL =>
          rw [hcode] at CODE; cases CODE
          exact .wf_normal_state _ _ _ _ _ _ f STACK hcode (find_label_tail _ _ _ hfind)
  | exec_Mcond_true s fb f sp cond args lbl c rs m c' rs' _ hcode hfind _ =>
      cases hwf with
      | wf_normal_state _ _ _ _ _ _ f0 STACK CODE TAIL =>
          rw [hcode] at CODE; cases CODE
          exact .wf_normal_state _ _ _ _ _ _ f STACK hcode (find_label_tail _ _ _ hfind)
  | exec_Mjumptable s fb f sp arg tbl c rs m n lbl c' rs' _ _ hcode hfind _ =>
      cases hwf with
      | wf_normal_state _ _ _ _ _ _ f0 STACK CODE TAIL =>
          rw [hcode] at CODE; cases CODE
          exact .wf_normal_state _ _ _ _ _ _ f STACK hcode (find_label_tail _ _ _ hfind)
  | exec_Mreturn => cases hwf with | wf_normal_state _ _ _ _ _ _ _ STACK => exact .wf_return_state _ _ _ STACK
  | exec_function_internal s fb rs m f m1 m2 m3 stk rs' hcode =>
      cases hwf with
      | wf_call_state _ _ _ _ STACK => exact .wf_normal_state _ _ _ _ _ _ f STACK hcode (.is_tail_refl _)
  | exec_function_external => cases hwf with | wf_call_state _ _ _ _ STACK => exact .wf_return_state _ _ _ STACK
  | exec_return s f sp ra c rs m =>
      cases hwf with
      | wf_return_state _ _ _ STACK =>
          have hfr := STACK _ (List.mem_cons_self ..)
          cases hfr with
          | wf_stackframe_intro _ _ _ _ f0 CODE LEAF TAIL =>
              exact .wf_normal_state _ _ _ _ _ _ f0 (fun fr h => STACK fr (List.mem_cons_of_mem _ h))
                CODE TAIL
  | _ =>
      cases hwf with
      | wf_normal_state _ _ _ _ _ _ f0 STACK CODE TAIL =>
          exact .wf_normal_state _ _ _ _ _ _ f0 STACK CODE (tail_next TAIL)

end WF_STATES

theorem wf_initial :
  ∀ p S, initial_state p S → wf_state (Globalenvs.Genv.globalenv p) S := by
  intro p S h
  cases h
  exact .wf_call_state _ _ _ _ (fun _ h => by simp at h)

end CompCert.Mach

/-! Lean: Lean-only conveniences of the previous port, used by the port's proofs (ADAPTATIONS.md
§8.3). -/
namespace CompCert.Mach
/-- Lean: the previous port's type `ReturnAddressOffset` (Rocq: the section variable's type). -/
abbrev ReturnAddressOffset := function → code → Ptrofs → Prop
/-- Lean: the previous port's `reglist regs args` (Rocq's `rs##args`). -/
def reglist (regs : regset) (list : List Machregs.mreg) : List Values.val := list.map regs
namespace Regset
@[simp] theorem getSetOther {reg other : Machregs.mreg} (h : other ≠ reg)
    (value : Values.val) (regs : regset) : Regmap.set reg value regs other = regs other :=
  Regmap.gso _ _ _ _ h
end Regset
end CompCert.Mach
