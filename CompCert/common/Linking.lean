/- ********************************************************************-/
/-                                                                     -/
/-              The Compcert verified compiler                         -/
/-                                                                     -/
/-          Xavier Leroy, INRIA Paris-Rocquencourt                     -/
/-                                                                     -/
/-  Copyright Institut National de Recherche en Informatique et en     -/
/-  Automatique.  All rights reserved.  This file is distributed       -/
/-  under the terms of the GNU Lesser General Public License as        -/
/-  published by the Free Software Foundation, either version 2.1 of   -/
/-  the License, or  (at your option) any later version.               -/
/-  This file is also distributed under the terms of the               -/
/-  INRIA Non-Commercial License Agreement.                            -/
/-                                                                     -/
/- ********************************************************************-/

-- Lean port: Copyright (c) Meta Platforms, Inc. and affiliates.

import CompCert.lib.Coqlib
import CompCert.lib.Maps
import CompCert.common.Errors
import CompCert.common.AST
import CompCert.lean.support.MapsPositive

-- Lean port of CompCert 3.17 common/Linking.v; differences: see docs/mirror/ADAPTATIONS.md

namespace CompCert.Linking

/-! Separate compilation and syntactic linking -/

-- Rocq: Require Import Coqlib Maps Errors AST.
open CompCert.Coqlib CompCert.Maps CompCert.Errors CompCert.AST

/-! This file follows "approach A" from the paper
       "Lightweight Verification of Separate Compilation"
    by Kang, Kim, Hur, Dreyer and Vafeiadis, POPL 2016. -/

/-! # Syntactic linking -/

/-- A syntactic element `A` supports syntactic linking if it is equipped with the following:
- a partial binary operator `link` that produces the result of linking two elements,
  or fails if they cannot be linked (e.g. two definitions that are incompatible);
- a preorder `linkorder` with the meaning that `linkorder a1 a2` holds
  if `a2` can be obtained by linking `a1` with some other syntactic element. -/
class Linker (A : Type) where
  link : A → A → Option A
  linkorder : A → A → Prop
  linkorder_refl : ∀ x, linkorder x x
  linkorder_trans : ∀ x y z, linkorder x y → linkorder y z → linkorder x z
  link_linkorder : ∀ x y z, link x y = some z → linkorder x z ∧ linkorder y z
export Linker (link linkorder linkorder_refl linkorder_trans link_linkorder)

/-- Linking function definitions.  External functions of the `EF_external`
  kind can link with internal function definitions; the result of
  linking is the internal definition.  Two external functions can link
  if they are identical. -/
def link_fundef {F : Type} (fd1 fd2 : fundef F) : Option (fundef F) :=
  match fd1, fd2 with
  | Internal _, Internal _ => none
  | External ef1, External ef2 =>
      if ef1 = ef2 then some (External ef1) else none
  | Internal f, External ef =>
      match ef with | EF_external _id _sg => some (Internal f) | _ => none
  | External ef, Internal f =>
      match ef with | EF_external _id _sg => some (Internal f) | _ => none

inductive linkorder_fundef {F : Type} : fundef F → fundef F → Prop where
  | linkorder_fundef_refl {fd} : linkorder_fundef fd fd
  | linkorder_fundef_ext_int {f id sg} :
      linkorder_fundef (External (EF_external id sg)) (Internal f)
export linkorder_fundef (linkorder_fundef_refl linkorder_fundef_ext_int)

instance Linker_fundef (F : Type) : Linker (fundef F) where
  link := link_fundef
  linkorder := linkorder_fundef
  linkorder_refl := fun _ => linkorder_fundef_refl
  linkorder_trans := by
    intro x y z H H0
    cases H with
    | linkorder_fundef_refl => exact H0
    | linkorder_fundef_ext_int => cases H0; exact linkorder_fundef_ext_int
  link_linkorder := by
    intro x y z H
    cases x with
    | Internal f1 =>
      cases y with
      | Internal f2 => cases H
      | External e =>
        cases e <;> simp [link_fundef] at H
        subst z; exact ⟨linkorder_fundef_refl, linkorder_fundef_ext_int⟩
    | External e =>
      cases y with
      | Internal f2 =>
        cases e <;> simp [link_fundef] at H
        subst z; exact ⟨linkorder_fundef_ext_int, linkorder_fundef_refl⟩
      | External e0 =>
        simp only [link_fundef] at H
        split at H
        · cases H; subst e0; exact ⟨linkorder_fundef_refl, linkorder_fundef_refl⟩
        · cases H

-- Rocq: Global Opaque Linker_fundef.

/-- Linking variable initializers.  We adopt the following conventions:
- an "extern" variable has an empty initialization list;
- a "common" variable has an initialization list of the form `Init_space sz`;
- all other initialization lists correspond to fully defined variables, neither "common" nor "extern". -/
inductive init_class : List init_data → Type where
  | Init_extern : init_class []
  | Init_common : ∀ sz, init_class (Init_space sz :: [])
  | Init_definitive : ∀ il, init_class il
export init_class (Init_extern Init_common Init_definitive)

def classify_init (i : List init_data) : init_class i :=
  match i with
  | [] => Init_extern
  | Init_space sz :: [] => Init_common sz
  | i => Init_definitive i

def link_varinit (i1 i2 : List init_data) : Option (List init_data) :=
  match classify_init i1, classify_init i2 with
  | Init_extern, _ => some i2
  | _, Init_extern => some i1
  | Init_common sz1, _ => if sz1 = init_data_list_size i2 then some i2 else none
  | _, Init_common sz2 => if sz2 = init_data_list_size i1 then some i1 else none
  | _, _ => none

inductive linkorder_varinit : List init_data → List init_data → Prop where
  | linkorder_varinit_refl {il} : linkorder_varinit il il
  | linkorder_varinit_extern {il} : linkorder_varinit [] il
  | linkorder_varinit_common {sz il} :
      il ≠ [] → init_data_list_size il = sz →
      linkorder_varinit (Init_space sz :: []) il
export linkorder_varinit (linkorder_varinit_refl linkorder_varinit_extern linkorder_varinit_common)

instance Linker_varinit : Linker (List init_data) where
  link := link_varinit
  linkorder := linkorder_varinit
  linkorder_refl := fun _ => linkorder_varinit_refl
  linkorder_trans := by
    intro x y z H H0
    cases H with
    | linkorder_varinit_refl => exact H0
    | linkorder_varinit_extern => exact linkorder_varinit_extern
    | linkorder_varinit_common hne hsz =>
      cases H0 with
      | linkorder_varinit_refl => exact linkorder_varinit_common hne hsz
      | linkorder_varinit_extern => exact absurd rfl hne
      | linkorder_varinit_common hne' hsz' =>
        refine linkorder_varinit_common hne' ?_
        subst hsz hsz'
        simp only [init_data_list_size, init_data_size]
        have := init_data_list_size_pos z
        omega
  link_linkorder := by
    intro x y z H
    have key : ∀ (x y : List init_data), link_varinit x y = some z →
        linkorder_varinit x z ∧ linkorder_varinit y z := by
      intro x y H
      unfold link_varinit at H
      split at H
      · cases H; exact ⟨linkorder_varinit_extern, linkorder_varinit_refl⟩
      · cases H; exact ⟨linkorder_varinit_refl, linkorder_varinit_extern⟩
      · rename_i sz1 _ _ _
        split at H
        · cases H; rename_i h
          exact ⟨linkorder_varinit_common (by rintro rfl; simp_all [classify_init]) h.symm,
            linkorder_varinit_refl⟩
        · cases H
      · rename_i sz2 _ _
        split at H
        · cases H; rename_i h
          exact ⟨linkorder_varinit_refl,
            linkorder_varinit_common (by rintro rfl; simp_all [classify_init]) h.symm⟩
        · cases H
      · cases H
    exact key x y H

-- Rocq: Global Opaque Linker_varinit.

/-- Linking variable definitions. -/
def link_vardef {V : Type} [LV : Linker V] (v1 v2 : globvar V) : Option (globvar V) :=
  match link v1.gvar_info v2.gvar_info with
  | none => none
  | some info =>
      match link v1.gvar_init v2.gvar_init with
      | none => none
      | some init =>
          if (v1.gvar_readonly == v2.gvar_readonly)
          && (v1.gvar_volatile == v2.gvar_volatile)
          then some { gvar_info := info, gvar_init := init,
                      gvar_readonly := v1.gvar_readonly,
                      gvar_volatile := v1.gvar_volatile }
          else none

inductive linkorder_vardef {V : Type} [LV : Linker V] : globvar V → globvar V → Prop where
  | linkorder_vardef_intro {info1 info2 i1 i2 ro vo} :
      linkorder info1 info2 →
      linkorder i1 i2 →
      linkorder_vardef (mkglobvar info1 i1 ro vo) (mkglobvar info2 i2 ro vo)
export linkorder_vardef (linkorder_vardef_intro)

instance Linker_vardef (V : Type) [LV : Linker V] : Linker (globvar V) where
  link := link_vardef
  linkorder := linkorder_vardef
  linkorder_refl := by
    intro x; cases x; exact linkorder_vardef_intro (linkorder_refl _) (linkorder_refl _)
  linkorder_trans := by
    intro x y z H H0
    cases H with
    | linkorder_vardef_intro h1 h2 =>
      cases H0 with
      | linkorder_vardef_intro h3 h4 =>
        exact linkorder_vardef_intro (linkorder_trans _ _ _ h1 h3) (linkorder_trans _ _ _ h2 h4)
  link_linkorder := by
    intro x y z H
    obtain ⟨f1, i1, r1, v1⟩ := x
    obtain ⟨f2, i2, r2, v2⟩ := y
    simp only [link_vardef] at H
    cases LF : link f1 f2 with
    | none => rw [LF] at H; cases H
    | some f =>
      rw [LF] at H
      cases LI : link i1 i2 with
      | none => rw [LI] at H; cases H
      | some i =>
        rw [LI] at H
        simp only at H
        split at H
        · rename_i hc
          simp only [Bool.and_eq_true, beq_iff_eq] at hc
          obtain ⟨rfl, rfl⟩ := hc
          cases H
          have A := link_linkorder _ _ _ LF
          have B := link_linkorder _ _ _ LI
          exact ⟨linkorder_vardef_intro A.1 B.1, linkorder_vardef_intro A.2 B.2⟩
        · cases H

-- Rocq: Global Opaque Linker_vardef.

/-- A trivial linker for the trivial var info `unit`. -/
instance Linker_unit : Linker Unit where
  link := fun _x _y => some ()
  linkorder := fun _x _y => True
  linkorder_refl := fun _ => trivial
  linkorder_trans := fun _ _ _ _ _ => trivial
  link_linkorder := fun _ _ _ _ => ⟨trivial, trivial⟩

-- Rocq: Global Opaque Linker_unit.

/-! Linking global definitions -/

def link_def {F V : Type} [LF : Linker F] [LV : Linker V] (gd1 gd2 : globdef F V) :
    Option (globdef F V) :=
  match gd1, gd2 with
  | Gfun f1, Gfun f2 =>
      match link f1 f2 with | some f => some (Gfun f) | none => none
  | Gvar v1, Gvar v2 =>
      match link v1 v2 with | some v => some (Gvar v) | none => none
  | _, _ => none

inductive linkorder_def {F V : Type} [LF : Linker F] [LV : Linker V] :
    globdef F V → globdef F V → Prop where
  | linkorder_def_fun {fd1 fd2} :
      linkorder fd1 fd2 →
      linkorder_def (Gfun fd1) (Gfun fd2)
  | linkorder_def_var {v1 v2} :
      linkorder v1 v2 →
      linkorder_def (Gvar v1) (Gvar v2)
export linkorder_def (linkorder_def_fun linkorder_def_var)

instance Linker_def (F V : Type) [LF : Linker F] [LV : Linker V] : Linker (globdef F V) where
  link := link_def
  linkorder := linkorder_def
  linkorder_refl := by
    intro x; cases x
    · exact linkorder_def_fun (linkorder_refl _)
    · exact linkorder_def_var (linkorder_refl _)
  linkorder_trans := by
    intro x y z H H0
    cases H with
    | linkorder_def_fun h => cases H0 with
      | linkorder_def_fun h' => exact linkorder_def_fun (linkorder_trans _ _ _ h h')
    | linkorder_def_var h => cases H0 with
      | linkorder_def_var h' => exact linkorder_def_var (linkorder_trans _ _ _ h h')
  link_linkorder := by
    intro x y z H
    cases x with
    | Gfun f1 =>
      cases y with
      | Gfun f2 =>
        simp only [link_def] at H
        cases L : link f1 f2 with
        | none => rw [L] at H; cases H
        | some f =>
          rw [L] at H; cases H
          have := link_linkorder _ _ _ L
          exact ⟨linkorder_def_fun this.1, linkorder_def_fun this.2⟩
      | Gvar _ => cases H
    | Gvar v1 =>
      cases y with
      | Gfun _ => cases H
      | Gvar v2 =>
        simp only [link_def] at H
        cases L : link v1 v2 with
        | none => rw [L] at H; cases H
        | some v =>
          rw [L] at H; cases H
          have := link_linkorder _ _ _ L
          exact ⟨linkorder_def_var this.1, linkorder_def_var this.2⟩

-- Rocq: Global Opaque Linker_def.

/-! Linking two compilation units.  Compilation units are represented like
  whole programs using the type `program F V`.  If a name has
  a global definition in one unit but not in the other, this definition
  is left unchanged in the result of the link.  If a name has
  global definitions in both units, and is public (not static) in both,
  the two definitions are linked as per `Linker_def` above.

  If one or both definitions are static (not public), we should ideally
  rename it so that it can be kept unchanged in the result of the link.
  This would require a general notion of renaming of global identifiers
  in programs that we do not have yet.  Hence, as a first step, linking
  is undefined if static definitions with the same name appear in both
  compilation units. -/

section LINKER_PROG

variable {F V : Type} [LF : Linker F] [LV : Linker V] (p1 p2 : program F V)

local notation "dm1" => prog_defmap p1
local notation "dm2" => prog_defmap p2

def link_prog_check (x : ident) (gd1 : globdef F V) : Bool :=
  match PTree.get x dm2 with
  | none => true
  | some gd2 =>
      decide (x ∈ p1.prog_public)
      && decide (x ∈ p2.prog_public)
      && match link gd1 gd2 with | some _ => true | none => false

omit p1 p2 in
def link_prog_merge (o1 o2 : Option (globdef F V)) : Option (globdef F V) :=
  match o1, o2 with
  | none, _ => o2
  | _, none => o1
  | some gd1, some gd2 => link gd1 gd2

def link_prog : Option (program F V) :=
  if decide (p1.prog_main = p2.prog_main)
  && PTree_Properties.for_all dm1 (link_prog_check p1 p2) then
    some { prog_main := p1.prog_main,
           prog_public := p1.prog_public ++ p2.prog_public,
           prog_defs := PTree.elements (PTree.combine link_prog_merge dm1 dm2) }
  else
    none

theorem link_prog_inv :
    ∀ p,
    link_prog p1 p2 = some p →
        p1.prog_main = p2.prog_main
     ∧ (∀ id gd1 gd2,
           PTree.get id dm1 = some gd1 → PTree.get id dm2 = some gd2 →
           id ∈ p1.prog_public ∧ id ∈ p2.prog_public ∧ ∃ gd, link gd1 gd2 = some gd)
    ∧ p = { prog_main := p1.prog_main,
            prog_public := p1.prog_public ++ p2.prog_public,
            prog_defs := PTree.elements (PTree.combine link_prog_merge dm1 dm2) } := by
  intro p E
  unfold link_prog at E
  split at E
  · rename_i C
    cases E
    simp only [Bool.and_eq_true, decide_eq_true_eq] at C
    obtain ⟨hmain, C⟩ := C
    rw [PTree_Properties.for_all_correct] at C
    refine ⟨hmain, ?_, rfl⟩
    intro id gd1 gd2 H0 H1
    have := C id gd1 H0
    unfold link_prog_check at this
    rw [H1] at this
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    obtain ⟨⟨h1, h2⟩, h3⟩ := this
    refine ⟨h1, h2, ?_⟩
    cases L : link gd1 gd2 with
    | none => rw [L] at h3; cases h3
    | some g => exact ⟨g, rfl⟩
  · cases E

theorem link_prog_succeeds :
    p1.prog_main = p2.prog_main →
    (∀ id gd1 gd2,
        PTree.get id dm1 = some gd1 → PTree.get id dm2 = some gd2 →
        id ∈ p1.prog_public ∧ id ∈ p2.prog_public ∧ link gd1 gd2 ≠ none) →
    link_prog p1 p2 =
      some { prog_main := p1.prog_main,
             prog_public := p1.prog_public ++ p2.prog_public,
             prog_defs := PTree.elements (PTree.combine link_prog_merge dm1 dm2) } := by
  intro H H0
  unfold link_prog
  have C : PTree_Properties.for_all dm1 (link_prog_check p1 p2) = true := by
    rw [PTree_Properties.for_all_correct]
    intro x gd1 G1
    unfold link_prog_check
    cases G2 : PTree.get x dm2 with
    | none => rfl
    | some gd2 =>
      obtain ⟨P, Q, R⟩ := H0 x gd1 gd2 G1 G2
      simp only [P, Q, decide_true, Bool.true_and]
      cases L : link gd1 gd2 with
      | none => exact absurd L R
      | some _ => rfl
  rw [if_pos]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨H, C⟩

omit LF LV p1 p2 in
theorem prog_defmap_elements :
    ∀ (m : PTree.t (globdef F V)) pub mn x,
    PTree.get x (prog_defmap { prog_defs := PTree.elements m, prog_public := pub,
                               prog_main := mn }) = PTree.get x m := by
  intro m pub mn x
  unfold prog_defmap; exact PTree_Properties.of_list_elements m x

end LINKER_PROG

instance Linker_prog (F V : Type) [LF : Linker F] [LV : Linker V] : Linker (program F V) where
  link := link_prog
  linkorder := fun p1 p2 =>
     p1.prog_main = p2.prog_main
  ∧ p1.prog_public ⊆ p2.prog_public
  ∧ ∀ id gd1,
     PTree.get id (prog_defmap p1) = some gd1 →
     ∃ gd2,
        PTree.get id (prog_defmap p2) = some gd2
     ∧ linkorder gd1 gd2
     ∧ (¬ id ∈ p2.prog_public → gd2 = gd1)
  linkorder_refl := by
    intro x
    refine ⟨rfl, fun _ h => h, ?_⟩
    intro id gd1 h
    exact ⟨gd1, h, linkorder_refl _, fun _ => rfl⟩
  linkorder_trans := by
    intro x y z ⟨H1, H2, H3⟩ ⟨H4, H5, H6⟩
    refine ⟨H1.trans H4, fun a h => H5 (H2 h), ?_⟩
    intro id gd1 h
    obtain ⟨gd2, P, Q, R⟩ := H3 id gd1 h
    obtain ⟨gd3, U, X, Y⟩ := H6 id gd2 P
    refine ⟨gd3, U, linkorder_trans _ _ _ Q X, ?_⟩
    intro hz
    rw [Y hz]
    exact R (fun hy => hz (H5 hy))
  link_linkorder := by
    intro x y z H
    obtain ⟨L1, L2, L3⟩ := link_prog_inv x y z H
    subst z
    refine ⟨⟨rfl, fun a h => List.mem_append_left _ h, ?_⟩,
            ⟨L1.symm, fun a h => List.mem_append_right _ h, ?_⟩⟩
    · intro id gd1 H
      rw [prog_defmap_elements, PTree.gcombine _ rfl, H]
      cases GD2 : PTree.get id (prog_defmap y) with
      | some gd2 =>
        obtain ⟨P, Q, gd, R⟩ := L2 id gd1 gd2 H GD2
        refine ⟨gd, R, (link_linkorder _ _ _ R).1, ?_⟩
        intro h; exact absurd (List.mem_append_left _ P) h
      | none => exact ⟨gd1, rfl, linkorder_refl _, fun _ => rfl⟩
    · intro id gd1 H
      rw [prog_defmap_elements, PTree.gcombine _ rfl, H]
      cases GD2 : PTree.get id (prog_defmap x) with
      | some gd2 =>
        obtain ⟨P, Q, gd, R⟩ := L2 id gd2 gd1 GD2 H
        refine ⟨gd, R, (link_linkorder _ _ _ R).2, ?_⟩
        intro h; exact absurd (List.mem_append_right _ Q) h
      | none => exact ⟨gd1, rfl, linkorder_refl _, fun _ => rfl⟩

theorem prog_defmap_linkorder :
    ∀ {F V : Type} [Linker F] [Linker V] (p1 p2 : program F V) id gd1,
    linkorder p1 p2 →
    PTree.get id (prog_defmap p1) = some gd1 →
    ∃ gd2, PTree.get id (prog_defmap p2) = some gd2 ∧ linkorder gd1 gd2 := by
  intro F V LF LV p1 p2 id gd1 H H0
  obtain ⟨_, _, C⟩ := H
  obtain ⟨gd2, P, Q, _⟩ := C id gd1 H0
  exact ⟨gd2, P, Q⟩

-- Rocq: Global Opaque Linker_prog.

/-! # Matching between two programs -/

/-! The following is a relational presentation of program transformations,
  e.g. `transf_partial_program` from module `AST`.  -/

/-! To capture the possibility of separate compilation, we parameterize
  the `match_fundef` relation between function definitions with
  a context, e.g. the compilation unit from which the function definition comes.
  This unit is characterized as any program that is in the `linkorder`
  relation with the final, whole program. -/

section MATCH_PROGRAM_GENERIC

-- Lean: Rocq's `Context` also binds `{LF: Linker F1} {LV: Linker V1}`, which no declaration of
-- the section uses (Rocq drops them); they are not declared here, as Lean would include them.
variable {C F1 V1 F2 V2 : Type} [LC : Linker C]
variable (match_fundef : C → F1 → F2 → Prop)
variable (match_varinfo : V1 → V2 → Prop)

inductive match_globvar : globvar V1 → globvar V2 → Prop where
  | match_globvar_intro {i1 i2 init ro vo} :
      match_varinfo i1 i2 →
      match_globvar (mkglobvar i1 init ro vo) (mkglobvar i2 init ro vo)
export match_globvar (match_globvar_intro)

inductive match_globdef (ctx : C) : globdef F1 V1 → globdef F2 V2 → Prop where
  | match_globdef_fun {ctx' f1 f2} :
      linkorder ctx' ctx →
      match_fundef ctx' f1 f2 →
      match_globdef ctx (Gfun f1) (Gfun f2)
  | match_globdef_var {v1 v2} :
      match_globvar match_varinfo v1 v2 →
      match_globdef ctx (Gvar v1) (Gvar v2)
export match_globdef (match_globdef_fun match_globdef_var)

def match_ident_globdef
     (ctx : C) (ig1 : ident × globdef F1 V1) (ig2 : ident × globdef F2 V2) : Prop :=
  ig1.1 = ig2.1 ∧ match_globdef match_fundef match_varinfo ctx ig1.2 ig2.2

def match_program_gen (ctx : C) (p1 : program F1 V1) (p2 : program F2 V2) : Prop :=
  list_forall2 (match_ident_globdef match_fundef match_varinfo ctx) p1.prog_defs p2.prog_defs
  ∧ p2.prog_main = p1.prog_main
  ∧ p2.prog_public = p1.prog_public

theorem match_program_defmap :
    ∀ ctx p1 p2, match_program_gen match_fundef match_varinfo ctx p1 p2 →
    ∀ id, option_rel (match_globdef match_fundef match_varinfo ctx)
      (PTree.get id (prog_defmap p1)) (PTree.get id (prog_defmap p2)) := by
  intro ctx p1 p2 H id
  exact PTree_Properties.of_list_related _ id _ _ H.1

theorem match_program_gen_main :
    ∀ ctx p1 p2, match_program_gen match_fundef match_varinfo ctx p1 p2 →
    p2.prog_main = p1.prog_main := by
  intro ctx p1 p2 H; exact H.2.1

theorem match_program_public :
    ∀ ctx p1 p2, match_program_gen match_fundef match_varinfo ctx p1 p2 →
    p2.prog_public = p1.prog_public := by
  intro ctx p1 p2 H; exact H.2.2

end MATCH_PROGRAM_GENERIC

/-! In many cases, the context for `match_program_gen` is the source program or
  source compilation unit itself.  We provide a specialized definition for this case. -/

def match_program {F1 V1 F2 V2 : Type} [LF : Linker F1] [LV : Linker V1]
                  (match_fundef : program F1 V1 → F1 → F2 → Prop)
                  (match_varinfo : V1 → V2 → Prop)
                  (p1 : program F1 V1) (p2 : program F2 V2) : Prop :=
  match_program_gen match_fundef match_varinfo p1 p1 p2

theorem match_program_main :
    ∀ {F1 V1 F2 V2 : Type} [Linker F1] [Linker V1]
      {match_fundef : program F1 V1 → F1 → F2 → Prop}
      {match_varinfo : V1 → V2 → Prop}
      {p1 : program F1 V1} {p2 : program F2 V2},
    match_program match_fundef match_varinfo p1 p2 → p2.prog_main = p1.prog_main := by
  intro F1 V1 F2 V2 LF LV match_fundef match_varinfo p1 p2 H; exact H.2.1

/-
Lemma match_program_implies:
  forall (A B V W: Type) (LA: Linker A) (LV: Linker V)
         (match_fundef1 match_fundef2: program A V -> A -> B -> Prop)
         (match_varinfo1 match_varinfo2: V -> W -> Prop)
         p p',
  match_program match_fundef1 match_varinfo1 p p' ->
  (forall cu a b, match_fundef1 cu a b -> linkorder cu p -> match_fundef2 cu a b) ->
  (forall v w, match_varinfo1 v w -> match_varinfo2 v w) ->
  match_program match_fundef2 match_varinfo2 p p'.
Proof.
  intros. destruct H as [P Q]. split; auto.
  eapply list_forall2_imply; eauto.
  intros. inv H3. split; auto. inv H5.
  econstructor; eauto.
  constructor. inv H7; constructor; auto.
Qed.
-/

/-! Relation between the program transformation functions from `AST`
  and the `match_program` predicate. -/

theorem match_transform_partial_program2 :
    ∀ {C F1 V1 F2 V2 : Type} [Linker C] [Linker F1] [Linker V1]
      (match_fundef : C → F1 → F2 → Prop)
      (match_varinfo : V1 → V2 → Prop)
      (transf_fun : ident → F1 → res F2)
      (transf_var : ident → V1 → res V2)
      (ctx : C) (p : program F1 V1) (tp : program F2 V2),
    transform_partial_program2 transf_fun transf_var p = OK tp →
    (∀ i f tf, transf_fun i f = OK tf → match_fundef ctx f tf) →
    (∀ i v tv, transf_var i v = OK tv → match_varinfo v tv) →
    match_program_gen match_fundef match_varinfo ctx p tp := by
  intro C F1 V1 F2 V2 LC LF LV match_fundef match_varinfo transf_fun transf_var ctx p tp
    H H0 H1
  unfold transform_partial_program2 at H
  obtain ⟨x, EQ, H'⟩ := bind_inversion _ _ _ H
  clear H
  cases H'
  refine ⟨?_, rfl, rfl⟩
  simp only
  revert x EQ
  generalize p.prog_defs = l
  induction l with
  | nil =>
    intro x EQ; cases EQ; exact list_forall2_nil
  | cons ig l ih =>
    intro x EQ
    obtain ⟨i, g⟩ := ig
    cases g with
    | Gfun f =>
      simp only [transf_globdefs] at EQ
      cases TF : transf_fun i f with
      | Error _ => rw [TF] at EQ; cases EQ
      | OK tf =>
        rw [TF] at EQ
        obtain ⟨tl, EQ', E⟩ := bind_inversion _ _ _ EQ
        cases E
        exact list_forall2_cons _ _ _ _
          ⟨rfl, match_globdef_fun (linkorder_refl _) (H0 i f tf TF)⟩ (ih tl EQ')
    | Gvar v =>
      simp only [transf_globdefs] at EQ
      cases TV : transf_globvar transf_var i v with
      | Error _ => rw [TV] at EQ; cases EQ
      | OK tv =>
        rw [TV] at EQ
        obtain ⟨tl, EQ', E⟩ := bind_inversion _ _ _ EQ
        cases E
        refine list_forall2_cons _ _ _ _ ⟨rfl, match_globdef_var ?_⟩ (ih tl EQ')
        unfold transf_globvar at TV
        obtain ⟨info', TI, E⟩ := bind_inversion _ _ _ TV
        cases E
        obtain ⟨info, init, ro, vo⟩ := v
        exact match_globvar.match_globvar_intro (H1 i info info' TI)

theorem match_transform_partial_program_contextual :
    ∀ {A B V : Type} [Linker A] [Linker V]
      (match_fundef : program A V → A → B → Prop)
      (transf_fun : A → res B)
      (p : program A V) (tp : program B V),
    transform_partial_program transf_fun p = OK tp →
    (∀ f tf, transf_fun f = OK tf → match_fundef p f tf) →
    match_program match_fundef Eq p tp := by
  intro A B V LA LV match_fundef transf_fun p tp H H0
  refine match_transform_partial_program2 _ _ _ _ _ _ _ H ?_ ?_
  · intro i f tf h; exact H0 f tf h
  · intro i v tv h; cases h; rfl

theorem match_transform_program_contextual :
    ∀ {A B V : Type} [Linker A] [Linker V]
      (match_fundef : program A V → A → B → Prop)
      (transf_fun : A → B)
      (p : program A V),
    (∀ f, match_fundef p f (transf_fun f)) →
    match_program match_fundef Eq p (transform_program transf_fun p) := by
  intro A B V LA LV match_fundef transf_fun p H
  refine match_transform_partial_program_contextual _ (fun f => OK (transf_fun f)) _ _
    (transform_program_partial_program transf_fun p) ?_
  intro f tf h; cases h; exact H f

/-! The following two theorems are simpler versions for the case where the
  function transformation does not depend on the compilation unit. -/

theorem match_transform_partial_program :
    ∀ {A B V : Type} [Linker A] [Linker V]
      (transf_fun : A → res B)
      (p : program A V) (tp : program B V),
    transform_partial_program transf_fun p = OK tp →
    match_program (fun _cu f tf => transf_fun f = OK tf) Eq p tp := by
  intro A B V LA LV transf_fun p tp H
  refine match_transform_partial_program2 _ _ _ _ _ _ _ H ?_ ?_
  · intro i f tf h; exact h
  · intro i v tv h; cases h; rfl

theorem match_transform_program :
    ∀ {A B V : Type} [Linker A] [Linker V]
      (transf : A → B)
      (p : program A V),
    match_program (fun _cu f tf => tf = transf f) Eq p (transform_program transf p) := by
  intro A B V LA LV transf p
  exact match_transform_program_contextual _ _ _ (fun _ => rfl)

/-! # Commutation between linking and program transformations -/

section LINK_MATCH_PROGRAM

variable {C F1 V1 F2 V2 : Type} [LC : Linker C] [LF1 : Linker F1] [LF2 : Linker F2]
  [LV1 : Linker V1] [LV2 : Linker V2]
variable (match_fundef : C → F1 → F2 → Prop)
variable (match_varinfo : V1 → V2 → Prop)

-- Rocq: Local Transparent Linker_vardef Linker_def Linker_prog.

variable (link_match_fundef :
  ∀ ctx1 ctx2 f1 tf1 f2 tf2 f,
  link f1 f2 = some f →
  match_fundef ctx1 f1 tf1 → match_fundef ctx2 f2 tf2 →
  ∃ tf, link tf1 tf2 = some tf ∧ (match_fundef ctx1 f tf ∨ match_fundef ctx2 f tf))

variable (link_match_varinfo :
  ∀ v1 tv1 v2 tv2 v,
  link v1 v2 = some v →
  match_varinfo v1 tv1 → match_varinfo v2 tv2 →
  ∃ tv, link tv1 tv2 = some tv ∧ match_varinfo v tv)

include link_match_varinfo in
theorem link_match_globvar :
    ∀ v1 tv1 v2 tv2 v,
    link v1 v2 = some v →
    match_globvar match_varinfo v1 tv1 → match_globvar match_varinfo v2 tv2 →
    ∃ tv, link tv1 tv2 = some tv ∧ match_globvar match_varinfo v tv := by
  intro v1 tv1 v2 tv2 v H H0 H1
  cases H0 with
  | @match_globvar_intro i1 i2 init ro vo h1 =>
  cases H1 with
  | @match_globvar_intro i0 i3 init0 ro0 vo0 h2 =>
  change link_vardef _ _ = some v at H
  change ∃ tv, link_vardef _ _ = some tv ∧ _
  simp only [link_vardef] at H ⊢
  cases LINFO : link i1 i0 with
  | none => rw [LINFO] at H; cases H
  | some info' =>
    rw [LINFO] at H
    cases LINIT : link init init0 with
    | none => rw [LINIT] at H; cases H
    | some init' =>
      rw [LINIT] at H
      simp only at H
      split at H
      · rename_i hc
        cases H
        obtain ⟨tinfo, P, Q⟩ := link_match_varinfo _ _ _ _ _ LINFO h1 h2
        rw [P]
        simp only [hc, if_true]
        exact ⟨_, rfl, match_globvar.match_globvar_intro Q⟩
      · cases H

include link_match_fundef link_match_varinfo in
theorem link_match_globdef :
    ∀ ctx1 ctx2 ctx g1 tg1 g2 tg2 g,
    linkorder ctx1 ctx → linkorder ctx2 ctx →
    link g1 g2 = some g →
    match_globdef match_fundef match_varinfo ctx1 g1 tg1 →
    match_globdef match_fundef match_varinfo ctx2 g2 tg2 →
    ∃ tg, link tg1 tg2 = some tg ∧ match_globdef match_fundef match_varinfo ctx g tg := by
  intro ctx1 ctx2 ctx g1 tg1 g2 tg2 g H H0 H1 H2 H3
  change link_def _ _ = some g at H1
  change ∃ tg, link_def _ _ = some tg ∧ _
  cases H2 with
  | @match_globdef_fun ctx1' f1 tf1 lo1 m1 =>
    cases H3 with
    | @match_globdef_fun ctx2' f2 tf2 lo2 m2 =>
      simp only [link_def] at H1 ⊢
      cases LF : link f1 f2 with
      | none => rw [LF] at H1; cases H1
      | some f =>
        rw [LF] at H1; cases H1
        obtain ⟨tf, P, Q⟩ := link_match_fundef _ _ _ _ _ _ _ LF m1 m2
        rw [P]
        refine ⟨_, rfl, ?_⟩
        rcases Q with Q | Q
        · exact match_globdef_fun (linkorder_trans _ _ _ lo1 H) Q
        · exact match_globdef_fun (linkorder_trans _ _ _ lo2 H0) Q
    | match_globdef_var _ => cases H1
  | @match_globdef_var v1 tv1 m1 =>
    cases H3 with
    | match_globdef_fun _ _ => cases H1
    | @match_globdef_var v2 tv2 m2 =>
      simp only [link_def] at H1 ⊢
      cases LV : link v1 v2 with
      | none => rw [LV] at H1; cases H1
      | some v =>
        rw [LV] at H1; cases H1
        obtain ⟨tv, P, Q⟩ := link_match_globvar match_varinfo link_match_varinfo _ _ _ _ _ LV m1 m2
        rw [P]
        exact ⟨_, rfl, match_globdef_var Q⟩

omit LF1 LF2 LV1 LV2 in
theorem match_globdef_linkorder :
    ∀ ctx ctx' g tg,
    match_globdef match_fundef match_varinfo ctx g tg →
    linkorder ctx ctx' →
    match_globdef match_fundef match_varinfo ctx' g tg := by
  intro ctx ctx' g tg H H0
  cases H with
  | match_globdef_fun lo m => exact match_globdef_fun (linkorder_trans _ _ _ lo H0) m
  | match_globdef_var m => exact match_globdef_var m

include link_match_fundef link_match_varinfo in
theorem link_match_program :
    ∀ ctx1 ctx2 ctx p1 p2 tp1 tp2 p,
    link p1 p2 = some p →
    match_program_gen match_fundef match_varinfo ctx1 p1 tp1 →
    match_program_gen match_fundef match_varinfo ctx2 p2 tp2 →
    linkorder ctx1 ctx → linkorder ctx2 ctx →
    ∃ tp, link tp1 tp2 = some tp ∧ match_program_gen match_fundef match_varinfo ctx p tp := by
  intro ctx1 ctx2 ctx p1 p2 tp1 tp2 p H H0 H1 H2 H3
  obtain ⟨P, Q, R⟩ := link_prog_inv _ _ _ H
  obtain ⟨A1, B1, C1⟩ := H0
  obtain ⟨A2, B2, C2⟩ := H1
  refine ⟨_, link_prog_succeeds tp1 tp2 ?_ ?_, ?_⟩
  · rw [B1, B2]; exact P
  · intro id gd1 gd2 H4 H5
    have R1 := match_program_defmap match_fundef match_varinfo _ _ _ ⟨A1, B1, C1⟩ id
    have R2 := match_program_defmap match_fundef match_varinfo _ _ _ ⟨A2, B2, C2⟩ id
    rw [H4] at R1; rw [H5] at R2
    generalize E1 : PTree.get id (prog_defmap p1) = o1 at R1
    generalize E2 : PTree.get id (prog_defmap p2) = o2 at R2
    cases R1 with
    | option_rel_some x _ h1 =>
    cases R2 with
    | option_rel_some y _ h2 =>
    obtain ⟨X, Y, gd, Z⟩ := Q id x y E1 E2
    obtain ⟨tg, TL, _⟩ := link_match_globdef match_fundef match_varinfo link_match_fundef
      link_match_varinfo _ _ _ _ _ _ _ _ H2 H3 Z h1 h2
    refine ⟨?_, ?_, ?_⟩
    · rw [C1]; exact X
    · rw [C2]; exact Y
    · rw [TL]; intro h; cases h
  · refine ⟨?_, ?_, ?_⟩
    · rw [R]
      apply PTree.elements_canonical_order'
      intro id
      rw [PTree.gcombine _ rfl, PTree.gcombine _ rfl]
      have R1 := match_program_defmap match_fundef match_varinfo _ _ _ ⟨A1, B1, C1⟩ id
      have R2 := match_program_defmap match_fundef match_varinfo _ _ _ ⟨A2, B2, C2⟩ id
      generalize E1 : PTree.get id (prog_defmap p1) = o1 at R1 ⊢
      generalize E2 : PTree.get id (prog_defmap p2) = o2 at R2 ⊢
      generalize PTree.get id (prog_defmap tp1) = to1 at R1 ⊢
      generalize PTree.get id (prog_defmap tp2) = to2 at R2 ⊢
      cases R1 with
      | option_rel_none =>
        cases R2 with
        | option_rel_none => exact option_rel_none
        | option_rel_some _ _ h2 =>
          exact option_rel_some _ _ (match_globdef_linkorder match_fundef match_varinfo _ _ _ _ h2 H3)
      | option_rel_some x tx h1 =>
        cases R2 with
        | option_rel_none =>
          exact option_rel_some _ _ (match_globdef_linkorder match_fundef match_varinfo _ _ _ _ h1 H2)
        | option_rel_some y ty h2 =>
          obtain ⟨X, Y, gd, Z⟩ := Q id x y E1 E2
          obtain ⟨tg, TL, MG⟩ := link_match_globdef match_fundef match_varinfo link_match_fundef
            link_match_varinfo _ _ _ _ _ _ _ _ H2 H3 Z h1 h2
          simp only [link_prog_merge, Z, TL]
          exact option_rel_some _ _ MG
    · rw [R]; exact B1
    · rw [R]; simp only; rw [C1, C2]

end LINK_MATCH_PROGRAM

/-! We now wrap this commutation diagram into a class, and provide some common instances. -/

class TransfLink {A B : Type} [LA : Linker A] [LB : Linker B] (transf : A → B → Prop) : Prop where
  transf_link :
    ∀ (p1 p2 : A) (tp1 tp2 : B) (p : A),
    link p1 p2 = some p →
    transf p1 tp1 → transf p2 tp2 →
    ∃ tp, link tp1 tp2 = some tp ∧ transf p tp
export TransfLink (transf_link)

theorem link_transf_partial_fundef :
    ∀ {A B : Type} (tr1 tr2 : A → res B) (f1 f2 : fundef A) (tf1 tf2 : fundef B) (f : fundef A),
    link f1 f2 = some f →
    transf_partial_fundef tr1 f1 = OK tf1 →
    transf_partial_fundef tr2 f2 = OK tf2 →
    ∃ tf,
        link tf1 tf2 = some tf
    ∧ (transf_partial_fundef tr1 f = OK tf ∨ transf_partial_fundef tr2 f = OK tf) := by
  -- Rocq: Local Transparent Linker_fundef.
  intro A B tr1 tr2 f1 f2 tf1 tf2 f H H0 H1
  change link_fundef _ _ = some f at H
  change ∃ tf, link_fundef _ _ = some tf ∧ _
  cases f1 with
  | Internal f1 =>
    obtain ⟨x, EQ, E⟩ := bind_inversion _ _ _ H0; cases E
    cases f2 with
    | Internal f2 => cases H
    | External ef2 =>
      cases H1
      cases ef2 <;> simp [link_fundef] at H
      subst f
      exact ⟨Internal x, rfl, Or.inl (by simp [transf_partial_fundef, EQ, Errors.bind])⟩
  | External ef1 =>
    cases H0
    cases f2 with
    | Internal f2 =>
      obtain ⟨x, EQ, E⟩ := bind_inversion _ _ _ H1; cases E
      cases ef1 <;> simp [link_fundef] at H
      subst f
      exact ⟨Internal x, rfl, Or.inr (by simp [transf_partial_fundef, EQ, Errors.bind])⟩
    | External ef2 =>
      cases H1
      simp only [link_fundef] at H
      split at H
      · cases H; rename_i h; subst h
        exact ⟨External ef1, by simp [link_fundef], Or.inl rfl⟩
      · cases H

instance TransfPartialContextualLink
    {A B C V : Type} [LV : Linker V]
    (tr_fun : C → A → res B)
    (ctx_for : program (fundef A) V → C) :
    TransfLink (fun (p1 : program (fundef A) V) (p2 : program (fundef B) V) =>
                match_program
                  (fun cu f tf => AST.transf_partial_fundef (tr_fun (ctx_for cu)) f = OK tf)
                  Eq p1 p2) where
  transf_link := by
    intro p1 p2 tp1 tp2 p H H0 H1
    obtain ⟨LO1, LO2⟩ := link_linkorder _ _ _ H
    refine link_match_program _ _ ?_ ?_ _ _ _ _ _ _ _ _ H H0 H1 LO1 LO2
    · intro ctx1 ctx2 f1 tf1 f2 tf2 f L M1 M2
      exact link_transf_partial_fundef _ _ _ _ _ _ _ L M1 M2
    · intro v1 tv1 v2 tv2 v L E1 E2; subst E1 E2; exact ⟨v, L, rfl⟩

instance TransfPartialContextualLink2
    {A B C D V : Type} [LV : Linker V]
    (tr_fun : C → D → A → res B)
    (ctx1_for : program (fundef A) V → C)
    (ctx2_for : program (fundef A) V → D) :
    TransfLink (fun (p1 : program (fundef A) V) (p2 : program (fundef B) V) =>
                match_program
                  (fun cu f tf =>
                    AST.transf_partial_fundef (tr_fun (ctx1_for cu) (ctx2_for cu)) f = OK tf)
                  Eq p1 p2) where
  transf_link := by
    intro p1 p2 tp1 tp2 p H H0 H1
    obtain ⟨LO1, LO2⟩ := link_linkorder _ _ _ H
    refine link_match_program _ _ ?_ ?_ _ _ _ _ _ _ _ _ H H0 H1 LO1 LO2
    · intro ctx1 ctx2 f1 tf1 f2 tf2 f L M1 M2
      exact link_transf_partial_fundef _ _ _ _ _ _ _ L M1 M2
    · intro v1 tv1 v2 tv2 v L E1 E2; subst E1 E2; exact ⟨v, L, rfl⟩

instance TransfPartialLink
    {A B V : Type} [LV : Linker V]
    (tr_fun : A → res B) :
    TransfLink (fun (p1 : program (fundef A) V) (p2 : program (fundef B) V) =>
                match_program
                  (fun _cu f tf => AST.transf_partial_fundef tr_fun f = OK tf)
                  Eq p1 p2) where
  transf_link := by
    intro p1 p2 tp1 tp2 p H H0 H1
    obtain ⟨LO1, LO2⟩ := link_linkorder _ _ _ H
    refine link_match_program _ _ ?_ ?_ _ _ _ _ _ _ _ _ H H0 H1 LO1 LO2
    · intro ctx1 ctx2 f1 tf1 f2 tf2 f L M1 M2
      exact link_transf_partial_fundef _ _ _ _ _ _ _ L M1 M2
    · intro v1 tv1 v2 tv2 v L E1 E2; subst E1 E2; exact ⟨v, L, rfl⟩

/-- Lean: the case analysis shared by the two total instances below (Rocq repeats it). -/
private theorem link_transf_fundef {A B : Type} (tr1 tr2 : A → B) (f1 f2 f : fundef A) :
    link f1 f2 = some f →
    ∃ tf, link (AST.transf_fundef tr1 f1) (AST.transf_fundef tr2 f2) = some tf ∧
      (tf = AST.transf_fundef tr1 f ∨ tf = AST.transf_fundef tr2 f) := by
  intro H
  change link_fundef _ _ = some f at H
  change ∃ tf, link_fundef _ _ = some tf ∧ _
  cases f1 with
  | Internal f1 =>
    cases f2 with
    | Internal f2 => cases H
    | External e => cases e <;> simp [link_fundef] at H; subst f; simp [link_fundef, transf_fundef]
  | External e =>
    cases f2 with
    | Internal f2 => cases e <;> simp [link_fundef] at H; subst f; simp [link_fundef, transf_fundef]
    | External e0 =>
      simp only [link_fundef] at H
      split at H
      · cases H; rename_i h; subst h; simp [link_fundef, transf_fundef]
      · cases H

instance TransfTotallContextualLink
    {A B C V : Type} [LV : Linker V]
    (tr_fun : C → A → B)
    (ctx_for : program (fundef A) V → C) :
    TransfLink (fun (p1 : program (fundef A) V) (p2 : program (fundef B) V) =>
                match_program
                  (fun cu f tf => tf = AST.transf_fundef (tr_fun (ctx_for cu)) f)
                  Eq p1 p2) where
  transf_link := by
    intro p1 p2 tp1 tp2 p H H0 H1
    obtain ⟨LO1, LO2⟩ := link_linkorder _ _ _ H
    refine link_match_program _ _ ?_ ?_ _ _ _ _ _ _ _ _ H H0 H1 LO1 LO2
    · intro ctx1 ctx2 f1 tf1 f2 tf2 f L M1 M2
      subst M1 M2
      exact link_transf_fundef _ _ _ _ _ L
    · intro v1 tv1 v2 tv2 v L E1 E2; subst E1 E2; exact ⟨v, L, rfl⟩

instance TransfTotalLink
    {A B V : Type} [LV : Linker V]
    (tr_fun : A → B) :
    TransfLink (fun (p1 : program (fundef A) V) (p2 : program (fundef B) V) =>
                match_program
                  (fun _cu f tf => tf = AST.transf_fundef tr_fun f)
                  Eq p1 p2) where
  transf_link := by
    intro p1 p2 tp1 tp2 p H H0 H1
    obtain ⟨LO1, LO2⟩ := link_linkorder _ _ _ H
    refine link_match_program _ _ ?_ ?_ _ _ _ _ _ _ _ _ H H0 H1 LO1 LO2
    · intro ctx1 ctx2 f1 tf1 f2 tf2 f L M1 M2
      subst M1 M2
      exact link_transf_fundef _ _ _ _ _ L
    · intro v1 tv1 v2 tv2 v L E1 E2; subst E1 E2; exact ⟨v, L, rfl⟩

/-! # Linking a set of compilation units -/

/-! Here, we take a more general view of linking as taking a nonempty list of compilation units
  and producing a whole program. -/

section LINK_LIST

variable {A : Type} [LA : Linker A]

def link_list (l : nlist A) : Option A :=
  match l with
  | nbase a => some a
  | ncons a l =>
      match link_list l with | none => none | some b => link a b

theorem link_list_linkorder :
    ∀ (a : A) l b, link_list l = some b → nIn a l → linkorder a b := by
  intro a l
  induction l with
  | nbase a0 =>
    intro b H H0
    simp only [link_list] at H; cases H
    simp only [nIn] at H0; subst H0
    exact linkorder_refl _
  | ncons a0 l ih =>
    intro b H H0
    simp only [link_list] at H
    cases LL : link_list l with
    | none => rw [LL] at H; cases H
    | some b' =>
      rw [LL] at H
      have := link_linkorder _ _ _ H
      simp only [nIn] at H0
      rcases H0 with H0 | H0
      · subst H0; exact this.1
      · exact linkorder_trans _ _ _ (ih b' LL H0) this.2

end LINK_LIST

/-! List linking commutes with program transformations, provided the
  transformation commutes with simple (binary) linking. -/

section LINK_LIST_MATCH

variable {A B : Type} [LA : Linker A] [LB : Linker B] (prog_match : A → B → Prop)
  [TL : TransfLink prog_match]

theorem link_list_match :
    ∀ al bl, nlist_forall2 prog_match al bl →
    ∀ a, link_list al = some a →
    ∃ b, link_list bl = some b ∧ prog_match a b := by
  intro al bl H
  induction H with
  | nbase_forall2 a b h =>
    intro a' L
    simp only [link_list] at L; cases L
    exact ⟨b, rfl, h⟩
  | ncons_forall2 a1 al1 b1 bl1 h _ ih =>
    intro a' L
    simp only [link_list] at L
    cases LL : link_list al1 with
    | none => rw [LL] at L; cases L
    | some a1' =>
      rw [LL] at L
      obtain ⟨b', P, Q⟩ := ih a1' LL
      obtain ⟨b'', U, V⟩ := TL.transf_link _ _ _ _ _ L h Q
      refine ⟨b'', ?_, V⟩
      simp only [link_list, P]; exact U

end LINK_LIST_MATCH

/-! # Linking and composition of compilation passes -/

-- Rocq: Set Implicit Arguments.

/-- A generic language is a type of programs and a linker. -/
structure Language : Type 1 where
  mklang ::
  lang_prog : Type
  lang_link : Linker lang_prog
export Language (mklang lang_prog lang_link)

/-- Lean: Rocq's coercion `lang_prog :> Type`. -/
instance : CoeSort Language Type := ⟨Language.lang_prog⟩

/-- Lean: Rocq's `Canonical Structure Language_gen`; Lean has no canonical structures, so the
language must be built explicitly with `Language_gen`. -/
def Language_gen (A : Type) (L : Linker A) : Language := @mklang A L

/-- A compilation pass from language `S` (source) to language `T` (target)
  is a matching relation between `S` programs and `T` programs,
  plus two linkers, one for `S` and one for `T`,
  and a property of commutation with linking. -/
structure Pass (S T : Language) where
  mkpass ::
  pass_match : lang_prog S → lang_prog T → Prop
  pass_match_link : @TransfLink (lang_prog S) (lang_prog T) (lang_link S) (lang_link T) pass_match
export Pass (mkpass pass_match pass_match_link)

/-- Lean: Rocq's coercion `pass_match :> ...`. -/
instance {S T : Language} : CoeFun (Pass S T) (fun _ => lang_prog S → lang_prog T → Prop) :=
  ⟨Pass.pass_match⟩

-- Rocq: Arguments mkpass {S} {T} (pass_match) {pass_match_link}.

def pass_identity (l : Language) : Pass l l :=
  { pass_match := fun p1 p2 => p1 = p2,
    pass_match_link := @TransfLink.mk _ _ (lang_link l) (lang_link l) _ (by
      intro p1 p2 tp1 tp2 p H E1 E2
      subst E1 E2; exact ⟨p, H, rfl⟩) }

def pass_compose {l1 l2 l3 : Language} (pass : Pass l1 l2) (pass' : Pass l2 l3) : Pass l1 l3 :=
  { pass_match := fun p1 p3 => ∃ p2, pass_match pass p1 p2 ∧ pass_match pass' p2 p3,
    pass_match_link := @TransfLink.mk _ _ (lang_link l1) (lang_link l3) _ (by
      intro p1 p2 tp1 tp2 p H H0 H1
      obtain ⟨p1', A1, B1⟩ := H0
      obtain ⟨p2', A2, B2⟩ := H1
      obtain ⟨p', A, B⟩ := (pass_match_link pass).transf_link _ _ _ _ _ H A1 A2
      obtain ⟨tp, C, D⟩ := (pass_match_link pass').transf_link _ _ _ _ _ A B1 B2
      exact ⟨tp, C, p', B, D⟩) }

/-- A list of compilation passes that can be composed. -/
inductive Passes : Language → Language → Type 1 where
  | pass_nil (l : Language) : Passes l l
  | pass_cons {l1 l2 l3 : Language} : Pass l1 l2 → Passes l2 l3 → Passes l1 l3
export Passes (pass_nil pass_cons)

-- Rocq: Declare Scope linking_scope.

scoped infixr:60 " ::: " => Passes.pass_cons

/-- The pass corresponding to the composition of a list of passes. -/
def compose_passes {l l' : Language} (passes : Passes l l') : Pass l l' :=
  match passes with
  | pass_nil l => pass_identity l
  | pass_cons pass1 passes => pass_compose pass1 (compose_passes passes)

/-- Some more lemmas about `nlist_forall2`. -/
theorem nlist_forall2_identity :
    ∀ {A : Type} (la lb : nlist A),
    nlist_forall2 (fun a b => a = b) la lb → la = lb := by
  intro A la lb H
  induction H with
  | nbase_forall2 a b h => rw [h]
  | ncons_forall2 a al b bl h _ ih => rw [h, ih]

theorem nlist_forall2_compose_inv :
    ∀ {A B C : Type} (R1 : A → B → Prop) (R2 : B → C → Prop)
      (la : nlist A) (lc : nlist C),
    nlist_forall2 (fun a c => ∃ b, R1 a b ∧ R2 b c) la lc →
    ∃ lb : nlist B, nlist_forall2 R1 la lb ∧ nlist_forall2 R2 lb lc := by
  intro A B C R1 R2 la lc H
  induction H with
  | nbase_forall2 a c h =>
    obtain ⟨b, P, Q⟩ := h
    exact ⟨nbase b, nlist_forall2.nbase_forall2 _ _ P, nlist_forall2.nbase_forall2 _ _ Q⟩
  | ncons_forall2 a al c cl h _ ih =>
    obtain ⟨b, P, Q⟩ := h
    obtain ⟨lb, U, V⟩ := ih
    exact ⟨ncons b lb, nlist_forall2.ncons_forall2 _ _ _ _ P U,
      nlist_forall2.ncons_forall2 _ _ _ _ Q V⟩

/-- List linking with a composition of compilation passes. -/
theorem link_list_compose_passes :
    ∀ (src tgt : Language) (passes : Passes src tgt)
      (src_units : nlist src) (tgt_units : nlist tgt),
    nlist_forall2 (pass_match (compose_passes passes)) src_units tgt_units →
    ∀ src_prog,
    @link_list _ (lang_link src) src_units = some src_prog →
    ∃ tgt_prog,
    @link_list _ (lang_link tgt) tgt_units = some tgt_prog
    ∧ pass_match (compose_passes passes) src_prog tgt_prog := by
  intro src tgt passes
  induction passes with
  | pass_nil l =>
    intro src_units tgt_units F2 src_prog LINK
    have := nlist_forall2_identity _ _ F2
    subst this
    exact ⟨src_prog, LINK, rfl⟩
  | @pass_cons l1 l2 l3 p passes ih =>
    intro src_units tgt_units F2 src_prog LINK
    obtain ⟨interm_units, P, Q⟩ := nlist_forall2_compose_inv _ _ _ _ F2
    obtain ⟨interm_prog, U, V⟩ :=
      @link_list_match _ _ (lang_link l1) (lang_link l2) (pass_match p) (pass_match_link p)
        _ _ P _ LINK
    obtain ⟨tgt_prog, X, Y⟩ := ih _ _ Q _ U
    exact ⟨tgt_prog, X, interm_prog, V, Y⟩

end CompCert.Linking
