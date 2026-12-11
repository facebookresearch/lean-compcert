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
import CompCert.lib.Coqlib
import CompCert.lib.Maps
import CompCert.lib.Integers
import CompCert.common.Values
import CompCert.common.Memory
import CompCert.common.Errors
import CompCert.cfrontend.Ctypes
import CompCert.cfrontend.Cop
import CompCert.cfrontend.Csyntax
import CompCert.cfrontend.Clight

-- Lean port of CompCert 3.17 cfrontend/SimplExpr.v; differences: see docs/mirror/ADAPTATIONS.md

namespace CompCert.SimplExpr

/-! Translation from Compcert C to Clight.
    Side effects are pulled out of Compcert C expressions. -/

-- Rocq: Require Import Coqlib Maps Integers Floats Values AST Memory Errors.
-- Rocq: Require Import Ctypes Cop Csyntax Clight.
-- (Lean: Csyntax is not opened, its names are written qualified as in Rocq: opening both Csyntax
-- and Clight makes the shared names (`expr`, `statement`, `Sskip`, ...) ambiguous in Lean, while
-- Rocq lets the later Clight shadow them.)
open CompCert.Coqlib CompCert.Maps CompCert.Integers CompCert.Floats CompCert.Values CompCert.AST
  CompCert.Errors CompCert.Ctypes CompCert.Cop CompCert.Clight

-- Rocq: Local Open Scope string_scope.

-- Rocq: Local Open Scope list_scope.

/-! State and error monad for generating fresh identifiers. -/

structure generator : Type where
  mkgenerator ::
  gen_next : AST.ident
  gen_trail : List (AST.ident × type)
  deriving Inhabited

export generator (gen_next gen_trail mkgenerator)

inductive result (A : Type) (g : generator) : Type where
  | Err : Errors.errmsg → result A g
  | Res : A → ∀ (g' : generator), Ple (gen_next g) (gen_next g') → result A g

-- Rocq: Arguments Err [A g].

-- Rocq: Arguments Res [A g].

/-- Lean: Rocq's `mon` is a `Definition`; it stays a `def` (not an `abbrev`, CONVENTIONS P13)
so that the `Monad mon` instance below is found by instance resolution. -/
def mon (A : Type) := ∀ (g : generator), result A g

def ret {A : Type} (x : A) : mon A :=
  fun g => .Res x g (Ple_refl (gen_next g))

def error {A : Type} (msg : Errors.errmsg) : mon A :=
  fun _g => .Err msg

def bind {A B : Type} (x : mon A) (f : A → mon B) : mon B :=
  fun g =>
    match x g with
      | .Err msg => .Err msg
      | .Res a g' i =>
          match f a g' with
          | .Err msg => .Err msg
          | .Res b g'' i' => .Res b g'' (Ple_trans _ _ _ i i')

def bind2 {A B C : Type} (x : mon (A × B)) (f : A → B → mon C) : mon C :=
  bind x (fun p => f (Prod.fst p) (Prod.snd p))

-- Rocq: Declare Scope gensym_monad_scope.

/-! Lean: Rocq's notations `do X <- A ; B` and `do (X, Y) <- A ; B` (scope
`gensym_monad_scope`) are Lean's `do` notation through the `Monad mon` instance, whose `bind`
is `SimplExpr.bind` (`do (X, Y) <- A ; B` is `let (X, Y) ← A`, a `bind` followed by a `match`
on the pair instead of `bind2`). -/
instance : Monad mon where
  pure := ret
  bind := bind

/-! Lean: Rocq's `Parameter first_unused_ident` is realised after extraction by
`Camlcoq.first_unused_ident` (the next free atom of the OCaml atom table, not computable from
the AST). It is a variable of this file (CONVENTIONS §4: an extraction `Parameter` becomes an
explicit argument): `initial_generator`, `transl_function`, `transl_fundef` and `transl_program`
take it as their first argument. The executable pipeline passes `fun _ => n`, where `n` is the
number that `tools/csyntax2sexp` prints in the program header. -/
variable (first_unused_ident : Unit → AST.ident)

def initial_generator (x : Unit) : generator :=
  mkgenerator (first_unused_ident x) []

def gensym (ty : type) : mon AST.ident :=
  fun (g : generator) =>
    .Res (gen_next g)
        (mkgenerator (gen_next g + 1) ((gen_next g, ty) :: gen_trail g))
        (Ple_succ (gen_next g))

/-- Construct a sequence from a list of statements.  To facilitate the
   proof, the sequence is nested to the left and starts with a `Sskip`. -/
def makeseq_rec (s : statement) (l : List statement) : statement :=
  match l with
  | [] => s
  | s' :: l' => makeseq_rec (Ssequence s s') l'

def makeseq (l : List statement) : statement :=
  makeseq_rec Sskip l

section SIMPL_EXPR

-- Rocq: Local Open Scope gensym_monad_scope.

variable (ce : composite_env)

/-- Smart constructor for `if ... then ... else`. -/
def eval_simpl_expr (a : expr) : Option val :=
  match a with
  | Econst_int n _ => some (Vint n)
  | Econst_float n _ => some (Vfloat n)
  | Econst_single n _ => some (Vsingle n)
  | Econst_long n _ => some (Vlong n)
  | Ecast b ty =>
      match eval_simpl_expr b with
      | none => none
      | some v => sem_cast v (typeof b) ty Mem.empty
  | _ => none

def makeif (a : expr) (s1 s2 : statement) : statement :=
  match eval_simpl_expr a with
  | some v =>
      match bool_val v (typeof a) Mem.empty with
      | some b => if b then s1 else s2
      | none   => Sifthenelse a s1 s2
  | none => Sifthenelse a s1 s2

/-- Smart constructors for `&` and `*`.  They optimize away `&*` and `*&` sequences. -/
def Ederef' (a : expr) (t : type) : expr :=
  match a with
  | Eaddrof a' _t' => if t = typeof a' then a' else Ederef a t
  | _ => Ederef a t

def Eaddrof' (a : expr) (t : type) : expr :=
  match a with
  | Ederef a' _t' => if t = typeof a' then a' else Eaddrof a t
  | _ => Eaddrof a t

/-- Translation of pre/post-increment/decrement. -/
def transl_incrdecr (id : incr_or_decr) (a : expr) (ty : type) : expr :=
  match id with
  | Incr => Ebinop Oadd a (Econst_int Int.one type_int32s) (incrdecr_type ty)
  | Decr => Ebinop Osub a (Econst_int Int.one type_int32s) (incrdecr_type ty)

/-- Given a simple l-value expression `l`, determine whether it
    designates a bitfield.  -/
def is_bitfield_access_aux
              (fn : composite_env → AST.ident → members → res (Int × bitfield))
              (id : AST.ident) (fld : AST.ident) : mon bitfield :=
  match ce ! id with
  | none => error (MSG "unknown composite " :: CTX id :: [])
  | some co =>
      match fn ce fld (co_members co) with
      | OK (_, bf) => ret bf
      | Error _ => error (MSG "unknown field " :: CTX fld :: [])

def is_bitfield_access (l : expr) : mon bitfield :=
  match l with
  | Efield r f _ =>
      match typeof r with
      | Tstruct id _ => is_bitfield_access_aux ce field_offset id f
      | Tunion id _  => is_bitfield_access_aux ce union_field_offset id f
      | _ => error (msg "is_bitfield_access")
  | _ => ret Full

/-- According to the CompCert C semantics, an access to a l-value of
    volatile-qualified type can either
  - produce an event in the trace of observable events, or
  - produce no event and behave as if no volatile qualifier was there.

    The latter case, where the volatile qualifier is ignored, happens if
  - the l-value is a struct or union
  - the l-value is an access to a bit field.

    The `chunk_for_volatile_type` function distinguishes between the two
    cases.  It returns `Some chunk` if the semantics is to produce
    an observable event of the `Event_vload chunk` or `Event_vstore chunk`
    kind.  It returns `None` if the semantics is that of a non-volatile
    access. -/
def chunk_for_volatile_type (ty : type) (bf : bitfield) : Option AST.memory_chunk :=
  if type_is_volatile ty then
    match access_mode ty with
    | By_value chunk =>
        match bf with
        | Full => some chunk
        | Bits _ _ _ _ => none
    | _ => none
  else none

/-- Generate a `Sset` or `Sbuiltin` operation as appropriate
  to dereference a l-value `l` and store its result in temporary variable `id`. -/
def make_set (bf : bitfield) (id : AST.ident) (l : expr) : statement :=
  match chunk_for_volatile_type (typeof l) bf with
  | none => Sset id l
  | some chunk =>
      let typtr := Tpointer (typeof l) noattr
      Sbuiltin (some id) (.EF_vload chunk) (typtr :: []) ((Eaddrof l typtr) :: [])

/-- Translation of a "valof" operation.
  If the l-value accessed is of volatile type, we go through a temporary. -/
def transl_valof (ty : type) (l : expr) : mon (List statement × expr) :=
  if type_is_volatile ty
  then do let t ← gensym ty
          let bf ← is_bitfield_access ce l
          ret (make_set bf t l :: [], Etempvar t ty)
  else ret ([], l)

/-- Translation of an assignment. -/
def make_assign (bf : bitfield) (l r : expr) : statement :=
  match chunk_for_volatile_type (typeof l) bf with
  | none =>
      Sassign l r
  | some chunk =>
      let ty := typeof l
      let typtr := Tpointer ty noattr
      Sbuiltin none (.EF_vstore chunk) (typtr :: ty :: [])
                    (Eaddrof l typtr :: r :: [])

/-- Translation of the value of an assignment expression.
    For non-bitfield assignments, it's the value of the right-hand side
    converted to the type of the left-hand side.
    For assignments to bitfields, an additional normalization to
    the width and signedness of the bitfield is required. -/
def make_normalize (sz : intsize) (sg : signedness) (width : Int) (r : expr) :=
  let intconst (n : Int) := Econst_int (Int.repr n) type_int32s
  if decide (sz = IBool) || decide (sg = Unsigned) then
    let mask := two_p width - 1
    Ebinop Oand r (intconst mask) (typeof r)
  else
    let amount := Int.zwordsize - width
    Ebinop Oshr
           (Ebinop Oshl r (intconst amount) type_int32s)
           (intconst amount)
           (typeof r)

def make_assign_value (bf : bitfield) (r : expr) : expr :=
  match bf with
  | Full => r
  | Bits sz sg _pos width => make_normalize sz sg width r

/-- The destinations for evaluating an expression.
- `For_val`: evaluate the expression for its side effects and its final value.
- `For_effects`: evaluate the expression for its side effects only;
  the final value is ignored.
- `For_set dest`: evaluate the expression for its side effects and its value,
  then cast and assign its value to temporaries as described in `dest`,
  which is a nonempty list of (destination-type, source-type, temporary-name)
  triples. -/
inductive set_destination : Type where
  | SDbase (tycast ty : type) (tmp : AST.ident)
  | SDcons (tycast ty : type) (tmp : AST.ident) (sd : set_destination)

export set_destination (SDbase SDcons)

inductive destination : Type where
  | For_val
  | For_effects
  | For_set (sd : set_destination)

export destination (For_val For_effects For_set)

def dummy_expr := Econst_int Int.zero type_int32s

/-- Perform the assignments described by `sd`. -/
def do_set (sd : set_destination) (a : expr) : List statement :=
  match sd with
  | SDbase tycast _ty tmp => Sset tmp (Ecast a tycast) :: []
  | SDcons tycast ty tmp sd' => Sset tmp (Ecast a tycast) :: do_set sd' (Etempvar tmp ty)

/-- Perform the assignments described by `dst`, if any. -/
def finish (dst : destination) (sl : List statement) (a : expr) :=
  match dst with
  | For_val => (sl, a)
  | For_effects => (sl, a)
  | For_set sd => (sl ++ do_set sd a, a)

/-- Smart constructor for destinations.
    For chained assignments, better code is generated eventually
    if the same temporary is reused.  However, temporaries must have
    unique types, otherwise Cminor type reconstruction can fail,
    hence reuse is restricted to the case where the new type
    and the original type coincide. -/
def sd_temp (sd : set_destination) :=
  match sd with | SDbase _ _ tmp => tmp | SDcons _ _ tmp _ => tmp

def sd_head_type (sd : set_destination) :=
  match sd with | SDbase _ ty _ => ty | SDcons _ ty _ _ => ty

def temp_for_sd (ty : type) (sd : set_destination) : mon AST.ident :=
    if ty = sd_head_type sd then ret (sd_temp sd) else gensym ty

mutual

/-- Translation of expressions.  Return a pair `(sl, a)` of
    a list of statements `sl` and a pure expression `a`.
- If the `dst` argument is `For_val`, the statements `sl`
  perform the side effects of the original expression,
  and `a` evaluates to the same value as the original expression.
- If the `dst` argument is `For_effects`, the statements `sl`
  perform the side effects of the original expression,
  and `a` is meaningless.
- If the `dst` argument is `For_set sd`, the statements `sl`
  perform the side effects of the original expression, then
  assign the value of the original expression to one or several
  temporaries, as described by the destination `sd`.
-/
def transl_expr (dst : destination) (a : Csyntax.expr) : mon (List statement × expr) :=
  match a with
  | Csyntax.Eloc _b _ofs _bf _ty =>
      error (msg "SimplExpr.transl_expr: Eloc")
  | Csyntax.Evar x ty =>
      ret (finish dst [] (Evar x ty))
  | Csyntax.Ederef r ty => do
      let (sl, a) ← transl_expr For_val r
      ret (finish dst sl (Ederef' a ty))
  | Csyntax.Efield r f ty => do
      let (sl, a) ← transl_expr For_val r
      ret (finish dst sl (Efield a f ty))
  | Csyntax.Eval (Vint n) ty =>
      ret (finish dst [] (Econst_int n ty))
  | Csyntax.Eval (Vfloat n) ty =>
      ret (finish dst [] (Econst_float n ty))
  | Csyntax.Eval (Vsingle n) ty =>
      ret (finish dst [] (Econst_single n ty))
  | Csyntax.Eval (Vlong n) ty =>
      ret (finish dst [] (Econst_long n ty))
  | Csyntax.Eval _ _ty =>
      error (msg "SimplExpr.transl_expr: Eval")
  | Csyntax.Esizeof ty' ty =>
      ret (finish dst [] (Esizeof ty' ty))
  | Csyntax.Ealignof ty' ty =>
      ret (finish dst [] (Ealignof ty' ty))
  | Csyntax.Evalof l _ty => do
      let (sl1, a1) ← transl_expr For_val l
      let (sl2, a2) ← transl_valof ce (Csyntax.typeof l) a1
      ret (finish dst (sl1 ++ sl2) a2)
  | Csyntax.Eaddrof l ty => do
      let (sl, a) ← transl_expr For_val l
      ret (finish dst sl (Eaddrof' a ty))
  | Csyntax.Eunop op r1 ty => do
      let (sl1, a1) ← transl_expr For_val r1
      ret (finish dst sl1 (Eunop op a1 ty))
  | Csyntax.Ebinop op r1 r2 ty => do
      let (sl1, a1) ← transl_expr For_val r1
      let (sl2, a2) ← transl_expr For_val r2
      ret (finish dst (sl1 ++ sl2) (Ebinop op a1 a2 ty))
  | Csyntax.Ecast r1 ty =>
      match dst with
      | For_val | For_set _ => do
          let (sl1, a1) ← transl_expr For_val r1
          ret (finish dst sl1 (Ecast a1 ty))
      | For_effects =>
          transl_expr For_effects r1
  | Csyntax.Eseqand r1 r2 ty => do
      let (sl1, a1) ← transl_expr For_val r1
      match dst with
      | For_val => do
          let t ← gensym ty
          let sd := SDbase type_bool ty t
          let (sl2, _a2) ← transl_expr (For_set sd) r2
          ret (sl1 ++
               makeif a1 (makeseq sl2) (Sset t (Econst_int Int.zero ty)) :: [],
               Etempvar t ty)
      | For_effects => do
          let (sl2, _a2) ← transl_expr For_effects r2
          ret (sl1 ++ makeif a1 (makeseq sl2) Sskip :: [], dummy_expr)
      | For_set sd => do
          let t ← temp_for_sd ty sd
          let sd' := SDcons type_bool ty t sd
          let (sl2, _a2) ← transl_expr (For_set sd') r2
          ret (sl1 ++
               makeif a1 (makeseq sl2) (makeseq (do_set sd (Econst_int Int.zero ty))) :: [],
               dummy_expr)
  | Csyntax.Eseqor r1 r2 ty => do
      let (sl1, a1) ← transl_expr For_val r1
      match dst with
      | For_val => do
          let t ← gensym ty
          let sd := SDbase type_bool ty t
          let (sl2, _a2) ← transl_expr (For_set sd) r2
          ret (sl1 ++
               makeif a1 (Sset t (Econst_int Int.one ty)) (makeseq sl2) :: [],
               Etempvar t ty)
      | For_effects => do
          let (sl2, _a2) ← transl_expr For_effects r2
          ret (sl1 ++ makeif a1 Sskip (makeseq sl2) :: [], dummy_expr)
      | For_set sd => do
          let t ← temp_for_sd ty sd
          let sd' := SDcons type_bool ty t sd
          let (sl2, _a2) ← transl_expr (For_set sd') r2
          ret (sl1 ++
               makeif a1 (makeseq (do_set sd (Econst_int Int.one ty))) (makeseq sl2) :: [],
               dummy_expr)
  | Csyntax.Econdition r1 r2 r3 ty => do
      let (sl1, a1) ← transl_expr For_val r1
      match dst with
      | For_val => do
          let t ← gensym ty
          let sd := SDbase ty ty t
          let (sl2, _a2) ← transl_expr (For_set sd) r2
          let (sl3, _a3) ← transl_expr (For_set sd) r3
          ret (sl1 ++ makeif a1 (makeseq sl2) (makeseq sl3) :: [],
               Etempvar t ty)
      | For_effects => do
          let (sl2, _a2) ← transl_expr For_effects r2
          let (sl3, _a3) ← transl_expr For_effects r3
          ret (sl1 ++ makeif a1 (makeseq sl2) (makeseq sl3) :: [],
               dummy_expr)
      | For_set sd => do
          let t ← temp_for_sd ty sd
          let sd' := SDcons ty ty t sd
          let (sl2, _a2) ← transl_expr (For_set sd') r2
          let (sl3, _a3) ← transl_expr (For_set sd') r3
          ret (sl1 ++ makeif a1 (makeseq sl2) (makeseq sl3) :: [],
               dummy_expr)
  | Csyntax.Eassign l1 r2 _ty => do
      let (sl1, a1) ← transl_expr For_val l1
      let (sl2, a2) ← transl_expr For_val r2
      let bf ← is_bitfield_access ce a1
      let ty1 := Csyntax.typeof l1
      -- Rocq: let ty2 := Csyntax.typeof r2 in   (unused)
      match dst with
      | For_val | For_set _ => do
          let t ← gensym ty1
          ret (finish dst
                 (sl1 ++ (sl2 ++ (Sset t (Ecast a2 ty1) :: make_assign bf a1 (Etempvar t ty1) :: [])))
                 (make_assign_value bf (Etempvar t ty1)))
      | For_effects =>
          ret (sl1 ++ (sl2 ++ (make_assign bf a1 a2 :: [])),
               dummy_expr)
  | Csyntax.Eassignop op l1 r2 tyres _ty => do
      let ty1 := Csyntax.typeof l1
      let (sl1, a1) ← transl_expr For_val l1
      let (sl2, a2) ← transl_expr For_val r2
      let (sl3, a3) ← transl_valof ce ty1 a1
      let bf ← is_bitfield_access ce a1
      match dst with
      | For_val | For_set _ => do
          let t ← gensym ty1
          ret (finish dst
                 (sl1 ++ (sl2 ++ (sl3 ++
                  (Sset t (Ecast (Ebinop op a3 a2 tyres) ty1) ::
                   make_assign bf a1 (Etempvar t ty1) :: []))))
                 (make_assign_value bf (Etempvar t ty1)))
      | For_effects =>
          ret (sl1 ++ (sl2 ++ (sl3 ++ (make_assign bf a1 (Ebinop op a3 a2 tyres) :: []))),
               dummy_expr)
  | Csyntax.Epostincr id l1 _ty => do
      let ty1 := Csyntax.typeof l1
      let (sl1, a1) ← transl_expr For_val l1
      let bf ← is_bitfield_access ce a1
      match dst with
      | For_val | For_set _ => do
          let t ← gensym ty1
          ret (finish dst
                 (sl1 ++ (make_set bf t a1 ::
                  make_assign bf a1 (transl_incrdecr id (Etempvar t ty1) ty1) :: []))
                 (Etempvar t ty1))
      | For_effects => do
          let (sl2, a2) ← transl_valof ce ty1 a1
          ret (sl1 ++ (sl2 ++ (make_assign bf a1 (transl_incrdecr id a2 ty1) :: [])),
               dummy_expr)
  | Csyntax.Ecomma r1 r2 _ty => do
      let (sl1, _a1) ← transl_expr For_effects r1
      let (sl2, a2) ← transl_expr dst r2
      ret (sl1 ++ sl2, a2)
  | Csyntax.Ecall r1 rl2 ty => do
      let (sl1, a1) ← transl_expr For_val r1
      let (sl2, al2) ← transl_exprlist rl2
      match dst with
      | For_val | For_set _ => do
          let t ← gensym ty
          ret (finish dst (sl1 ++ (sl2 ++ (Scall (some t) a1 al2 :: [])))
                          (Etempvar t ty))
      | For_effects =>
          ret (sl1 ++ (sl2 ++ (Scall none a1 al2 :: [])), dummy_expr)
  | Csyntax.Ebuiltin ef tyargs rl ty => do
      let (sl, al) ← transl_exprlist rl
      match dst with
      | For_val | For_set _ => do
          let t ← gensym ty
          ret (finish dst (sl ++ (Sbuiltin (some t) ef tyargs al :: []))
                          (Etempvar t ty))
      | For_effects =>
          ret (sl ++ (Sbuiltin none ef tyargs al :: []), dummy_expr)
  | Csyntax.Eparen _r1 _tycast _ty =>
      error (msg "SimplExpr.transl_expr: paren")

def transl_exprlist (rl : Csyntax.exprlist) : mon (List statement × List expr) :=
  match rl with
  | Csyntax.Enil =>
      ret ([], [])
  | Csyntax.Econs r1 rl2 => do
      let (sl1, a1) ← transl_expr For_val r1
      let (sl2, al2) ← transl_exprlist rl2
      ret (sl1 ++ sl2, a1 :: al2)

end

def transl_expression (r : Csyntax.expr) : mon (statement × expr) := do
  let (sl, a) ← transl_expr ce For_val r; ret (makeseq sl, a)

def transl_expr_stmt (r : Csyntax.expr) : mon statement := do
  let (sl, _a) ← transl_expr ce For_effects r; ret (makeseq sl)

def transl_if (r : Csyntax.expr) (s1 s2 : statement) : mon statement := do
  let (sl, a) ← transl_expr ce For_val r
  ret (makeseq (sl ++ makeif a s1 s2 :: []))

/-! Translation of statements -/

def expr_true := Econst_int Int.one type_int32s

def is_Sskip :
  ∀ s, Decidable (s = Csyntax.Sskip)
  | Csyntax.Sskip => isTrue rfl
  | Csyntax.Sdo _ => isFalse nofun
  | Csyntax.Ssequence _ _ => isFalse nofun
  | Csyntax.Sifthenelse _ _ _ => isFalse nofun
  | Csyntax.Swhile _ _ => isFalse nofun
  | Csyntax.Sdowhile _ _ => isFalse nofun
  | Csyntax.Sfor _ _ _ _ => isFalse nofun
  | Csyntax.Sbreak => isFalse nofun
  | Csyntax.Scontinue => isFalse nofun
  | Csyntax.Sreturn _ => isFalse nofun
  | Csyntax.Sswitch _ _ => isFalse nofun
  | Csyntax.Slabel _ _ => isFalse nofun
  | Csyntax.Sgoto _ => isFalse nofun

mutual

def transl_stmt (s : Csyntax.statement) : mon statement :=
  match s with
  | Csyntax.Sskip => ret Sskip
  | Csyntax.Sdo e => transl_expr_stmt ce e
  | Csyntax.Ssequence s1 s2 => do
      let ts1 ← transl_stmt s1
      let ts2 ← transl_stmt s2
      ret (Ssequence ts1 ts2)
  | Csyntax.Sifthenelse e s1 s2 => do
      let ts1 ← transl_stmt s1
      let ts2 ← transl_stmt s2
      let (s', a) ← transl_expression ce e
      if @decide _ (is_Sskip s1) && @decide _ (is_Sskip s2) then
        ret (Ssequence s' Sskip)
      else
        ret (Ssequence s' (Sifthenelse a ts1 ts2))
  | Csyntax.Swhile e s1 => do
      let s' ← transl_if ce e Sskip Sbreak
      let ts1 ← transl_stmt s1
      ret (Sloop (Ssequence s' ts1) Sskip)
  | Csyntax.Sdowhile e s1 => do
      let s' ← transl_if ce e Sskip Sbreak
      let ts1 ← transl_stmt s1
      ret (Sloop ts1 s')
  | Csyntax.Sfor s1 e2 s3 s4 => do
      let ts1 ← transl_stmt s1
      let s' ← transl_if ce e2 Sskip Sbreak
      let ts3 ← transl_stmt s3
      let ts4 ← transl_stmt s4
      if @decide _ (is_Sskip s1) then
        ret (Sloop (Ssequence s' ts4) ts3)
      else
        ret (Ssequence ts1 (Sloop (Ssequence s' ts4) ts3))
  | Csyntax.Sbreak =>
      ret Sbreak
  | Csyntax.Scontinue =>
      ret Scontinue
  | Csyntax.Sreturn none =>
      ret (Sreturn none)
  | Csyntax.Sreturn (some e) => do
      let (s', a) ← transl_expression ce e
      ret (Ssequence s' (Sreturn (some a)))
  | Csyntax.Sswitch e ls => do
      let (s', a) ← transl_expression ce e
      let tls ← transl_lblstmt ls
      ret (Ssequence s' (Sswitch a tls))
  | Csyntax.Slabel lbl s1 => do
      let ts1 ← transl_stmt s1
      ret (Slabel lbl ts1)
  | Csyntax.Sgoto lbl =>
      ret (Sgoto lbl)

def transl_lblstmt (ls : Csyntax.labeled_statements) : mon labeled_statements :=
  match ls with
  | Csyntax.LSnil =>
      ret LSnil
  | Csyntax.LScons c s ls1 => do
      let ts ← transl_stmt s
      let tls1 ← transl_lblstmt ls1
      ret (LScons c ts tls1)

end

/-! Translation of a function -/

def transl_function (f : Csyntax.function) : res function :=
  match transl_stmt ce f.fn_body (initial_generator first_unused_ident ()) with
  | .Err msg =>
      Error msg
  | .Res tbody g _i =>
      OK (function.mkfunction
              f.fn_return
              f.fn_callconv
              f.fn_params
              f.fn_vars
              g.gen_trail
              tbody)

-- Rocq: Local Open Scope error_monad_scope.

def transl_fundef (fd : Csyntax.fundef) : res fundef :=
  match fd with
  | .Internal f => do
      let tf ← transl_function first_unused_ident ce f; OK (.Internal tf)
  | .External ef targs tres cc =>
      OK (.External ef targs tres cc)

end SIMPL_EXPR

-- Rocq: Local Open Scope error_monad_scope.

def transl_program (p : Csyntax.program) : res program := do
  let p1 ← AST.transform_partial_program (transl_fundef first_unused_ident p.prog_comp_env)
    (Ctypes.program_of_program p)
  OK { prog_defs := AST.prog_defs p1,
       prog_public := AST.prog_public p1,
       prog_main := AST.prog_main p1,
       prog_types := prog_types p,
       prog_comp_env := prog_comp_env p,
       prog_comp_env_eq := prog_comp_env_eq p }

end CompCert.SimplExpr
