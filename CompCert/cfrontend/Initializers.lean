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
import CompCert.common.Errors
import CompCert.lib.Integers
import CompCert.lib.Floats
import CompCert.common.Values
import CompCert.common.AST
import CompCert.common.Memory
import CompCert.common.Globalenvs
import CompCert.cfrontend.Ctypes
import CompCert.cfrontend.Cop
import CompCert.cfrontend.Csyntax

-- Lean port of CompCert 3.17 cfrontend/Initializers.v; differences: see docs/mirror/ADAPTATIONS.md

namespace CompCert.Initializers

/-! Compile-time evaluation of initializers for global C variables. -/

-- Rocq: Require Import Coqlib Maps Errors.
-- Rocq: Require Import Integers Floats Values AST Memory Globalenvs.
-- Rocq: Require Import Ctypes Cop Csyntax.
-- (Lean: AST is opened only for its initialization data: its constructors `Tint`, `Tlong`, ...
-- clash with Ctypes'.)
open CompCert.Coqlib CompCert.Maps CompCert.Errors CompCert.Integers CompCert.Floats
  CompCert.Values CompCert.Globalenvs CompCert.Ctypes CompCert.Cop CompCert.Csyntax
open CompCert.AST (init_data Init_int8 Init_int16 Init_int32 Init_int64 Init_float32 Init_float64
  Init_space Init_addrof init_data_size)

-- Rocq: Open Scope error_monad_scope.

set_option autoImplicit false

/-! # Evaluation of compile-time constant expressions -/

/-! To evaluate constant expressions at compile-time, we use the same `value`
  type and the same `sem_*` functions that are used in CompCert C's semantics
  (module `Csem`).  However, we interpret pointer values symbolically:
  `Vptr id ofs` represents the address of global variable `id`
  plus byte offset `ofs`. -/

/-! `constval a` evaluates the constant expression `a`.

If `a` is a r-value, the returned value denotes:
- `Vint n`, `Vlong n`, `Vfloat f`, `Vsingle f`: the corresponding number
- `Vptr id ofs`: address of global variable `id` plus byte offset `ofs`
- `Vundef`: erroneous expression

If `a` is a l-value, the returned value denotes:
- `Vptr id ofs`: global variable `id` plus byte offset `ofs`
-/

def do_cast (v : val) (t1 t2 : type) : res val :=
  match sem_cast v t1 t2 Mem.empty with
  | some v' => OK v'
  | none => Error (msg "undefined cast")

def lookup_composite (ce : composite_env) (id : AST.ident) : res composite :=
  match ce ! id with
  | some co => OK co
  | none => Error (MSG "Undefined struct or union " :: CTX id :: [])

def constval (ce : composite_env) (a : expr) : res val :=
  match a with
  | Eval v _ty =>
      match v with
      | Vint _ | Vfloat _ | Vsingle _ | Vlong _ => OK v
      | Vptr _ _ | Vundef => Error (msg "illegal constant")
  | Evalof l ty =>
      match access_mode ty with
      | By_reference | By_copy => constval ce l
      | _ => Error (msg "dereferencing of an l-value")
  | Eaddrof l _ty =>
      constval ce l
  | Eunop op r1 _ty => do
      let v1 ← constval ce r1
      match sem_unary_operation op v1 (typeof r1) Mem.empty with
      | some v => OK v
      | none => Error (msg "undefined unary operation")
  | Ebinop op r1 r2 _ty => do
      let v1 ← constval ce r1
      let v2 ← constval ce r2
      match sem_binary_operation ce op v1 (typeof r1) v2 (typeof r2) Mem.empty with
      | some v => OK v
      | none => Error (msg "undefined binary operation")
  | Ecast r ty => do
      let v1 ← constval ce r; do_cast v1 (typeof r) ty
  | Esizeof ty1 _ty =>
      OK (Vptrofs (Ptrofs.repr (sizeof ce ty1)))
  | Ealignof ty1 _ty =>
      OK (Vptrofs (Ptrofs.repr (alignof ce ty1)))
  | Eseqand r1 r2 _ty => do
      let v1 ← constval ce r1
      let v2 ← constval ce r2
      match bool_val v1 (typeof r1) Mem.empty with
      | some true => do_cast v2 (typeof r2) type_bool
      | some false => OK (Vint Int.zero)
      | none => Error (msg "undefined && operation")
  | Eseqor r1 r2 _ty => do
      let v1 ← constval ce r1
      let v2 ← constval ce r2
      match bool_val v1 (typeof r1) Mem.empty with
      | some false => do_cast v2 (typeof r2) type_bool
      | some true => OK (Vint Int.one)
      | none => Error (msg "undefined || operation")
  | Econdition r1 r2 r3 ty => do
      let v1 ← constval ce r1
      let v2 ← constval ce r2
      let v3 ← constval ce r3
      match bool_val v1 (typeof r1) Mem.empty with
      | some true => do_cast v2 (typeof r2) ty
      | some false => do_cast v3 (typeof r3) ty
      | none => Error (msg "condition is undefined")
  | Ecomma r1 r2 _ty => do
      let _v1 ← constval ce r1; constval ce r2
  | Evar x _ty =>
      OK (Vptr x Ptrofs.zero)
  | Ederef r _ty =>
      constval ce r
  | Efield l f _ty => do
      let (delta, bf) ←
        (match typeof l with
        | Tstruct id _ => do
            let co ← lookup_composite ce id; field_offset ce f (co_members co)
        | Tunion id _ => do
            let co ← lookup_composite ce id; union_field_offset ce f (co_members co)
        | _ =>
            Error (msg "ill-typed field access"))
      let v ← constval ce l
      match bf with
      | Full =>
          OK (if Archi.ptr64
              then Val.addl v (Vlong (Int64.repr delta))
              else Val.add v (Vint (Int.repr delta)))
      | Bits _ _ _ _ =>
          Error (msg "taking the address of a bitfield")
  | Eparen r tycast _ty => do
      let v ← constval ce r; do_cast v (typeof r) tycast
  | _ =>
    Error (msg "not a compile-time constant")

/-- `constval_cast ce a ty` evaluates `a` then converts its value to type `ty`. -/
def constval_cast (ce : composite_env) (a : expr) (ty : type) : res val := do
  let v ← constval ce a; do_cast v (typeof a) ty

/-! # Building and recording initialization data -/

/-- The following `state` type is the output of the translation of
    initializers.  It contains the list of initialization data
    generated so far, the corresponding position in bytes, and the
    total size expected for the final initialization data, in bytes. -/
structure state : Type where
  init : List init_data      -- reversed
  curr : Int                 -- current position for head of `init`
  total_size : Int           -- total expected size

export state (init curr total_size)

/-- A state `s` can also be viewed as a memory block.  The size of
    the block is `s.(total_size)`, it is initialized with zero bytes,
    then filled with the initialization data `rev s.(init)` like
    `Genv.store_init_data_list` does. -/
def initial_state (sz : Int) : state :=
  { init := [], curr := 0, total_size := sz }

/-! We now define abstract "store" operations that operate
    directly on the state, but whose behavior mimic those of
    storing in the corresponding memory block.  To initialize
    bitfields, we also need an abstract "load" operation.
    The operations are optimized for stores that occur at increasing
    positions, like those that take place during initialization. -/

/-! Initialization from bytes -/

def int_of_byte (b : byte) := Int.repr (Byte.unsigned b)

def Init_byte (b : byte) := Init_int8 (int_of_byte b)

/-- Add a list of bytes to a reversed initialization data list. -/
def add_rev_bytes (l : List byte) (il : List init_data) :=
  match l with
  | [] => il
  | b :: l => add_rev_bytes l (Init_byte b :: il)

/-- Add `n` zero bytes to an initialization data list. -/
def add_zeros (n : Int) (il : List init_data) :=
  Z.iter n (fun l => Init_int8 Int.zero :: l) il

/-- Make sure the `depth` positions at the top of `il` are bytes,
    that is, `Init_int8` items.  Other numerical items are split
    into bytes.  `Init_addrof` items cannot be split and result in
    an error. -/
def normalize (il : List init_data) (depth : Int) : res (List init_data) :=
  if depth ≤ 0 then OK il else
    match il with
    | [] =>
        Error (msg "normalize: empty list")
    | Init_int8 n :: il => do
        let il' ← normalize il (depth - 1)
        OK (Init_int8 n :: il')
    | Init_int16 n :: il => do
        let il' ← normalize il (depth - 2)
        OK (add_rev_bytes (Memdata.encode_int 2 (Int.unsigned n)) il')
    | Init_int32 n :: il => do
        let il' ← normalize il (depth - 4)
        OK (add_rev_bytes (Memdata.encode_int 4 (Int.unsigned n)) il')
    | Init_int64 n :: il => do
        let il' ← normalize il (depth - 8)
        OK (add_rev_bytes (Memdata.encode_int 8 (Int64.unsigned n)) il')
    | Init_float32 f :: il => do
        let il' ← normalize il (depth - 4)
        OK (add_rev_bytes (Memdata.encode_int 4 (Int.unsigned (Float32.to_bits f))) il')
    | Init_float64 f :: il => do
        let il' ← normalize il (depth - 8)
        OK (add_rev_bytes (Memdata.encode_int 8 (Int64.unsigned (Float.to_bits f))) il')
    | Init_addrof _ _ :: _il =>
        Error (msg "normalize: Init_addrof")
    | Init_space n :: il =>
        let n := max 0 n
        if n ≤ depth then do
          let il' ← normalize il (depth - n)
          OK (add_zeros n il')
        else
          OK (add_zeros depth (Init_space (n - depth) :: il))

/-- Split `il` into `depth` bytes and the initialization list that follows.
    The bytes are returned reversed. -/
def decompose_rec (accu : List byte) (il : List init_data) (depth : Int) :
    res (List byte × List init_data) :=
  if depth ≤ 0 then OK (accu, il) else
    match il with
    | Init_int8 n :: il => decompose_rec (Byte.repr (Int.unsigned n) :: accu) il (depth - 1)
    | _ => Error (msg "decompose: wrong shape")

def decompose (il : List init_data) (depth : Int) : res (List byte × List init_data) :=
  decompose_rec [] il depth

/-- Decompose an initialization list in three parts:
    `depth` bytes (reversed), `sz` bytes (reversed),
    and the remainder of the initialization list. -/
def trisection (il : List init_data) (depth sz : Int) :
    res (List byte × List byte × List init_data) := do
  let il0 ← normalize il (depth + sz)
  let (bytes1, il1) ← decompose il0 depth
  let (bytes2, il2) ← decompose il1 sz
  OK (bytes1, bytes2, il2)

/-! Graphically: `rev il` is equal to
```
                 <---sz---><--depth-->
+----------------+---------+---------+
|                |         |         |
+----------------+---------+---------+
    rev il2         bytes2    bytes1
```
-/

/-- Add padding if necessary so that position `pos` is within the state. -/
def pad_to (s : state) (pos : Int) : state :=
  if pos ≤ s.curr
  then s
  else { init := Init_space (pos - s.curr) :: s.init,
         curr := pos,
         total_size := s.total_size }

/-- Store the initialization data `i` at position `pos` in state `s`. -/
def store_data (s : state) (pos : Int) (i : init_data) : res state :=
  let sz := init_data_size i
  if decide (0 ≤ pos) && decide (pos + sz ≤ s.total_size) then
  if s.curr ≤ pos then
    OK { init := i :: (if s.curr < pos
                       then Init_space (pos - s.curr) :: s.init
                       else s.init),
         curr := pos + sz,
         total_size := s.total_size }
  else
    let s' := pad_to s (pos + sz)
    do
    let x3 ← trisection s'.init (s'.curr - (pos + sz)) sz
    let (bytes1, _, il2) := x3
    OK { init := add_rev_bytes bytes1 (i :: il2),
         curr := s'.curr,
         total_size := s'.total_size }
  else assertion_failed

/-- Store the integer `n` of size `isz` at position `pos` in state `s`. -/
def init_data_for_carrier (isz : intsize) (n : int) :=
  match isz with
  | I8 | IBool => Init_int8 n
  | I16 => Init_int16 n
  | .I32 => Init_int32 n

def store_int (s : state) (pos : Int) (isz : intsize) (n : int) : res state :=
  store_data s pos (init_data_for_carrier isz n)

/-- Load the integer of size `isz` at position `pos` in state `s`. -/
def load_int (s : state) (pos : Int) (isz : intsize) : res int :=
  let chunk := chunk_for_carrier isz
  let sz := Memdata.size_chunk chunk
  if decide (0 ≤ pos) && decide (pos + sz ≤ s.total_size) then
  let s' := pad_to s (pos + sz)
  do
  let x3 ← trisection s'.init (s'.curr - (pos + sz)) sz
  let (_, bytes2, _) := x3
  OK (Int.repr (Memdata.decode_int bytes2))
  else assertion_failed

/-- Extract the final initialization data from a state. -/
-- Lean: Rocq's `List.rev'` (tail-recursive reversal) is `List.reverse`, tail-recursive too.
def init_data_list_of_state (s : state) : res (List init_data) :=
  if s.curr ≤ s.total_size then
  let s' := pad_to s s.total_size
  OK (List.reverse s'.init)
  else assertion_failed

/-! # Translation of initializers -/

mutual

inductive initializer : Type where
  | Init_single (a : expr)
  | Init_array (il : initializer_list)
  | Init_struct (il : initializer_list)
  | Init_union (f : AST.ident) (i : initializer)

inductive initializer_list : Type where
  | Init_nil
  | Init_cons (i : initializer) (il : initializer_list)

end

export initializer (Init_single Init_array Init_struct Init_union)
export initializer_list (Init_nil Init_cons)

def length_initializer_list (il : initializer_list) :=
  let rec length (accu : Int) (il : initializer_list) : Int :=
    match il with | Init_nil => accu | Init_cons _ il => length (accu + 1) il
  length 0 il

/-- Translate an initializing expression `a` for a scalar variable
  of type `ty`.  Return the corresponding initialization datum. -/
def transl_init_single (ce : composite_env) (ty : type) (a : expr) : res init_data := do
  let v ← constval_cast ce a ty
  match v, ty with
  | Vint n, Tint I8 _sg _ | Vint n, Tint IBool _sg _ => OK (Init_int8 n)
  | Vint n, Tint I16 _sg _ => OK (Init_int16 n)
  | Vint n, Tint .I32 _sg _ => OK (Init_int32 n)
  | Vint n, Tpointer _ _ => if !Archi.ptr64 then OK (Init_int32 n) else assertion_failed
  | Vlong n, Tlong _ _ => OK (Init_int64 n)
  | Vlong n, Tpointer _ _ => if Archi.ptr64 then OK (Init_int64 n) else assertion_failed
  | Vsingle f, Tfloat F32 _ => OK (Init_float32 f)
  | Vfloat f, Tfloat F64 _ => OK (Init_float64 f)
  | Vptr id ofs, Tint .I32 _sg _ =>
      if !Archi.ptr64 then OK (Init_addrof id ofs) else assertion_failed
  | Vptr id ofs, Tlong _ _ => if Archi.ptr64 then OK (Init_addrof id ofs) else assertion_failed
  | Vptr id ofs, Tpointer _ _ => OK (Init_addrof id ofs)
  | Vundef, _ => Error (msg "undefined operation in initializer")
  | _, _ => Error (msg "type mismatch in initializer")

/-- Initialize a bitfield `Bits sz sg p w` with expression `a`. -/
def transl_init_bitfield (ce : composite_env) (s : state)
                         (ty : type) (sz : intsize) (p w : Int)
                         (i : initializer) (pos : Int) : res state :=
  match i with
  | Init_single a => do
      let v ← constval_cast ce a ty
      match v with
      | Vint n => do
          let c ← load_int s pos sz
          let c' := Int.bitfield_insert (first_bit sz p w) w c n
          store_int s pos sz c'
      | Vundef =>
          Error (msg "undefined operation in bitfield initializer")
      | _ =>
          Error (msg "type mismatch in bitfield initializer")
  | _ =>
      Error (msg "bitfield initialized by composite initializer")

/-- Padding bitfields and bitfields with zero width are not initialized. -/
def member_not_initialized (m : member) : Bool :=
  match m with
  | Member_plain _ _ => false
  | Member_bitfield _ _ _ _ w p => p || decide (w ≤ 0)

/-! Translate an initializer `i` for a variable of type `ty`
    and store the corresponding list of initialization data in state `s`
    at position `pos`.  Return the updated state. -/

/-! Lean: Rocq's three structurally recursive functions (and the local `fix init` of
`transl_init_struct`, which recurses on the members) are one `mutual` block of well-founded
definitions (`termination_by` the size of the initializer, then the length of the members);
their compiled code is the same recursion. -/
mutual

def transl_init_rec (ce : composite_env) (s : state)
                    (ty : type) (i : initializer) (pos : Int) : res state :=
  match i, ty with
  | Init_single a, _ => do
      let d ← transl_init_single ce ty a; store_data s pos d
  | Init_array il, Tarray tyelt nelt _ =>
      if length_initializer_list il ≤ max 0 nelt then
      transl_init_array ce s tyelt il pos
      else assertion_failed
  | Init_struct il, Tstruct id _ => do
      let co ← lookup_composite ce id
      match co_su co with
      | Struct => transl_init_struct ce s (co_members co) il pos 0
      | .Union => Error (MSG "struct/union mismatch on " :: CTX id :: [])
  | Init_union f i1, Tunion id _ => do
      let co ← lookup_composite ce id
      match co_su co with
      | Struct => Error (MSG "union/struct mismatch on " :: CTX id :: [])
      | .Union => do
                  let ty1 ← field_type f (co_members co)
                  let (delta, layout) ← union_field_offset ce f (co_members co)
                  match layout with
                  | Full =>
                      transl_init_rec ce s ty1 i1 (pos + delta)
                  | Bits sz _sg p w =>
                      transl_init_bitfield ce s ty1 sz p w i1 (pos + delta)
  | _, _ =>
      Error (msg "wrong type for compound initializer")
termination_by (sizeOf i, 0, 0)

def transl_init_array (ce : composite_env) (s : state)
                      (tyelt : type) (il : initializer_list) (pos : Int) : res state :=
  match il with
  | Init_nil =>
      OK s
  | Init_cons i1 il' => do
      let s1 ← transl_init_rec ce s tyelt i1 pos
      transl_init_array ce s1 tyelt il' (pos + sizeof ce tyelt)
termination_by (sizeOf il, 0, 0)

def transl_init_struct (ce : composite_env) (s : state)
                       (ms : members) (il : initializer_list)
                       (base : Int) (pos : Int) : res state :=
  match il with
  | Init_nil =>
      OK s
  | Init_cons i1 il' =>
      let rec init (ms : members) (pos : Int) : res state :=
        match ms with
        | [] =>
            Error (msg "too many elements in struct initializer")
        | m :: ms' =>
            if member_not_initialized m then
              init ms' (next_field ce pos m)
            else do
              let (delta, layout) ← layout_field ce pos m
              let s1 ←
                (match layout with
                | Full =>
                    transl_init_rec ce s (type_member m) i1 (base + delta)
                | Bits sz _sg p w =>
                    transl_init_bitfield ce s (type_member m) sz p w i1 (base + delta))
              transl_init_struct ce s1 ms' il' base (next_field ce pos m)
      termination_by (1 + sizeOf i1 + sizeOf il', 0, ms.length)
      init ms pos
termination_by (sizeOf il, 1, 0)

end

/-- The entry point. -/
def transl_init (ce : composite_env) (ty : type) (i : initializer) :
    res (List init_data) :=
  let s0 := initial_state (sizeof ce ty)
  do
  let s1 ← transl_init_rec ce s0 ty i 0
  init_data_list_of_state s1

end CompCert.Initializers
