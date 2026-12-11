/- ********************************************************************-/
/-                                                                     -/
/-              The Compcert verified compiler                         -/
/-                                                                     -/
/-          Xavier Leroy, INRIA Paris-Rocquencourt                     -/
/-          Sandrine Blazy, ENSIIE and INRIA Paris-Rocquencourt        -/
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
-- Rocq: Require Import Coqlib Zbits Integers Floats Archi AST Values.
import CompCert.common.Values
import CompCert.lib.Zbits

-- Lean port of CompCert 3.17 common/Memdata.v; differences: see docs/mirror/ADAPTATIONS.md

namespace CompCert.Memdata

open CompCert.Coqlib (two_p list_forall2 list_forall2_nil list_forall2_cons)
open CompCert.Zbits (eqmod)
-- Lean: Values.v's `Val.norm_bool` by its Rocq name (the rest of Values is reached through the
-- port's `CompCert.Val` names).
open CompCert.Values (Val.norm_bool Val.has_rettype Val.has_type Val.inject Val.lessdef meminj)

/-! In-memory representation of values. -/

-- Lean: the modules this file requires are mirrored; they are used qualified (`Values.val`,
-- `AST.memory_chunk`, ...) or reached through `namespace CompCert` (`Int`, `Ptrofs`, ...), the
-- `open` of Rocq's `Require Import` line not restored yet (CONVENTIONS P10, revisited by wd-docs).

/-! # Properties of memory chunks -/

/-- Memory reads and writes are performed by quantities called memory chunks,
  encoding the type, size and signedness of the chunk being addressed.
  The following functions extract the size information from a chunk. -/
def size_chunk (chunk : AST.memory_chunk) : Int :=
  match chunk with
  | .Mbool => 1
  | .Mint8signed => 1
  | .Mint8unsigned => 1
  | .Mint16signed => 2
  | .Mint16unsigned => 2
  | .Mint32 => 4
  | .Mint64 => 8
  | .Mfloat32 => 4
  | .Mfloat64 => 8
  | .Many32 => 4
  | .Many64 => 8

theorem size_chunk_pos :
    ∀ chunk, size_chunk chunk > 0 := by
  intro chunk; cases chunk <;> decide

def size_chunk_nat (chunk : AST.memory_chunk) : Nat :=
  (size_chunk chunk).toNat

theorem size_chunk_conv :
    ∀ chunk, size_chunk chunk = (size_chunk_nat chunk : Int) := by
  intro chunk; cases chunk <;> rfl

theorem size_chunk_nat_pos :
    ∀ chunk, ∃ n, size_chunk_nat chunk = n + 1 := by
  intro chunk; cases chunk <;> exact ⟨_, rfl⟩

theorem size_chunk_Mptr : size_chunk AST.Mptr = if Archi.ptr64 then 8 else 4 := rfl

/-- Memory reads and writes must respect alignment constraints:
  the byte offset of the location being addressed should be an exact
  multiple of the natural alignment for the chunk being addressed.
  This natural alignment is defined by the following
  `align_chunk` function.  Some target architectures
  (e.g. PowerPC and x86) have no alignment constraints, which we could
  reflect by taking `align_chunk chunk = 1`.  However, other architectures
  have stronger alignment requirements.  The following definition is
  appropriate for PowerPC, ARM and x86. -/
def align_chunk (chunk : AST.memory_chunk) : Int :=
  match chunk with
  | .Mbool => 1
  | .Mint8signed => 1
  | .Mint8unsigned => 1
  | .Mint16signed => 2
  | .Mint16unsigned => 2
  | .Mint32 => 4
  | .Mint64 => 8
  | .Mfloat32 => 4
  | .Mfloat64 => 4
  | .Many32 => 4
  | .Many64 => 4

theorem align_chunk_pos :
    ∀ chunk, align_chunk chunk > 0 := by
  intro chunk; cases chunk <;> decide

theorem align_chunk_Mptr : align_chunk AST.Mptr = if Archi.ptr64 then 8 else 4 := rfl

theorem align_size_chunk_divides :
    ∀ chunk, (align_chunk chunk ∣ size_chunk chunk) := by
  intro chunk
  cases chunk
  all_goals first
    | exact Int.dvd_refl _
    | exact ⟨2, rfl⟩

theorem align_le_divides :
    ∀ chunk1 chunk2,
    align_chunk chunk1 ≤ align_chunk chunk2 → (align_chunk chunk1 ∣ align_chunk chunk2) := by
  intro chunk1 chunk2 h
  cases chunk1 <;> cases chunk2
  all_goals first
    | exact Int.dvd_refl _
    | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨4, rfl⟩ | exact ⟨8, rfl⟩
    | (exfalso; revert h; decide)

inductive quantity : Type where
  | Q32
  | Q64
  deriving Repr, DecidableEq, Inhabited
export quantity (Q32 Q64)

/-- Rocq's `quantity_eq`, a `{q1 = q2} + {q1 <> q2}` decision: Lean's `Decidable`. -/
abbrev quantity_eq (q1 q2 : quantity) : Decidable (q1 = q2) := inferInstance

-- Rocq: Global Opaque quantity_eq.

def size_quantity_nat (q : quantity) :=
  match q with | Q32 => (4 : Nat) | Q64 => (8 : Nat)

theorem size_quantity_nat_pos :
    ∀ q, ∃ n, size_quantity_nat q = n + 1 := by
  intro q; cases q <;> exact ⟨_, rfl⟩

/-! # Memory values -/

/-! A ``memory value'' is a byte-sized quantity that describes the current
  content of a memory cell.  It can be either:
- a concrete 8-bit integer;
- a byte-sized fragment of an opaque value;
- the special constant `Undef` that represents uninitialized memory. -/

/-- Values stored in memory cells. -/
inductive memval : Type where
  | Undef : memval
  | Byte : CompCert.Byte → memval
  | Fragment : Values.val → quantity → Nat → memval
  deriving Inhabited
-- Lean: `Byte` is not exported, it would shadow the integer type `CompCert.Byte`
-- (Rocq's `byte`); the text writes `.Byte b` (ADAPTATIONS.md).
export memval (Undef Fragment)

/-! # Encoding and decoding integers -/

/-- We define functions to convert between integers and lists of bytes
  of a given length -/
def bytes_of_int (n : Nat) (x : Int) : List CompCert.Byte :=
  match n with
  | 0 => []
  | m + 1 => Wrd.repr 8 x :: bytes_of_int m (zdiv x 256)

def int_of_bytes (l : List CompCert.Byte) : Int :=
  match l with
  | [] => 0
  | b :: l' => Wrd.unsigned b + int_of_bytes l' * 256

def rev_if_be (l : List CompCert.Byte) : List CompCert.Byte :=
  if Archi.big_endian then List.reverse l else l

def encode_int (sz : Nat) (x : Int) : List CompCert.Byte :=
  rev_if_be (bytes_of_int sz x)

def decode_int (b : List CompCert.Byte) : Int :=
  int_of_bytes (rev_if_be b)

/-! Length properties -/

theorem length_bytes_of_int :
    ∀ n x, (bytes_of_int n x).length = n := by
  intro n
  induction n with
  | zero => intro x; rfl
  | succ n ih => intro x; simp [bytes_of_int, ih]

theorem rev_if_be_length :
    ∀ l, (rev_if_be l).length = l.length := by
  intro l; unfold rev_if_be; cases Archi.big_endian <;> simp

theorem encode_int_length :
    ∀ sz x, (encode_int sz x).length = sz := by
  intro sz x; unfold encode_int; rw [rev_if_be_length, length_bytes_of_int]

/-! Decoding after encoding -/

-- Lean: `two_p` at a natural multiple of 8 is a power of 256.
private theorem two_p_nat8 (n : Nat) : two_p ((n : Int) * 8) = (256 : Int) ^ n := by
  unfold two_p
  rw [if_neg (by omega)]
  have : ((n : Int) * 8).toNat = 8 * n := by omega
  rw [this, Int.pow_mul]
  rfl

-- Lean: `Byte.unsigned (Byte.repr x) = x mod 256`.
private theorem unsigned_repr8 (x : Int) :
    Wrd.unsigned (Wrd.repr 8 x) = x % 256 := by
  simp only [Wrd.unsigned, Wrd.repr, BitVec.toNat_ofInt]
  have hp : (((2 ^ 8 : Nat) : Int)) = 256 := by decide
  rw [hp]
  have hm : 0 ≤ x % (256 : Int) := Int.emod_nonneg _ (by omega)
  rw [Int.toNat_of_nonneg hm]

private theorem zdiv256 (x : Int) : zdiv x 256 = x / 256 := by
  simp [zdiv, Int.fdiv_eq_ediv]

private theorem int_of_bytes_of_int_pow :
    ∀ (n : Nat) (x : Int), int_of_bytes (bytes_of_int n x) = x % (256 : Int) ^ n := by
  intro n
  induction n with
  | zero => intro x; simp [bytes_of_int, int_of_bytes]
  | succ n ih =>
      intro x
      simp only [bytes_of_int, int_of_bytes, unsigned_repr8, ih, zdiv256]
      have hpos : (0 : Int) < (256 : Int) ^ n := Int.pow_pos (by omega)
      rw [Int.pow_succ, Int.mul_comm ((256 : Int) ^ n) 256]
      generalize hP : (256 : Int) ^ n = P at hpos ⊢
      have h1 := Int.mul_ediv_add_emod x 256
      have h2 := Int.mul_ediv_add_emod (x / 256) P
      have b1 := Int.emod_nonneg x (by omega : (256 : Int) ≠ 0)
      have b2 := Int.emod_lt_of_pos x (by omega : (0 : Int) < 256)
      have b3 := Int.emod_nonneg (x / 256) (Int.ne_of_gt hpos)
      have b4 := Int.emod_lt_of_pos (x / 256) hpos
      refine ((Int.ediv_emod_unique (q := x / 256 / P) (by omega)).mpr ⟨?_, ?_, ?_⟩).2.symm
      · rw [_root_.Int.mul_assoc]
        generalize P * (x / 256 / P) = t at h2 ⊢
        omega
      · omega
      · omega

theorem int_of_bytes_of_int :
    ∀ n x,
    int_of_bytes (bytes_of_int n x) = x % (two_p ((n : Int) * 8)) := by
  intro n x
  rw [two_p_nat8, int_of_bytes_of_int_pow]

theorem rev_if_be_involutive :
    ∀ l, rev_if_be (rev_if_be l) = l := by
  intro l; unfold rev_if_be; cases Archi.big_endian <;> simp

theorem decode_encode_int :
    ∀ n x, decode_int (encode_int n x) = x % (two_p ((n : Int) * 8)) := by
  intro n x
  unfold decode_int encode_int
  rw [rev_if_be_involutive, int_of_bytes_of_int]

theorem decode_encode_int_1 :
    ∀ x : I32, Wrd.repr 32 (decode_int (encode_int 1 (Wrd.unsigned x))) = Wrd.zero_ext 8 x := by
  intro x
  rw [decode_encode_int, two_p_nat8]
  simp [Wrd.zero_ext, Wrd.repr, Wrd.unsigned, zmod, Coqlib.two_power_nat, Int.fmod_eq_emod]

theorem decode_encode_int_2 :
    ∀ x : I32, Wrd.repr 32 (decode_int (encode_int 2 (Wrd.unsigned x))) = Wrd.zero_ext 16 x := by
  intro x
  rw [decode_encode_int, two_p_nat8]
  simp [Wrd.zero_ext, Wrd.repr, Wrd.unsigned, zmod, Coqlib.two_power_nat, Int.fmod_eq_emod]

theorem decode_encode_int_4 :
    ∀ x : I32, Wrd.repr 32 (decode_int (encode_int 4 (Wrd.unsigned x))) = x := by
  intro x
  rw [decode_encode_int, two_p_nat8]
  have hb := BitVec.isLt x
  have : (Wrd.unsigned x) % (256 : Int) ^ 4 = Wrd.unsigned x := by
    simp only [Wrd.unsigned]
    exact Int.emod_eq_of_lt (by omega) (by simp at hb ⊢; omega)
  rw [this]
  simp [Wrd.repr, Wrd.unsigned]

theorem decode_encode_int_8 :
    ∀ x : I64, Wrd.repr 64 (decode_int (encode_int 8 (Wrd.unsigned x))) = x := by
  intro x
  rw [decode_encode_int, two_p_nat8]
  have hb := BitVec.isLt x
  have : (Wrd.unsigned x) % (256 : Int) ^ 8 = Wrd.unsigned x := by
    simp only [Wrd.unsigned]
    exact Int.emod_eq_of_lt (by omega) (by simp at hb ⊢; omega)
  rw [this]
  simp [Wrd.repr, Wrd.unsigned]

/-- A length-`n` encoding depends only on the low `8*n` bits of the integer. -/
theorem bytes_of_int_mod :
    ∀ (n : Nat) x y,
    eqmod (two_p ((n : Int) * 8)) x y →
    bytes_of_int n x = bytes_of_int n y := by
  intro n
  induction n with
  | zero => intro x y _; rfl
  | succ n ih =>
      intro x y ⟨k, hk⟩
      rw [two_p_nat8, Int.pow_succ, Int.mul_comm ((256 : Int) ^ n) 256] at hk
      simp only [bytes_of_int, zdiv256]
      have hx : x = y + 256 * (k * (256 : Int) ^ n) := by
        rw [hk, Int.mul_left_comm]; omega
      congr 1
      · apply BitVec.eq_of_toNat_eq
        apply Int.ofNat_inj.mp
        have e1 := unsigned_repr8 x
        have e2 := unsigned_repr8 y
        simp only [Wrd.unsigned] at e1 e2
        rw [e1, e2, hx, Int.add_mul_emod_self_left]
      · apply ih
        refine ⟨k, ?_⟩
        rw [two_p_nat8, hx, Int.mul_comm 256, Int.add_mul_ediv_right _ _ (by omega)]
        omega

theorem encode_int_8_mod :
    ∀ x y,
    eqmod (two_p 8) x y →
    encode_int 1 x = encode_int 1 y := by
  intro x y h
  unfold encode_int
  rw [bytes_of_int_mod 1 x y (by simpa using h)]

theorem encode_int_16_mod :
    ∀ x y,
    eqmod (two_p 16) x y →
    encode_int 2 x = encode_int 2 y := by
  intro x y h
  unfold encode_int
  rw [bytes_of_int_mod 2 x y (by simpa using h)]

/-! # Encoding and decoding values -/

def inj_bytes (bl : List CompCert.Byte) : List memval :=
  List.map .Byte bl

def proj_bytes (vl : List memval) : Option (List CompCert.Byte) :=
  match vl with
  | [] => some []
  | .Byte b :: vl' =>
      match proj_bytes vl' with | none => none | some bl => some (b :: bl)
  | _ => none

theorem length_inj_bytes :
    ∀ bl, (inj_bytes bl).length = bl.length := by
  intro bl; simp [inj_bytes]

theorem proj_inj_bytes :
    ∀ bl, proj_bytes (inj_bytes bl) = some bl := by
  intro bl
  induction bl with
  | nil => rfl
  | cons b bl ih =>
      simp only [inj_bytes, List.map_cons, proj_bytes] at ih ⊢
      rw [ih]

theorem inj_proj_bytes :
    ∀ cl bl, proj_bytes cl = some bl → cl = inj_bytes bl := by
  intro cl
  induction cl with
  | nil => intro bl h; simp [proj_bytes] at h; subst h; rfl
  | cons c cl ih =>
      intro bl h
      cases c with
      | Byte b =>
          simp only [proj_bytes] at h
          cases hp : proj_bytes cl with
          | none => simp [hp] at h
          | some bl' =>
              simp only [hp, Option.some.injEq] at h
              subst h
              simp [inj_bytes, ih bl' hp]
      | Undef => simp [proj_bytes] at h
      | Fragment _ _ _ => simp [proj_bytes] at h

def inj_value_rec (n : Nat) (v : Values.val) (q : quantity) : List memval :=
  match n with
  | 0 => []
  | m + 1 => Fragment v q m :: inj_value_rec m v q

def inj_value (q : quantity) (v : Values.val) : List memval :=
  inj_value_rec (size_quantity_nat q) v q

def check_value (n : Nat) (v : Values.val) (q : quantity) (vl : List memval) : Bool :=
  match n, vl with
  | 0, [] => true
  | m + 1, Fragment v' q' m' :: vl' =>
      decide (v = v') && decide (q = q') && Nat.beq m m' && check_value m v q vl'
  | _, _ => false

def proj_value (q : quantity) (vl : List memval) : Values.val :=
  match vl with
  | Fragment v _q' _n :: _vl' =>
      if check_value (size_quantity_nat q) v q vl then v else .Vundef
  | _ => .Vundef

def encode_val (chunk : AST.memory_chunk) (v : Values.val) : List memval :=
  match v, chunk with
  | .Vint n, .Mbool | .Vint n, .Mint8signed | .Vint n, .Mint8unsigned =>
      inj_bytes (encode_int 1 (Wrd.unsigned n))
  | .Vint n, .Mint16signed | .Vint n, .Mint16unsigned => inj_bytes (encode_int 2 (Wrd.unsigned n))
  | .Vint n, .Mint32 => inj_bytes (encode_int 4 (Wrd.unsigned n))
  | .Vptr _b _ofs, .Mint32 => if Archi.ptr64 then List.replicate 4 Undef else inj_value Q32 v
  | .Vlong n, .Mint64 => inj_bytes (encode_int 8 (Wrd.unsigned n))
  | .Vptr _b _ofs, .Mint64 => if Archi.ptr64 then inj_value Q64 v else List.replicate 8 Undef
  | .Vsingle n, .Mfloat32 => inj_bytes (encode_int 4 (Wrd.unsigned (Float32.to_bits n)))
  | .Vfloat n, .Mfloat64 => inj_bytes (encode_int 8 (Wrd.unsigned (Float.to_bits n)))
  | _, .Many32 => inj_value Q32 v
  | _, .Many64 => inj_value Q64 v
  | _, _ => List.replicate (size_chunk_nat chunk) Undef

def decode_val (chunk : AST.memory_chunk) (vl : List memval) : Values.val :=
  match proj_bytes vl with
  | some bl =>
      match chunk with
      | .Mbool => Val.norm_bool (.Vint (Wrd.zero_ext 8 (Wrd.repr 32 (decode_int bl))))
      | .Mint8signed => .Vint (Wrd.sign_ext 8 (Wrd.repr 32 (decode_int bl)))
      | .Mint8unsigned => .Vint (Wrd.zero_ext 8 (Wrd.repr 32 (decode_int bl)))
      | .Mint16signed => .Vint (Wrd.sign_ext 16 (Wrd.repr 32 (decode_int bl)))
      | .Mint16unsigned => .Vint (Wrd.zero_ext 16 (Wrd.repr 32 (decode_int bl)))
      | .Mint32 => .Vint (Wrd.repr 32 (decode_int bl))
      | .Mint64 => .Vlong (Wrd.repr 64 (decode_int bl))
      | .Mfloat32 => .Vsingle (CFloat32.ofBits (Wrd.repr 32 (decode_int bl)))
      | .Mfloat64 => .Vfloat (CFloat.ofBits (Wrd.repr 64 (decode_int bl)))
      | .Many32 => .Vundef
      | .Many64 => .Vundef
  | none =>
      match chunk with
      | .Mint32 => if Archi.ptr64 then .Vundef else Values.Val.load_result chunk (proj_value Q32 vl)
      | .Many32 => Values.Val.load_result chunk (proj_value Q32 vl)
      | .Mint64 => if Archi.ptr64 then Values.Val.load_result chunk (proj_value Q64 vl) else .Vundef
      | .Many64 => Values.Val.load_result chunk (proj_value Q64 vl)
      | _ => .Vundef

-- Rocq: Ltac solve_encode_val_length := ... (a case analysis: `cases <;> simp` below).

theorem encode_val_length :
    ∀ chunk v, (encode_val chunk v).length = size_chunk_nat chunk := by
  intro chunk v
  cases v <;> cases chunk <;>
    simp [encode_val, length_inj_bytes, encode_int_length, inj_value, inj_value_rec,
      size_quantity_nat, size_chunk_nat, size_chunk, Archi.ptr64]

-- Lean: `Val.eq v v` decides to `true` (Rocq: `rewrite dec_eq_true`), as a `simp` fact.
private theorem val_eq_self (v : Values.val) : decide (v = v) = true := by simp

theorem check_inj_value :
    ∀ v q n, check_value n v q (inj_value_rec n v q) = true := by
  intro v q n
  induction n with
  | zero => rfl
  | succ n ih => simp [check_value, inj_value_rec, ih, Nat.beq_refl]

theorem proj_inj_value :
    ∀ q v, proj_value q (inj_value q v) = v := by
  intro q v
  have := check_inj_value v q (size_quantity_nat q)
  cases q <;> simp only [inj_value, size_quantity_nat, inj_value_rec, proj_value] at this ⊢ <;>
    simp [this]

theorem in_inj_value :
    ∀ mv v q, mv ∈ inj_value q v → ∃ n, mv = Fragment v q n := by
  intro mv v q
  unfold inj_value
  generalize size_quantity_nat q = n
  induction n with
  | zero => intro h; cases h
  | succ n ih =>
      intro h
      simp only [inj_value_rec, List.mem_cons] at h
      rcases h with h | h
      · exact ⟨n, h⟩
      · exact ih h

theorem proj_inj_value_mismatch :
    ∀ q1 q2 v, q1 ≠ q2 → proj_value q1 (inj_value q2 v) = .Vundef := by
  intro q1 q2 v hne
  cases q1 <;> cases q2 <;> first | exact absurd rfl hne |
    simp [proj_value, inj_value, inj_value_rec, size_quantity_nat, check_value]

def decode_encode_val (v1 : Values.val) (chunk1 chunk2 : AST.memory_chunk) (v2 : Values.val) : Prop :=
  match v1, chunk1, chunk2 with
  | .Vundef, _, _ => v2 = .Vundef
  | .Vint n, .Mbool, .Mint8signed | .Vint n, .Mint8signed, .Mint8signed
  | .Vint n, .Mint8unsigned, .Mint8signed => v2 = .Vint (Wrd.sign_ext 8 n)
  | .Vint n, .Mbool, .Mint8unsigned | .Vint n, .Mint8signed, .Mint8unsigned
  | .Vint n, .Mint8unsigned, .Mint8unsigned => v2 = .Vint (Wrd.zero_ext 8 n)
  | .Vint n, .Mbool, .Mbool | .Vint n, .Mint8signed, .Mbool
  | .Vint n, .Mint8unsigned, .Mbool => v2 = Val.norm_bool (.Vint (Wrd.zero_ext 8 n))
  | .Vint n, .Mint16signed, .Mint16signed => v2 = .Vint (Wrd.sign_ext 16 n)
  | .Vint n, .Mint16unsigned, .Mint16signed => v2 = .Vint (Wrd.sign_ext 16 n)
  | .Vint n, .Mint16signed, .Mint16unsigned => v2 = .Vint (Wrd.zero_ext 16 n)
  | .Vint n, .Mint16unsigned, .Mint16unsigned => v2 = .Vint (Wrd.zero_ext 16 n)
  | .Vint n, .Mint32, .Mint32 => v2 = .Vint n
  | .Vint n, .Many32, .Many32 => v2 = .Vint n
  | .Vint n, .Mint32, .Mfloat32 => v2 = .Vsingle (CFloat32.ofBits n)
  | .Vint n, .Many64, .Many64 => v2 = .Vint n
  | .Vint _, .Mint64, _ | .Vint _, .Mfloat32, _ | .Vint _, .Mfloat64, _
  | .Vint _, .Many64, _ => v2 = .Vundef
  | .Vint _, _, _ => True /- nothing meaningful to say about v2 -/
  | .Vptr b ofs, .Mint32, .Mint32 | .Vptr b ofs, .Mint32, .Many32
  | .Vptr b ofs, .Many32, .Mint32 | .Vptr b ofs, .Many32, .Many32 =>
      v2 = if Archi.ptr64 then .Vundef else .Vptr b ofs
  | .Vptr b ofs, .Mint64, .Mint64 | .Vptr b ofs, .Mint64, .Many64 =>
      v2 = if Archi.ptr64 then .Vptr b ofs else .Vundef
  | .Vptr b ofs, .Many64, .Many64 => v2 = .Vptr b ofs
  | .Vptr b ofs, .Many64, .Mint64 => v2 = if Archi.ptr64 then .Vptr b ofs else .Vundef
  | .Vptr _ _, _, _ => v2 = .Vundef
  | .Vlong n, .Mint64, .Mint64 => v2 = .Vlong n
  | .Vlong n, .Mint64, .Mfloat64 => v2 = .Vfloat (CFloat.ofBits n)
  | .Vlong n, .Many64, .Many64 => v2 = .Vlong n
  | .Vlong _, .Mbool, _ | .Vlong _, .Mint8signed, _ | .Vlong _, .Mint8unsigned, _
  | .Vlong _, .Mint16signed, _ | .Vlong _, .Mint16unsigned, _ | .Vlong _, .Mint32, _
  | .Vlong _, .Mfloat32, _ | .Vlong _, .Mfloat64, _ | .Vlong _, .Many32, _ => v2 = .Vundef
  | .Vlong _, _, _ => True /- nothing meaningful to say about v2 -/
  | .Vfloat f, .Mfloat64, .Mfloat64 => v2 = .Vfloat f
  | .Vfloat f, .Mfloat64, .Mint64 => v2 = .Vlong (Float.to_bits f)
  | .Vfloat f, .Many64, .Many64 => v2 = .Vfloat f
  | .Vfloat _, .Mbool, _ | .Vfloat _, .Mint8signed, _ | .Vfloat _, .Mint8unsigned, _
  | .Vfloat _, .Mint16signed, _ | .Vfloat _, .Mint16unsigned, _ | .Vfloat _, .Mint32, _
  | .Vfloat _, .Mfloat32, _ | .Vfloat _, .Mint64, _ | .Vfloat _, .Many32, _ => v2 = .Vundef
  | .Vfloat _, _, _ => True   /- nothing interesting to say about v2 -/
  | .Vsingle f, .Mfloat32, .Mfloat32 => v2 = .Vsingle f
  | .Vsingle f, .Mfloat32, .Mint32 => v2 = .Vint (Float32.to_bits f)
  | .Vsingle f, .Many32, .Many32 => v2 = .Vsingle f
  | .Vsingle f, .Many64, .Many64 => v2 = .Vsingle f
  | .Vsingle _, .Mbool, _ | .Vsingle _, .Mint8signed, _ | .Vsingle _, .Mint8unsigned, _
  | .Vsingle _, .Mint16signed, _ | .Vsingle _, .Mint16unsigned, _ | .Vsingle _, .Mint32, _
  | .Vsingle _, .Mint64, _ | .Vsingle _, .Mfloat64, _ | .Vsingle _, .Many64, _ => v2 = .Vundef
  | .Vsingle _, _, _ => True /- nothing interesting to say about v2 -/

theorem decode_val_undef :
    ∀ bl chunk, decode_val chunk (Undef :: bl) = .Vundef := by
  intro bl chunk
  cases chunk <;> simp [decode_val, proj_bytes, proj_value, Values.Val.load_result, Archi.ptr64]

theorem proj_bytes_inj_value :
    ∀ q v, proj_bytes (inj_value q v) = none := by
  intro q v; cases q <;> rfl

-- Rocq: Ltac solve_decode_encode_val_general := ... (the `simp` set of the proof below).

-- Lean: Rocq's `Int.zero_ext_idem`, `Int.sign_ext_idem`, `Int.sign_ext_zero_ext` at the widths
-- used here (private copies of Rocq's general lemmas of lib/Integers.lean; ADAPTATIONS §12).
private theorem unsigned_zeroExt_8 (x : I32) :
    Wrd.unsigned (Wrd.zero_ext 8 x) = Wrd.unsigned x % 256 := by
  have hr0 := Int.emod_nonneg (Wrd.unsigned x) (by omega : (256 : Int) ≠ 0)
  have hr8 := Int.emod_lt_of_pos (Wrd.unsigned x) (by omega : (0 : Int) < 256)
  have hr32 : Wrd.unsigned x % 256 % 4294967296 = Wrd.unsigned x % 256 :=
    Int.emod_eq_of_lt hr0 (by omega)
  simp [Wrd.zero_ext, Wrd.unsigned, Wrd.repr, zmod, Coqlib.two_power_nat, Int.fmod_eq_emod]
  have hr32' : (x.toNat : Int) % 256 % 4294967296 = (x.toNat : Int) % 256 := by
    simpa only [Wrd.unsigned] using hr32
  have hr0' : 0 ≤ (x.toNat : Int) % 256 := by simpa only [Wrd.unsigned] using hr0
  rw [hr32']
  exact Int.max_eq_left hr0'

private theorem unsigned_zeroExt_16 (x : I32) :
    Wrd.unsigned (Wrd.zero_ext 16 x) = Wrd.unsigned x % 65536 := by
  have hr0 := Int.emod_nonneg (Wrd.unsigned x) (by omega : (65536 : Int) ≠ 0)
  have hr16 := Int.emod_lt_of_pos (Wrd.unsigned x) (by omega : (0 : Int) < 65536)
  have hr32 : Wrd.unsigned x % 65536 % 4294967296 = Wrd.unsigned x % 65536 :=
    Int.emod_eq_of_lt hr0 (by omega)
  simp [Wrd.zero_ext, Wrd.unsigned, Wrd.repr, zmod, Coqlib.two_power_nat, Int.fmod_eq_emod]
  have hr32' : (x.toNat : Int) % 65536 % 4294967296 = (x.toNat : Int) % 65536 := by
    simpa only [Wrd.unsigned] using hr32
  have hr0' : 0 ≤ (x.toNat : Int) % 65536 := by simpa only [Wrd.unsigned] using hr0
  rw [hr32']
  exact Int.max_eq_left hr0'

private theorem sign_ext_zero_ext_8 (x : I32) :
    Wrd.sign_ext 8 (Wrd.zero_ext 8 x) = Wrd.sign_ext 8 x := by
  unfold Wrd.sign_ext
  simp only [if_neg (by omega : ¬ (8 : Int) ≤ 0)]
  rw [unsigned_zeroExt_8]
  simp [Coqlib.two_power_nat, zmod, Int.fmod_eq_emod]

private theorem sign_ext_zero_ext_16 (x : I32) :
    Wrd.sign_ext 16 (Wrd.zero_ext 16 x) = Wrd.sign_ext 16 x := by
  unfold Wrd.sign_ext
  simp only [if_neg (by omega : ¬ (16 : Int) ≤ 0)]
  rw [unsigned_zeroExt_16]
  simp [Coqlib.two_power_nat, zmod, Int.fmod_eq_emod]

private theorem decode_encode_int_1s (x : I32) :
    Wrd.sign_ext 8 (Wrd.repr 32 (decode_int (encode_int 1 (Wrd.unsigned x)))) = Wrd.sign_ext 8 x := by
  rw [decode_encode_int_1, sign_ext_zero_ext_8]

private theorem decode_encode_int_2s (x : I32) :
    Wrd.sign_ext 16 (Wrd.repr 32 (decode_int (encode_int 2 (Wrd.unsigned x)))) =
      Wrd.sign_ext 16 x := by
  rw [decode_encode_int_2, sign_ext_zero_ext_16]

@[simp] private theorem cfloat_ofBits_toBits (f : CFloat) : CFloat.ofBits (Float.to_bits f) = f := by
  cases f; rfl

@[simp] private theorem cfloat32_ofBits_toBits (f : CFloat32) : CFloat32.ofBits (Float32.to_bits f) = f := by
  cases f; rfl

private theorem decode_val_repeat_undef (chunk : AST.memory_chunk) :
    decode_val chunk (List.replicate (size_chunk_nat chunk) Undef) = .Vundef := by
  cases chunk <;>
    simp [decode_val, proj_bytes, proj_value, size_chunk_nat, size_chunk, Values.Val.load_result,
      Archi.ptr64]

private theorem decode_val_repeat_undef' (chunk : AST.memory_chunk) (n : Nat) :
    decode_val chunk (List.replicate (n + 1) Undef) = .Vundef := by
  rw [List.replicate_succ]; exact decode_val_undef _ _

-- Lean: Rocq's `Int.zero_ext_idem`/`Int.sign_ext_idem` at the widths 8 and 16, as `simp` facts.
private theorem zero_ext_idem8 (i : I32) : Wrd.zero_ext 8 (Wrd.zero_ext 8 i) = Wrd.zero_ext 8 i :=
  Wrd.zero_ext_idem 8 i (by decide)
private theorem zero_ext_idem16 (i : I32) : Wrd.zero_ext 16 (Wrd.zero_ext 16 i) = Wrd.zero_ext 16 i :=
  Wrd.zero_ext_idem 16 i (by decide)
private theorem sign_ext_idem8 (i : I32) : Wrd.sign_ext 8 (Wrd.sign_ext 8 i) = Wrd.sign_ext 8 i :=
  Wrd.sign_ext_idem 8 i (by decide)
private theorem sign_ext_idem16 (i : I32) : Wrd.sign_ext 16 (Wrd.sign_ext 16 i) = Wrd.sign_ext 16 i :=
  Wrd.sign_ext_idem 16 i (by decide)

set_option linter.unusedSimpArgs false in
theorem decode_encode_val_general :
    ∀ v chunk1 chunk2,
    decode_encode_val v chunk1 chunk2 (decode_val chunk2 (encode_val chunk1 v)) := by
  intro v chunk1 chunk2
  cases v <;> cases chunk1 <;>
    simp only [encode_val, Archi.ptr64, if_true, size_chunk_nat, size_chunk] <;>
    cases chunk2 <;>
    simp [decode_encode_val, decode_val, proj_inj_bytes, proj_bytes_inj_value, proj_inj_value,
      proj_inj_value_mismatch, decode_encode_int_1, decode_encode_int_2, decode_encode_int_4,
      decode_encode_int_8, decode_encode_int_1s, decode_encode_int_2s, zero_ext_idem8,
      zero_ext_idem16, sign_ext_zero_ext_8, sign_ext_zero_ext_16, Values.Val.load_result, Archi.ptr64,
      decode_val_repeat_undef', proj_bytes, inj_value, inj_value_rec, size_quantity_nat,
      proj_value, check_value]

theorem decode_encode_val_similar :
    ∀ v1 chunk1 chunk2 v2,
    AST.type_of_chunk chunk1 = AST.type_of_chunk chunk2 →
    size_chunk chunk1 = size_chunk chunk2 →
    decode_encode_val v1 chunk1 chunk2 v2 →
    v2 = Values.Val.load_result chunk2 v1 := by
  intro v1 chunk1 chunk2 v2
  cases v1 <;> cases chunk1 <;> cases chunk2 <;>
    simp [AST.type_of_chunk, size_chunk, decode_encode_val, Values.Val.load_result, Archi.ptr64]

-- Lean: Rocq's `Val.norm_bool` results are booleans or `Vundef`.
private theorem normBool_cases (v : Values.val) :
    Val.norm_bool v = .Vundef ∨ Val.norm_bool v = .Vint 0 ∨ Val.norm_bool v = .Vint 1 := by
  cases v with
  | Vint n =>
      unfold Val.norm_bool Values.Val.is_bool
      by_cases h1 : n = 1 <;> by_cases h0 : n = 0 <;> simp_all [Values.Vtrue, Values.Vfalse, Wrd.one, Wrd.zero]
  | _ => simp [Val.norm_bool, Values.Val.is_bool, Values.Vtrue, Values.Vfalse]

theorem decode_val_xtype :
    ∀ chunk cl,
    Val.has_rettype (decode_val chunk cl) (AST.xtype_of_chunk chunk) := by
  intro chunk cl
  unfold decode_val
  cases proj_bytes cl with
  | some bl =>
      cases chunk <;> simp [AST.xtype_of_chunk, Values.Val.has_rettype,
        sign_ext_idem8, sign_ext_idem16, zero_ext_idem8, zero_ext_idem16]
      rcases normBool_cases (.Vint (Wrd.zero_ext 8 (Wrd.repr 32 (decode_int bl)))) with
        h | h | h <;> rw [h] <;> decide
  | none =>
      cases chunk <;> first | exact Values.Val.load_result_xtype _ _ | trivial

theorem decode_val_type :
    ∀ chunk cl,
    Val.has_type (decode_val chunk cl) (AST.type_of_chunk chunk) := by
  intro chunk cl
  rw [← AST.proj_xtype_of_chunk]
  exact Values.Val.has_proj_xtype _ _ (decode_val_xtype chunk cl)

theorem encode_val_int8_signed_unsigned :
    ∀ v, encode_val .Mint8signed v = encode_val .Mint8unsigned v := by
  intro v; cases v <;> rfl

theorem encode_val_int16_signed_unsigned :
    ∀ v, encode_val .Mint16signed v = encode_val .Mint16unsigned v := by
  intro v; cases v <;> rfl

-- Lean: `Int.eqmod (two_p n) (Int.unsigned (ext n x)) (Int.unsigned x)` for the extensions below.
private theorem eqmod_unsigned_ext (k : Nat) (x y : I32)
    (h : (Wrd.unsigned x) % (2 : Int) ^ k = (Wrd.unsigned y) % (2 : Int) ^ k) :
    eqmod (two_p (k : Int)) (Wrd.unsigned x) (Wrd.unsigned y) := by
  unfold eqmod two_p
  rw [if_neg (by omega)]
  have hk : ((k : Int)).toNat = k := by omega
  rw [hk]
  refine ⟨Wrd.unsigned x / (2 : Int) ^ k - Wrd.unsigned y / (2 : Int) ^ k, ?_⟩
  have e1 := Int.mul_ediv_add_emod (Wrd.unsigned x) ((2 : Int) ^ k)
  have e2 := Int.mul_ediv_add_emod (Wrd.unsigned y) ((2 : Int) ^ k)
  rw [Int.sub_mul, Int.mul_comm (Wrd.unsigned x / _), Int.mul_comm (Wrd.unsigned y / _)]
  omega

-- Lean: low-bit agreement of `zero_ext`/`sign_ext` with their argument.
private theorem unsigned_zeroExt_mod8 (x : I32) :
    Wrd.unsigned (Wrd.zero_ext 8 x) % 256 = Wrd.unsigned x % 256 := by
  unfold Wrd.zero_ext
  simp only [if_neg (by omega : ¬ (8 : Int) ≤ 0)]
  simp only [Wrd.unsigned, Wrd.repr, BitVec.toNat_ofInt, Coqlib.two_power_nat, zmod, Int.fmod_eq_emod]
  have h0 : (0 : Int) ≤ (x.toNat : Int) := by omega
  generalize (x.toNat : Int) = u at h0 ⊢
  simp
  omega

private theorem unsigned_signExt_mod8 (x : I32) :
    Wrd.unsigned (Wrd.sign_ext 8 x) % 256 = Wrd.unsigned x % 256 := by
  unfold Wrd.sign_ext
  simp only [if_neg (by omega : ¬ (8 : Int) ≤ 0)]
  simp only [Wrd.unsigned, Wrd.repr, BitVec.toNat_ofInt, Coqlib.two_power_nat, zmod, Int.fmod_eq_emod]
  have h0 : (0 : Int) ≤ (x.toNat : Int) := by omega
  generalize (x.toNat : Int) = u at h0 ⊢
  simp
  split <;> omega

private theorem unsigned_zeroExt_mod16 (x : I32) :
    Wrd.unsigned (Wrd.zero_ext 16 x) % 65536 = Wrd.unsigned x % 65536 := by
  unfold Wrd.zero_ext
  simp only [if_neg (by omega : ¬ (16 : Int) ≤ 0)]
  simp only [Wrd.unsigned, Wrd.repr, BitVec.toNat_ofInt, Coqlib.two_power_nat, zmod, Int.fmod_eq_emod]
  have h0 : (0 : Int) ≤ (x.toNat : Int) := by omega
  generalize (x.toNat : Int) = u at h0 ⊢
  simp
  omega

private theorem unsigned_signExt_mod16 (x : I32) :
    Wrd.unsigned (Wrd.sign_ext 16 x) % 65536 = Wrd.unsigned x % 65536 := by
  unfold Wrd.sign_ext
  simp only [if_neg (by omega : ¬ (16 : Int) ≤ 0)]
  simp only [Wrd.unsigned, Wrd.repr, BitVec.toNat_ofInt, Coqlib.two_power_nat, zmod, Int.fmod_eq_emod]
  have h0 : (0 : Int) ≤ (x.toNat : Int) := by omega
  generalize (x.toNat : Int) = u at h0 ⊢
  simp
  split <;> omega

theorem encode_val_int8_zero_ext :
    ∀ n, encode_val .Mint8unsigned (.Vint (Wrd.zero_ext 8 n)) = encode_val .Mint8unsigned (.Vint n) := by
  intro n
  simp only [encode_val]
  congr 1
  apply encode_int_8_mod
  apply eqmod_unsigned_ext 8
  rw [show ((2 : Int) ^ 8) = 256 by decide, unsigned_zeroExt_mod8]

theorem encode_val_int8_sign_ext :
    ∀ n, encode_val .Mint8signed (.Vint (Wrd.sign_ext 8 n)) = encode_val .Mint8signed (.Vint n) := by
  intro n
  simp only [encode_val]
  congr 1
  apply encode_int_8_mod
  apply eqmod_unsigned_ext 8
  rw [show ((2 : Int) ^ 8) = 256 by decide, unsigned_signExt_mod8]

theorem encode_val_int16_zero_ext :
    ∀ n, encode_val .Mint16unsigned (.Vint (Wrd.zero_ext 16 n)) = encode_val .Mint16unsigned (.Vint n) := by
  intro n
  simp only [encode_val]
  congr 1
  apply encode_int_16_mod
  apply eqmod_unsigned_ext 16
  rw [show ((2 : Int) ^ 16) = 65536 by decide, unsigned_zeroExt_mod16]

theorem encode_val_int16_sign_ext :
    ∀ n, encode_val .Mint16signed (.Vint (Wrd.sign_ext 16 n)) = encode_val .Mint16signed (.Vint n) := by
  intro n
  simp only [encode_val]
  congr 1
  apply encode_int_16_mod
  apply eqmod_unsigned_ext 16
  rw [show ((2 : Int) ^ 16) = 65536 by decide, unsigned_signExt_mod16]

theorem decode_val_cast :
    ∀ chunk l,
    let v := decode_val chunk l
    match chunk with
    | .Mbool => v = Val.norm_bool v
    | .Mint8signed => v = Values.Val.sign_ext 8 v
    | .Mint8unsigned => v = Values.Val.zero_ext 8 v
    | .Mint16signed => v = Values.Val.sign_ext 16 v
    | .Mint16unsigned => v = Values.Val.zero_ext 16 v
    | _ => True := by
  intro chunk l
  simp only
  unfold decode_val
  cases proj_bytes l with
  | some bl =>
      cases chunk <;> simp [Values.Val.sign_ext, Values.Val.zero_ext, sign_ext_idem8, sign_ext_idem16,
        zero_ext_idem8, zero_ext_idem16]
      rcases normBool_cases (.Vint (Wrd.zero_ext 8 (Wrd.repr 32 (decode_int bl)))) with
        h | h | h <;> rw [h] <;> rfl
  | none => cases chunk <;> simp [Values.Val.sign_ext, Values.Val.zero_ext, Val.norm_bool, Values.Val.is_bool]

/-- Pointers cannot be forged. -/
def quantity_chunk (chunk : AST.memory_chunk) :=
  match chunk with
  | .Mint64 | .Mfloat64 | .Many64 => Q64
  | _ => Q32

inductive shape_encoding (chunk : AST.memory_chunk) (v : Values.val) : List memval → Prop where
  | shape_encoding_f : ∀ q i mvl,
      (chunk = .Mint32 ∨ chunk = .Many32 ∨ chunk = .Mint64 ∨ chunk = .Many64) →
      q = quantity_chunk chunk →
      i + 1 = size_quantity_nat q →
      (∀ mv, mv ∈ mvl → ∃ j, mv = Fragment v q j ∧ j + 1 ≠ size_quantity_nat q) →
      shape_encoding chunk v (Fragment v q i :: mvl)
  | shape_encoding_b : ∀ b mvl,
      (match v with | .Vint _ => True | .Vlong _ => True | .Vfloat _ => True
                    | .Vsingle _ => True | _ => False) →
      (∀ mv, mv ∈ mvl → ∃ b', mv = .Byte b') →
      shape_encoding chunk v (.Byte b :: mvl)
  | shape_encoding_u : ∀ mvl,
      (∀ mv, mv ∈ mvl → mv = Undef) →
      shape_encoding chunk v (Undef :: mvl)
export shape_encoding (shape_encoding_f shape_encoding_b shape_encoding_u)

theorem encode_val_shape : ∀ chunk v, shape_encoding chunk v (encode_val chunk v) := by
  intro chunk v
  have A : ∀ mv q n, n < size_quantity_nat q → mv ∈ inj_value_rec n v q →
      ∃ j, mv = Fragment v q j ∧ j + 1 ≠ size_quantity_nat q := by
    intro mv q n
    induction n with
    | zero => intro _ h; cases h
    | succ n ih =>
        intro hn h
        simp only [inj_value_rec, List.mem_cons] at h
        rcases h with h | h
        · exact ⟨n, h, by omega⟩
        · exact ih (by omega) h
  have B : ∀ q, q = quantity_chunk chunk →
      (chunk = .Mint32 ∨ chunk = .Many32 ∨ chunk = .Mint64 ∨ chunk = .Many64) →
      shape_encoding chunk v (inj_value q v) := by
    intro q hq hc
    obtain ⟨sz', EQ'⟩ := size_quantity_nat_pos q
    unfold inj_value
    rw [EQ']
    exact shape_encoding_f q sz' _ hc hq EQ'.symm (fun mv h => A mv q sz' (by omega) h)
  have C : ∀ bl,
      (match v with | .Vint _ => True | .Vlong _ => True | .Vfloat _ => True
                    | .Vsingle _ => True | _ => False) →
      (inj_bytes bl).length = size_chunk_nat chunk →
      shape_encoding chunk v (inj_bytes bl) := by
    intro bl hv hl
    cases bl with
    | nil => obtain ⟨n, hn⟩ := size_chunk_nat_pos chunk; simp [inj_bytes] at hl; omega
    | cons b1 bl =>
        refine shape_encoding_b b1 _ hv ?_
        intro mv hmv
        simp only [List.mem_map] at hmv
        obtain ⟨b, _, rfl⟩ := hmv
        exact ⟨b, rfl⟩
  have D : ∀ n, shape_encoding chunk v (List.replicate (n + 1) Undef) := by
    intro n
    rw [List.replicate_succ]
    exact shape_encoding_u _ (fun mv h => List.eq_of_mem_replicate h)
  have LEN := encode_val_length chunk v
  cases v <;> cases chunk <;> simp only [encode_val, Archi.ptr64, if_true] at LEN ⊢
  all_goals first
    | exact B _ rfl (by simp)
    | exact C _ trivial LEN
    | exact D _

inductive shape_decoding (chunk : AST.memory_chunk) : List memval → Values.val → Prop where
  | shape_decoding_f : ∀ v q i mvl,
      (chunk = .Mint32 ∨ chunk = .Many32 ∨ chunk = .Mint64 ∨ chunk = .Many64) →
      q = quantity_chunk chunk →
      i + 1 = size_quantity_nat q →
      (∀ mv, mv ∈ mvl → ∃ j, mv = Fragment v q j ∧ j + 1 ≠ size_quantity_nat q) →
      shape_decoding chunk (Fragment v q i :: mvl) (Values.Val.load_result chunk v)
  | shape_decoding_b : ∀ b mvl v,
      (match v with | .Vptr _ _ => False | _ => True) →
      (∀ mv, mv ∈ mvl → ∃ b', mv = .Byte b') →
      shape_decoding chunk (.Byte b :: mvl) v
  | shape_decoding_u : ∀ mvl,
      shape_decoding chunk mvl .Vundef
export shape_decoding (shape_decoding_f shape_decoding_b shape_decoding_u)

theorem decode_val_shape : ∀ chunk mv1 mvl,
    shape_decoding chunk (mv1 :: mvl) (decode_val chunk (mv1 :: mvl)) := by
  intro chunk mv1 mvl
  have A : ∀ mv mvs bs, proj_bytes mvs = some bs → mv ∈ mvs → ∃ b, mv = .Byte b := by
    intro mv mvs
    induction mvs with
    | nil => intro _ _ h; cases h
    | cons a mvs ih =>
        intro bs hp hin
        cases a with
        | Byte i =>
            simp only [List.mem_cons] at hin
            rcases hin with h | h
            · exact ⟨i, h⟩
            · simp only [proj_bytes] at hp
              cases hq : proj_bytes mvs with
              | none => simp [hq] at hp
              | some bs' => exact ih bs' hq h
        | Undef => simp [proj_bytes] at hp
        | Fragment _ _ _ => simp [proj_bytes] at hp
  have B : ∀ v q mv n mvs, check_value n v q mvs = true → mv ∈ mvs →
      n < size_quantity_nat q → ∃ j, mv = Fragment v q j ∧ j + 1 ≠ size_quantity_nat q := by
    intro v q mv n
    induction n with
    | zero => intro mvs hc hin _; cases mvs with
      | nil => cases hin
      | cons _ _ => simp [check_value] at hc
    | succ n ih =>
        intro mvs hc hin hn
        cases mvs with
        | nil => cases hin
        | cons m mvs =>
            cases m with
            | Fragment v' q' m' =>
                simp only [check_value, Bool.and_eq_true, decide_eq_true_eq,
                  Nat.beq_eq] at hc
                obtain ⟨⟨⟨hv, hq⟩, hm⟩, hc⟩ := hc
                have := hv
                subst this hq hm
                simp only [List.mem_cons] at hin
                rcases hin with h | h
                · exact ⟨n, h, by omega⟩
                · exact ih mvs hc h (by omega)
            | Undef => simp [check_value] at hc
            | Byte _ => simp [check_value] at hc
  have U : ∀ mvs, shape_decoding chunk mvs (Values.Val.load_result chunk .Vundef) := by
    intro mvs
    have : Values.Val.load_result chunk .Vundef = .Vundef := by cases chunk <;> rfl
    rw [this]; exact shape_decoding_u _
  have C : ∀ q, size_quantity_nat q = size_chunk_nat chunk →
      (chunk = .Mint32 ∨ chunk = .Many32 ∨ chunk = .Mint64 ∨ chunk = .Many64) →
      shape_decoding chunk (mv1 :: mvl) (Values.Val.load_result chunk (proj_value q (mv1 :: mvl))) := by
    intro q hq hc
    unfold proj_value
    cases mv1 with
    | Fragment v q0 n =>
        obtain ⟨sz, EQ⟩ := size_quantity_nat_pos q
        rw [EQ]
        simp only [check_value]
        by_cases hqq : q = q0
        · subst hqq
          by_cases hn : Nat.beq sz n = true
          · have hn' : sz = n := Nat.beq_eq.mp hn
            subst hn'
            by_cases hcv : check_value sz v q mvl = true
            · simp only [decide_true, Bool.true_and, hn, hcv, if_true]
              refine shape_decoding_f v q sz mvl hc ?_ EQ.symm ?_
              · rcases hc with E | E | E | E <;> subst E <;> cases q <;>
                  first | rfl | (simp [size_quantity_nat, size_chunk_nat, size_chunk] at hq)
              · intro mv h; exact B v q mv sz mvl hcv h (by omega)
            · simp only [hcv, Bool.and_false, Bool.false_eq_true, if_false]; exact U _
          · simp only [hn, Bool.and_false, Bool.false_and, Bool.false_eq_true, if_false]
            exact U _
        · simp only [hqq, decide_false, Bool.and_false, Bool.false_and, Bool.false_eq_true,
            if_false]
          exact U _
    | Undef => exact U _
    | Byte _ => exact U _
  unfold decode_val
  cases PB : proj_bytes (mv1 :: mvl) with
  | some bl =>
      obtain ⟨b1, EQ1⟩ := A mv1 (mv1 :: mvl) bl PB List.mem_cons_self
      subst EQ1
      have hB : ∀ mv, mv ∈ mvl → ∃ b', mv = .Byte b' :=
        fun mv h => A mv _ bl PB (List.mem_cons_of_mem _ h)
      cases chunk <;> dsimp only
      case Mbool =>
        unfold Val.norm_bool
        split
        · exact shape_decoding_b _ _ _ trivial hB
        · exact shape_decoding_u _
      all_goals first
        | exact shape_decoding_u _
        | exact shape_decoding_b _ _ _ trivial hB
  | none =>
      cases chunk <;> simp only [Archi.ptr64, if_true]
      all_goals first
        | exact shape_decoding_u _
        | exact C _ rfl (by simp)

/-! # Compatibility with memory injections -/

/-- Relating two memory values according to a memory injection. -/
inductive memval_inject (f : meminj) : memval → memval → Prop where
  | memval_inject_byte :
      ∀ n, memval_inject f (.Byte n) (.Byte n)
  | memval_inject_frag :
      ∀ v1 v2 q n,
      Val.inject f v1 v2 →
      memval_inject f (Fragment v1 q n) (Fragment v2 q n)
  | memval_inject_undef :
      ∀ mv, memval_inject f Undef mv
export memval_inject (memval_inject_byte memval_inject_frag memval_inject_undef)

theorem memval_inject_incr :
    ∀ f f' v1 v2, memval_inject f v1 v2 → Values.inject_incr f f' → memval_inject f' v1 v2 := by
  intro f f' v1 v2 h hi
  cases h with
  | memval_inject_byte n => exact memval_inject_byte n
  | memval_inject_frag v1 v2 q n hv => exact memval_inject_frag v1 v2 q n (Values.val_inject_incr _ _ _ _ hi hv)
  | memval_inject_undef => exact memval_inject_undef _

/-- `decode_val`, applied to lists of memory values that are pairwise
  related by `memval_inject`, returns values that are related by `Val.inject`. -/
theorem proj_bytes_inject :
    ∀ f vl vl',
    list_forall2 (memval_inject f) vl vl' →
    ∀ bl,
    proj_bytes vl = some bl →
    proj_bytes vl' = some bl := by
  intro f vl vl' h
  induction h with
  | list_forall2_nil => intro bl hp; exact hp
  | list_forall2_cons a1 al b1 bl' hab _ ih =>
      intro bl hp
      cases hab with
      | memval_inject_byte n =>
          simp only [proj_bytes] at hp ⊢
          cases hq : proj_bytes al with
          | none => simp [hq] at hp
          | some bs => rw [ih bs hq]; simpa [hq] using hp
      | memval_inject_frag => simp [proj_bytes] at hp
      | memval_inject_undef => simp [proj_bytes] at hp

-- Lean: an injection is functional on defined values (Rocq: `inv H; inv H0; congruence` inline).
private theorem val_inject_right_unique {f : meminj} {v v₁ v₂ : Values.val}
    (h₁ : Val.inject f v v₁) (h₂ : Val.inject f v v₂) (hd : v ≠ .Vundef) : v₁ = v₂ := by
  cases h₁ <;> cases h₂ <;> simp_all

theorem check_value_inject :
    ∀ f vl vl',
    list_forall2 (memval_inject f) vl vl' →
    ∀ v v' q n,
    check_value n v q vl = true →
    Val.inject f v v' → v ≠ .Vundef →
    check_value n v' q vl' = true := by
  intro f vl vl' h
  induction h with
  | list_forall2_nil =>
      intro v v' q n hc _ _
      cases n <;> simp [check_value] at hc ⊢
  | list_forall2_cons a1 al b1 bl hab _ ih =>
      intro v v' q n hc hv hdef
      cases n with
      | zero => simp [check_value] at hc
      | succ n =>
          cases hab with
          | memval_inject_byte => simp [check_value] at hc
          | memval_inject_undef => simp [check_value] at hc
          | memval_inject_frag x x' q' i hx =>
              simp only [check_value, Bool.and_eq_true] at hc ⊢
              obtain ⟨⟨⟨heq, hq⟩, hi⟩, htail⟩ := hc
              have hxv : v = x := of_decide_eq_true heq
              subst x
              have hv' : v' = x' := val_inject_right_unique hv hx hdef
              subst x'
              exact ⟨⟨⟨val_eq_self v', hq⟩, hi⟩, ih v v' q n htail hv hdef⟩

theorem proj_value_inject :
    ∀ f q vl1 vl2,
    list_forall2 (memval_inject f) vl1 vl2 →
    Val.inject f (proj_value q vl1) (proj_value q vl2) := by
  intro f q vl1 vl2 h
  cases h with
  | list_forall2_nil => exact .val_inject_undef _
  | list_forall2_cons a1 al b1 bl hab ht =>
      cases hab with
      | memval_inject_byte => exact .val_inject_undef _
      | memval_inject_undef => exact .val_inject_undef _
      | memval_inject_frag v v' q' i hv =>
          simp only [proj_value]
          by_cases hc : check_value (size_quantity_nat q) v q (Fragment v q' i :: al) = true
          · by_cases hd : v = .Vundef
            · subst v
              simp only [ite_self]
              exact .val_inject_undef _
            · have hc' := check_value_inject f _ _
                (list_forall2_cons _ _ _ _ (memval_inject_frag v v' q' i hv) ht)
                v v' q (size_quantity_nat q) hc hv hd
              rw [if_pos hc, if_pos hc']
              exact hv
          · rw [if_neg hc]
            exact .val_inject_undef _

theorem proj_bytes_not_inject :
    ∀ f vl vl',
    list_forall2 (memval_inject f) vl vl' →
    proj_bytes vl = none → proj_bytes vl' ≠ none → Undef ∈ vl := by
  intro f vl vl' h
  induction h with
  | list_forall2_nil => intro hs; simp [proj_bytes] at hs
  | list_forall2_cons a1 al b1 bl hab _ ih =>
      intro hs ht
      cases hab with
      | memval_inject_undef => exact List.mem_cons_self
      | memval_inject_frag => simp [proj_bytes] at ht
      | memval_inject_byte n =>
          simp only [proj_bytes] at hs ht
          cases hsl : proj_bytes al with
          | some bs => simp [hsl] at hs
          | none =>
              have htl : proj_bytes bl ≠ none := by
                intro he
                simp [he] at ht
              exact List.mem_cons_of_mem _ (ih hsl htl)

theorem check_value_undef :
    ∀ n q v vl,
    Undef ∈ vl → check_value n v q vl = false := by
  intro n
  induction n with
  | zero =>
      intro q v vl hmem
      cases vl with
      | nil => cases hmem
      | cons mv l => cases mv <;> rfl
  | succ n ih =>
      intro q v vl hmem
      cases vl with
      | nil => rfl
      | cons mv l =>
          cases mv with
          | Undef => rfl
          | Byte b => rfl
          | Fragment x q' i =>
              have hm : Undef ∈ l := by simpa using hmem
              simp only [check_value]
              rw [ih q v l hm]
              simp

theorem proj_value_undef :
    ∀ q vl, Undef ∈ vl → proj_value q vl = .Vundef := by
  intro q vl hmem
  unfold proj_value
  cases vl with
  | nil => rfl
  | cons mv l =>
      cases mv with
      | Undef => rfl
      | Byte b => rfl
      | Fragment v q' i =>
          simp [check_value_undef (size_quantity_nat q) q v (Fragment v q' i :: l) hmem]

theorem decode_val_inject :
    ∀ f vl1 vl2 chunk,
    list_forall2 (memval_inject f) vl1 vl2 →
    Val.inject f (decode_val chunk vl1) (decode_val chunk vl2) := by
  intro f vl1 vl2 chunk h
  unfold decode_val
  cases hs : proj_bytes vl1 with
  | some bytes =>
      have ht := proj_bytes_inject f vl1 vl2 h bytes hs
      rw [ht]
      simp only
      cases chunk <;> simp only
      case Mbool =>
        by_cases hb : Values.Val.is_bool (.Vint (Wrd.zero_ext 8 (Wrd.repr 32 (decode_int bytes))))
        · simp [Val.norm_bool, hb]; exact .inject_int _
        · simp [Val.norm_bool, hb]; exact .val_inject_undef _
      all_goals constructor
  | none =>
      cases ht : proj_bytes vl2 with
      | some bytes =>
          have hmem := proj_bytes_not_inject f vl1 vl2 h hs (by simp [ht])
          have hp32 := proj_value_undef Q32 vl1 hmem
          have hp64 := proj_value_undef Q64 vl1 hmem
          cases chunk <;> simp [hp32, hp64, Values.Val.load_result] <;> exact .val_inject_undef _
      | none =>
          have hp32 := proj_value_inject f Q32 vl1 vl2 h
          have hp64 := proj_value_inject f Q64 vl1 vl2 h
          cases chunk <;> simp only
          all_goals first
            | exact .val_inject_undef _
            | exact Values.Val.load_result_inject _ _ _ _ hp32
            | exact Values.Val.load_result_inject _ _ _ _ hp64

/-- Symmetrically, `encode_val`, applied to values related by `Val.inject`,
  returns lists of memory values that are pairwise
  related by `memval_inject`. -/
theorem inj_bytes_inject :
    ∀ f bl, list_forall2 (memval_inject f) (inj_bytes bl) (inj_bytes bl) := by
  intro f bl
  induction bl with
  | nil => exact list_forall2_nil
  | cons b bl ih => exact list_forall2_cons _ _ _ _ (memval_inject_byte b) ih

theorem repeat_Undef_inject_any :
    ∀ f vl,
    list_forall2 (memval_inject f) (List.replicate vl.length Undef) vl := by
  intro f vl
  induction vl with
  | nil => exact list_forall2_nil
  | cons v vl ih => exact list_forall2_cons _ _ _ _ (memval_inject_undef v) ih

theorem repeat_Undef_inject_encode_val :
    ∀ f chunk v,
    list_forall2 (memval_inject f) (List.replicate (size_chunk_nat chunk) Undef)
      (encode_val chunk v) := by
  intro f chunk v
  have h := repeat_Undef_inject_any f (encode_val chunk v)
  rwa [encode_val_length] at h

theorem repeat_Undef_inject_self :
    ∀ f n,
    list_forall2 (memval_inject f) (List.replicate n Undef) (List.replicate n Undef) := by
  intro f n
  induction n with
  | zero => exact list_forall2_nil
  | succ n ih => exact list_forall2_cons _ _ _ _ (memval_inject_undef _) ih

theorem inj_value_inject :
    ∀ f v1 v2 q, Val.inject f v1 v2 →
    list_forall2 (memval_inject f) (inj_value q v1) (inj_value q v2) := by
  intro f v1 v2 q hv
  unfold inj_value
  generalize size_quantity_nat q = n
  induction n with
  | zero => exact list_forall2_nil
  | succ n ih => exact list_forall2_cons _ _ _ _ (memval_inject_frag _ _ q n hv) ih

theorem encode_val_inject :
    ∀ f v1 v2 chunk,
    Val.inject f v1 v2 →
    list_forall2 (memval_inject f) (encode_val chunk v1) (encode_val chunk v2) := by
  intro f v1 v2 chunk hv
  cases hv with
  | val_inject_undef v2 =>
      cases chunk
      case Many32 => cases v2 <;> exact inj_value_inject f _ _ Q32 (.val_inject_undef _)
      case Many64 => cases v2 <;> exact inj_value_inject f _ _ Q64 (.val_inject_undef _)
      all_goals
        show list_forall2 (memval_inject f) (List.replicate _ Undef) _
        exact repeat_Undef_inject_encode_val f _ v2
  | inject_ptr b₁ ofs₁ b₂ ofs₂ delta hm ho =>
      cases chunk <;> simp only [encode_val, Archi.ptr64, if_true]
      all_goals first
        | exact repeat_Undef_inject_self f _
        | exact inj_value_inject f _ _ _ (.inject_ptr b₁ ofs₁ b₂ ofs₂ delta hm ho)
  | _ =>
      cases chunk <;> simp only [encode_val]
      all_goals first
        | exact inj_bytes_inject f _
        | exact repeat_Undef_inject_self f _
        | exact inj_value_inject f _ _ _ (by constructor)

def memval_lessdef : memval → memval → Prop := memval_inject Values.inject_id

theorem memval_lessdef_refl :
    ∀ mv, memval_lessdef mv mv := by
  intro mv
  cases mv with
  | Undef => exact memval_inject_undef _
  | Byte b => exact memval_inject_byte b
  | Fragment v q n => exact memval_inject_frag v v q n ((Values.val_inject_id v v).2 (.lessdef_refl v))

/-! `memval_inject` and compositions -/

theorem memval_inject_compose :
    ∀ f f' v1 v2 v3,
    memval_inject f v1 v2 → memval_inject f' v2 v3 →
    memval_inject (Values.compose_meminj f f') v1 v3 := by
  intro f f' v1 v2 v3 h1 h2
  cases h1 with
  | memval_inject_byte n => cases h2; exact memval_inject_byte n
  | memval_inject_undef => exact memval_inject_undef _
  | memval_inject_frag v1 v2 q n hv =>
      cases h2 with
      | memval_inject_frag _ v3 _ _ hv' => exact memval_inject_frag _ _ q n (Values.val_inject_compose _ _ _ _ _ hv hv')

/-! # Breaking 64-bit memory accesses into two 32-bit accesses -/

theorem int_of_bytes_append :
    ∀ l2 l1,
    int_of_bytes (l1 ++ l2) =
      int_of_bytes l1 + int_of_bytes l2 * two_p ((l1.length : Int) * 8) := by
  intro l2 l1
  induction l1 with
  | nil => simp [int_of_bytes, two_p]
  | cons b l1 ih =>
      simp only [List.cons_append, int_of_bytes, ih, List.length_cons, two_p_nat8] at ih ⊢
      rw [Int.pow_succ]
      grind

theorem int_of_bytes_range :
    ∀ l, 0 ≤ int_of_bytes l ∧ int_of_bytes l < two_p ((l.length : Int) * 8) := by
  intro l
  rw [two_p_nat8]
  induction l with
  | nil => simp [int_of_bytes]
  | cons b l ih =>
      simp only [int_of_bytes, List.length_cons]
      have hb : Wrd.unsigned b < 256 := by
        have := BitVec.isLt b; simp only [Wrd.unsigned]; omega
      have hb0 : 0 ≤ Wrd.unsigned b := by simp [Wrd.unsigned]
      rw [Int.pow_succ]
      generalize (256 : Int) ^ l.length = P at ih ⊢
      constructor
      · have := ih.1; omega
      · have h1 : int_of_bytes l + 1 ≤ P := ih.2
        have h2 : (int_of_bytes l + 1) * 256 ≤ P * 256 := Int.mul_le_mul_of_nonneg_right h1 (by omega)
        rw [Int.add_mul] at h2
        omega

theorem length_proj_bytes :
    ∀ l b, proj_bytes l = some b → b.length = l.length := by
  intro l
  induction l with
  | nil => intro b h; simp [proj_bytes] at h; subst h; rfl
  | cons a l ih =>
      intro b h
      cases a with
      | Byte i =>
          simp only [proj_bytes] at h
          cases hp : proj_bytes l with
          | none => simp [hp] at h
          | some b' =>
              simp only [hp, Option.some.injEq] at h
              subst h
              simp [ih b' hp]
      | Undef => simp [proj_bytes] at h
      | Fragment _ _ _ => simp [proj_bytes] at h

theorem proj_bytes_append :
    ∀ l2 l1,
    proj_bytes (l1 ++ l2) =
    match proj_bytes l1, proj_bytes l2 with
    | some b1, some b2 => some (b1 ++ b2)
    | _, _ => none := by
  intro l2 l1
  induction l1 with
  | nil => simp only [List.nil_append, proj_bytes]; cases proj_bytes l2 <;> rfl
  | cons a l1 ih =>
      cases a with
      | Byte i =>
          simp only [List.cons_append, proj_bytes, ih]
          cases proj_bytes l1 <;> cases proj_bytes l2 <;> rfl
      | Undef => rfl
      | Fragment _ _ _ => rfl

theorem decode_val_int64 :
    ∀ (l1 l2 : List memval),
    l1.length = 4 → l2.length = 4 → Archi.ptr64 = false →
    Val.lessdef
      (decode_val .Mint64 (l1 ++ l2))
      (Values.Val.longofwords (decode_val .Mint32 (if Archi.big_endian then l1 else l2))
                       (decode_val .Mint32 (if Archi.big_endian then l2 else l1))) := by
  intro l1 l2 _ _ h
  -- Lean: vacuous on x86-64 (`Archi.ptr64 = true`); Rocq proves it for the 32-bit targets.
  exact absurd h (by decide)

theorem bytes_of_int_append :
    ∀ (n2 : Nat) (x2 : Int) (n1 : Nat) (x1 : Int),
    0 ≤ x1 ∧ x1 < two_p ((n1 : Int) * 8) →
    bytes_of_int (n1 + n2) (x1 + x2 * two_p ((n1 : Int) * 8)) =
    bytes_of_int n1 x1 ++ bytes_of_int n2 x2 := by
  intro n2 x2 n1
  induction n1 with
  | zero =>
      intro x1 hx
      simp only [two_p_nat8, Int.pow_zero] at hx
      have : x1 = 0 := by omega
      subst this
      simp [two_p, bytes_of_int]
  | succ n1 ih =>
      intro x1 hx
      rw [two_p_nat8] at hx ⊢
      rw [show n1 + 1 + n2 = (n1 + n2) + 1 by omega]
      simp only [bytes_of_int, zdiv256, List.cons_append]
      rw [Int.pow_succ] at hx ⊢
      have hP : (0 : Int) < (256 : Int) ^ n1 := Int.pow_pos (by omega)
      congr 1
      · apply BitVec.eq_of_toNat_eq
        apply Int.ofNat_inj.mp
        have e1 := unsigned_repr8 (x1 + x2 * ((256 : Int) ^ n1 * 256))
        have e2 := unsigned_repr8 x1
        simp only [Wrd.unsigned] at e1 e2
        rw [e1, e2, show x1 + x2 * ((256 : Int) ^ n1 * 256) = x1 + 256 * (x2 * (256 : Int) ^ n1) by
          grind, Int.add_mul_emod_self_left]
      · have hq : (x1 + x2 * ((256 : Int) ^ n1 * 256)) / 256 =
            x1 / 256 + x2 * two_p ((n1 : Int) * 8) := by
          rw [two_p_nat8, show x1 + x2 * ((256 : Int) ^ n1 * 256) =
            x1 + (x2 * (256 : Int) ^ n1) * 256 by grind, Int.add_mul_ediv_right _ _ (by omega)]
        rw [hq]
        apply ih
        rw [two_p_nat8]
        constructor
        · exact Int.ediv_nonneg hx.1 (by omega)
        · exact Int.ediv_lt_of_lt_mul (by omega) hx.2

-- Lean: the `Int.unsigned` of `Int64.loword`/`Int64.hiword` (no Rocq lemma states this form).
private theorem unsigned_loword (i : I64) :
    Wrd.unsigned (Int64.loword i) = Wrd.unsigned i % (2 : Int) ^ 32 := by
  simp only [Int64.loword, Wrd.unsigned, Wrd.repr, BitVec.toNat_ofInt]
  have := BitVec.isLt i
  simp
  omega

private theorem unsigned_hiword (i : I64) :
    Wrd.unsigned (Int64.hiword i) = Wrd.unsigned i / (2 : Int) ^ 32 := by
  simp only [Int64.hiword, Wrd.shru, Wrd.unsigned, Wrd.repr, BitVec.toNat_ofInt]
  have := BitVec.isLt i
  simp [Int.zwordsize, Wrd.zwordsize, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  omega

theorem bytes_of_int64 :
    ∀ i,
    bytes_of_int 8 (Wrd.unsigned i) =
    bytes_of_int 4 (Wrd.unsigned (Int64.loword i)) ++ bytes_of_int 4 (Wrd.unsigned (Int64.hiword i)) := by
  intro i
  rw [unsigned_loword, unsigned_hiword]
  have h := bytes_of_int_append 4 (Wrd.unsigned i / (2 : Int) ^ 32) 4 (Wrd.unsigned i % (2 : Int) ^ 32)
  rw [two_p_nat8] at h
  have e : (256 : Int) ^ 4 = (2 : Int) ^ 32 := by decide
  rw [e] at h
  rw [← h ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩]
  congr 1
  have := Int.mul_ediv_add_emod (Wrd.unsigned i) ((2 : Int) ^ 32)
  rw [Int.mul_comm] at this
  omega

theorem encode_val_int64 :
    ∀ v,
    Archi.ptr64 = false →
    encode_val .Mint64 v =
       encode_val .Mint32 (if Archi.big_endian then Values.Val.hiword v else Values.Val.loword v)
    ++ encode_val .Mint32 (if Archi.big_endian then Values.Val.loword v else Values.Val.hiword v) := by
  intro v h
  -- Lean: vacuous on x86-64 (`Archi.ptr64 = true`); Rocq proves it for the 32-bit targets.
  exact absurd h (by decide)

end CompCert.Memdata

/-! Lean-only helper (no Rocq counterpart), used by `backend/Deadcodeproof`. -/

namespace CompCert

open Memdata

-- Lean: kept public, used outside this file (backend/Deadcodeproof, three `rw` sites).
/-- Lean-only: `decode_encode_val_general` and `decode_encode_val_similar` at equal chunks. -/
theorem decodeVal_encodeVal (chunk : AST.memory_chunk) (v : Values.val) :
    decode_val chunk (encode_val chunk v) = Values.Val.load_result chunk v :=
  decode_encode_val_similar v chunk chunk _ rfl rfl (decode_encode_val_general v chunk chunk)

end CompCert
