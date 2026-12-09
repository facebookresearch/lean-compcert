import CompCert.lib.Integers
import CompCert.lib.Zbits
import Init.Data.Nat.Power2.Lemmas

/-!
# Lean-only lemmas about machine integers (the port's former `Lib/Integers*Proof` modules)

Lean-only (no Rocq counterpart in this form). These are the lemmas of the port's former modules
`Lib/IntegersProof`, `IntegersSubProof`, `IntegersWordsProof`, `IntegersShiftProof`,
`IntegersShrxProof`, `IntegersPower2Proof`, `IntegersMaskProof` and `IntegersLongShiftProof`,
gathered here unchanged when `lib/Integers.lean` became the mirror of `lib/Integers.v`. They are stated in the port's shapes (`BitVec` widths `I32`/`I64`, no `WORDSIZE`
instance, former camelCase names) and are used by the selection, constant-propagation, Cshmgen and
Asmgen proofs. Several restate a lemma of `Integers.v` (now in `lib/Integers.lean`):
`isPower2Correct`/`isPower2Range` (`is_power2_correct`/`is_power2_range`), `divsPow2`
(`divs_pow2`), `divuPow2` (`divu_pow2`), `moduAndPow2` (`modu_and`), `shrxShr32` (`shrx_shr`),
`lowordOfwords` (`Int64.lo_ofwords`), `agree64Repr`/`agree64OfInt` (`Ptrofs.agree64_repr`/
`agree64_of_int`, without the `Archi.ptr64 = true` hypothesis), `unsignedBitfieldExtractByShifts`,
`signedBitfieldExtractByShifts`, `bitfieldInsertAlternative` (`*_by_shifts`,
`bitfield_insert_alternative`); their uses move to the Rocq lemmas when the using files are
mirrored (waves B–D), and this file then disappears.
-/


/-! Arithmetic facts from CompCert's `Integers.v` used by Cminor generation. -/

namespace CompCert.Wrd

/-- CompCert's local `int_ltu_true` consequence used to validate shift counts. -/
theorem intLtuTrue (x : Int) (hx : 0 ≤ x ∧ x < zwordsize 32) :
    ltu (repr 32 x) (iwordsize 32) = true := by
  have hx32 : x < 32 := by simpa [zwordsize] using hx.2
  have hxmod : x < 4294967296 := by omega
  have hmax : max x 0 = x := Int.max_eq_left hx.1
  simp [ltu, unsigned, repr, iwordsize, zwordsize, BitVec.toNat_ofInt,
    Int.emod_eq_of_lt hx.1 hxmod, hmax, hx32]

private theorem zeroExt_eq_native (n : Wrd 32) (width : Int)
    (hwidth : 0 < width) (hbound : width ≤ 32) :
    zero_ext width n = (n.setWidth width.toNat).setWidth 32 := by
  have hnle : ¬ width ≤ 0 := by omega
  have hpowpos : 0 < (2 : Int) ^ width.toNat := by
    exact Int.pow_pos (n := 2) (m := width.toNat) (by decide)
  have hpownonneg : 0 ≤ (2 : Int) ^ width.toNat := Int.le_of_lt hpowpos
  apply BitVec.eq_of_toNat_eq
  simp only [zero_ext, if_neg hnle, repr, BitVec.toNat_ofInt, unsigned,
    BitVec.toNat_setWidth]
  simp only [zmod, Coqlib.two_power_nat]
  conv =>
    lhs
    rw [show (2 : Int) ^ width.toNat = ((2 : Nat) ^ width.toNat : Nat) by simp]
    rw [Int.fmod_eq_emod_of_nonneg _ (Int.natCast_nonneg _)]
    rw [← Int.natCast_emod]
    rw [← Int.natCast_emod]
  exact Int.toNat_natCast _

private theorem shiftAmounts (pos width : Int)
    (hpos : 0 ≤ pos) (hwidth : 0 < width) (hbound : pos + width ≤ 32) :
    (repr 32 pos).toNat = pos.toNat ∧
    (repr 32 (32 - pos - width)).toNat = 32 - pos.toNat - width.toNat ∧
    (repr 32 (32 - width)).toNat = 32 - width.toNat := by
  have hposlt : pos < 4294967296 := by omega
  have ha0 : 0 ≤ 32 - pos - width := by omega
  have halt : 32 - pos - width < 4294967296 := by omega
  have hb0 : 0 ≤ 32 - width := by omega
  have hblt : 32 - width < 4294967296 := by omega
  constructor
  · simp [repr, BitVec.toNat_ofInt, Int.emod_eq_of_lt hpos hposlt]
  constructor
  · simp [repr, BitVec.toNat_ofInt, Int.emod_eq_of_lt ha0 halt]
    omega
  · simp [repr, BitVec.toNat_ofInt, Int.emod_eq_of_lt hb0 hblt]
    omega

/-- `Int.unsigned_bitfield_extract_by_shifts` specialized to 32-bit words. -/
theorem unsignedBitfieldExtractByShifts (pos width : Int) (n : Wrd 32)
    (hpos : 0 ≤ pos) (hwidth : 0 < width) (hbound : pos + width ≤ zwordsize 32) :
    unsigned_bitfield_extract pos width n =
      shru (shl n (repr 32 (zwordsize 32 - pos - width)))
        (repr 32 (zwordsize 32 - width)) := by
  have hbound' : pos + width ≤ 32 := by simpa [zwordsize] using hbound
  obtain ⟨hp, ha, hb⟩ := shiftAmounts pos width hpos hwidth hbound'
  have ha' : (repr 32 (zwordsize 32 - pos - width)).toNat =
      32 - pos.toNat - width.toNat := by simpa [zwordsize] using ha
  have hb' : (repr 32 (zwordsize 32 - width)).toNat =
      32 - width.toNat := by simpa [zwordsize] using hb
  unfold unsigned_bitfield_extract
  rw [zeroExt_eq_native _ width hwidth (by omega)]
  unfold shru shl
  simp only [hp, ha', hb']
  have hpLt : pos.toNat < 32 := by omega
  have haLt : 32 - pos.toNat - width.toNat < 32 := by omega
  have hbLt : 32 - width.toNat < 32 := by omega
  simp only [if_neg (Nat.not_le_of_lt hpLt), if_neg (Nat.not_le_of_lt haLt),
    if_neg (Nat.not_le_of_lt hbLt)]
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp only [BitVec.getElem_setWidth, BitVec.getElem_ushiftRight]
  rw [BitVec.getLsbD_shiftLeft]
  by_cases hik : i < width.toNat
  · have hpi : pos.toNat + i < 32 := by omega
    have hbi : 32 - width.toNat + i < 32 := by omega
    have hidx : 32 - width.toNat + i - (32 - pos.toNat - width.toNat) =
        pos.toNat + i := by omega
    have hnot : ¬ 32 - width.toNat + i < 32 - pos.toNat - width.toNat := by omega
    simp [hik, hpi, hbi]
    simp [hnot, hidx, hpi]
  · have hbi : ¬ 32 - width.toNat + i < 32 := by omega
    simp [hik, hbi]

private theorem signExt_eq_bmod (n : Wrd 32) (width : Int)
    (hwidth : 0 < width) :
    sign_ext width n =
      repr 32 (Int.bmod (unsigned n) ((2 : Nat) ^ width.toNat)) := by
  have hnle : ¬ width ≤ 0 := by omega
  have hkne : width.toNat ≠ 0 := by omega
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hkne
  have hpnonneg : 0 ≤ (2 : Int) ^ width.toNat :=
    Int.pow_nonneg (n := 2) (m := width.toNat) (by decide)
  have hf : (unsigned n).fmod ((2 : Int) ^ width.toNat) =
      unsigned n % ((2 : Int) ^ width.toNat) :=
    Int.fmod_eq_emod_of_nonneg _ hpnonneg
  simp only [sign_ext, if_neg hnle, repr]
  change BitVec.ofInt 32
      (if (unsigned n).fmod ((2 : Int) ^ width.toNat) ≥
          zdiv ((2 : Int) ^ width.toNat) 2 then
        (unsigned n).fmod ((2 : Int) ^ width.toNat) -
          ((2 : Int) ^ width.toNat)
      else (unsigned n).fmod ((2 : Int) ^ width.toNat)) = _
  rw [hf]
  have hpowcast : (2 : Int) ^ width.toNat =
      (((2 : Nat) ^ width.toNat : Nat) : Int) := by simp
  rw [hpowcast]
  simp only [hk, zdiv, Int.bmod_def, Nat.pow_succ,
    Int.natCast_mul, Int.natCast_pow]
  rw [Int.fdiv_eq_ediv_of_nonneg _ (by decide)]
  split <;> split <;> congr 1 <;> omega

private theorem signExt_eq_native (n : Wrd 32) (width : Int)
    (hwidth : 0 < width) :
    sign_ext width n = (n.setWidth width.toNat).signExtend 32 := by
  rw [signExt_eq_bmod n width hwidth]
  change BitVec.ofInt 32
      (Int.bmod (↑n.toNat) ((2 : Nat) ^ width.toNat)) =
    BitVec.ofInt 32 (n.setWidth width.toNat).toInt
  rw [BitVec.toInt_setWidth]

/-- `Int.signed_bitfield_extract_by_shifts` specialized to 32-bit words. -/
theorem signedBitfieldExtractByShifts (pos width : Int) (n : Wrd 32)
    (hpos : 0 ≤ pos) (hwidth : 0 < width) (hbound : pos + width ≤ zwordsize 32) :
    signed_bitfield_extract pos width n =
      shr (shl n (repr 32 (zwordsize 32 - pos - width)))
        (repr 32 (zwordsize 32 - width)) := by
  have hbound' : pos + width ≤ 32 := by simpa [zwordsize] using hbound
  obtain ⟨hp, ha, hb⟩ := shiftAmounts pos width hpos hwidth hbound'
  have ha' : (repr 32 (zwordsize 32 - pos - width)).toNat =
      32 - pos.toNat - width.toNat := by simpa [zwordsize] using ha
  have hb' : (repr 32 (zwordsize 32 - width)).toNat =
      32 - width.toNat := by simpa [zwordsize] using hb
  unfold signed_bitfield_extract
  rw [signExt_eq_native _ width hwidth]
  unfold shru shr shl
  simp only [hp, ha', hb']
  have hpLt : pos.toNat < 32 := by omega
  have haLt : 32 - pos.toNat - width.toNat < 32 := by omega
  have hbLt : 32 - width.toNat < 32 := by omega
  simp only [if_neg (Nat.not_le_of_lt hpLt), if_neg (Nat.not_le_of_lt haLt),
    if_neg (Nat.not_le_of_lt hbLt)]
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp only [BitVec.getElem_signExtend, BitVec.getElem_setWidth,
    BitVec.getElem_sshiftRight]
  by_cases hik : i < width.toNat
  · have hpi : pos.toNat + i < 32 := by omega
    have hbi : 32 - width.toNat + i < 32 := by omega
    have hidx : 32 - width.toNat + i - (32 - pos.toNat - width.toNat) =
        pos.toNat + i := by omega
    have hnot : ¬ 32 - width.toNat + i < 32 - pos.toNat - width.toNat := by omega
    simp [hik, hpi, hbi, hnot, hidx]
  · have hbi : ¬ 32 - width.toNat + i < 32 := by omega
    have hkpos : 0 < width.toNat := by omega
    simp only [hik, ↓reduceDIte, hbi]
    rw [BitVec.msb_eq_getLsbD_last (BitVec.setWidth width.toNat (n >>> pos.toNat)),
      BitVec.msb_eq_getLsbD_last (n <<< (32 - pos.toNat - width.toNat))]
    rw [BitVec.getLsbD_setWidth]
    have hlastk : width.toNat - 1 < width.toNat := by omega
    simp only [hlastk, decide_true, Bool.true_and]
    have hsrclt : width.toNat - 1 < 32 := by omega
    rw [BitVec.getLsbD_eq_getElem hsrclt, BitVec.getElem_ushiftRight]
    rw [BitVec.getLsbD_shiftLeft]
    have hlast : 32 - 1 < 32 := by omega
    have hshift : ¬ 32 - 1 < 32 - pos.toNat - width.toNat := by omega
    have hidx : 32 - 1 - (32 - pos.toNat - width.toNat) =
        pos.toNat + width.toNat - 1 := by omega
    have hsrc : pos.toNat + (width.toNat - 1) < 32 := by omega
    simp [hlast, hshift, hidx, hsrc]
    congr 1
    omega

theorem andMaskEqZeroExt (n : I32) (width : Int)
    (hwidth : 0 < width) (hbound : width ≤ 32) :
    and n (repr 32 ((2 : Int) ^ width.toNat - 1)) = zero_ext width n := by
  let k := width.toNat
  have hkpos : 0 < k := by simp only [k]; omega
  have hk : k ≤ 32 := by simp only [k]; omega
  have hp_le : (2 : Nat) ^ k ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) hk
  have hp_pos : 0 < (2 : Nat) ^ k := Nat.two_pow_pos k
  have hmask_lt : (2 : Nat) ^ k - 1 < 2 ^ 32 := by omega
  have hcast : (2 : Int) ^ k - 1 = (((2 : Nat) ^ k - 1 : Nat) : Int) := by
    symm
    simpa using (Int.natCast_sub (m := (2 : Nat) ^ k) (n := 1) (by omega))
  have hmask : (repr 32 ((2 : Int) ^ k - 1)).toNat = (2 : Nat) ^ k - 1 := by
    rw [hcast]
    simp [repr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmask_lt]
  have hrem_lt : n.toNat % (2 : Nat) ^ k < 2 ^ 32 := by
    have hr := Nat.mod_lt n.toNat hp_pos
    omega
  have hzero : (zero_ext width n).toNat = n.toNat % (2 : Nat) ^ k := by
    simp only [k] at hrem_lt ⊢
    have hnle : ¬ width ≤ 0 := by omega
    rw [zero_ext, if_neg hnle]
    simp only [unsigned, Coqlib.two_power_nat, zmod]
    rw [Int.fmod_eq_emod_of_nonneg _ (Int.pow_nonneg (by decide))]
    have hpowcast : (2 : Int) ^ width.toNat = ((2 : Nat) ^ width.toNat : Nat) := by simp
    rw [hpowcast, ← Int.natCast_emod]
    simp only [repr, BitVec.ofInt_natCast, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hrem_lt]
  change and n (repr 32 ((2 : Int) ^ k - 1)) = zero_ext width n
  apply BitVec.eq_of_toNat_eq
  simp only [and, BitVec.toNat_and]
  rw [hmask, hzero, Nat.and_two_pow_sub_one_eq_mod]

/-- CompCert's `Int.bitfield_insert_alternative`. -/
theorem bitfieldInsertAlternative (pos width : Int) (c n : I32)
    (hpos : 0 ≤ pos) (hwidth : 0 < width)
    (hbound : pos + width ≤ zwordsize 32) :
    bitfield_insert pos width c n =
      or (and (shl n (repr 32 pos))
          (shl (repr 32 (Coqlib.two_power_nat width.toNat - 1)) (repr 32 pos)))
        (and c (not (shl (repr 32 (Coqlib.two_power_nat width.toNat - 1)) (repr 32 pos)))) := by
  unfold bitfield_insert
  have hbound' : pos + width ≤ 32 := by simpa [zwordsize] using hbound
  have hw : width ≤ 32 := by omega
  rw [← andMaskEqZeroExt n width hwidth hw]
  congr 1
  unfold and shl
  have hposlt : pos < 4294967296 := by omega
  have hp : (repr 32 pos).toNat = pos.toNat := by
    simp [repr, BitVec.toNat_ofInt, Int.emod_eq_of_lt hpos hposlt]
  have hplt : pos.toNat < 32 := by omega
  simp only [Coqlib.two_power_nat, Coqlib.two_p, if_neg (show ¬ width < 0 by omega), hp,
    if_neg (Nat.not_le_of_lt hplt), BitVec.shiftLeft_and_distrib]

end CompCert.Wrd

namespace CompCert.Ptrofs

/-- CompCert's `Ptrofs.agree64`.  On the fixed AArch64 target both words have
the same width, but retaining the relation keeps translated proofs readable. -/
def Agree64 (a : Ptrofs) (b : I64) : Prop :=
  unsigned a = Wrd.unsigned b

theorem agree64Repr (i : Int) : Agree64 (repr i) (Wrd.repr 64 i) := by
  rfl

theorem agree64ToInt (a : Ptrofs) : Agree64 a (to_int64 a) := by
  simp [Agree64, to_int64, unsigned, Wrd.unsigned, Wrd.repr]

theorem agree64OfInt (b : I64) : Agree64 (of_int64 b) b := by
  simp [Agree64, of_int64, unsigned, Wrd.unsigned, Wrd.repr]

theorem Agree64.eq {a : Ptrofs} {b : I64} (h : Agree64 a b) : a = b := by
  apply BitVec.eq_of_toNat_eq
  exact Int.ofNat_inj.mp h

theorem Agree64.add {a₁ a₂ : Ptrofs} {b₁ b₂ : I64}
    (h₁ : Agree64 a₁ b₁) (h₂ : Agree64 a₂ b₂) :
    Agree64 (Ptrofs.add a₁ a₂) (Wrd.add b₁ b₂) := by
  rw [h₁.eq, h₂.eq]
  rfl

theorem Agree64.sub {a₁ a₂ : Ptrofs} {b₁ b₂ : I64}
    (h₁ : Agree64 a₁ b₁) (h₂ : Agree64 a₂ b₂) :
    Agree64 (Ptrofs.sub a₁ a₂) (Wrd.sub b₁ b₂) := by
  rw [h₁.eq, h₂.eq]
  rfl

theorem Agree64.mul {a₁ a₂ : Ptrofs} {b₁ b₂ : I64}
    (h₁ : Agree64 a₁ b₁) (h₂ : Agree64 a₂ b₂) :
    Agree64 (Ptrofs.mul a₁ a₂) (Wrd.mul b₁ b₂) := by
  rw [h₁.eq, h₂.eq]
  rfl

theorem Agree64.divs {a₁ a₂ : Ptrofs} {b₁ b₂ : I64}
    (h₁ : Agree64 a₁ b₁) (h₂ : Agree64 a₂ b₂) :
    Agree64 (Wrd.divs a₁ a₂) (Wrd.divs b₁ b₂) := by
  rw [h₁.eq, h₂.eq]
  rfl

end CompCert.Ptrofs

namespace CompCert.Wrd

/-- Narrowing a 64-bit shift count known to be below 64 preserves its bound. -/
theorem lowordLtuWordsizeOfLtu {n : I64}
    (h : ltu n (repr 64 64) = true) :
    ltu (Int64.loword n) (repr 32 64) = true := by
  simp [ltu, Int64.loword, unsigned, repr, BitVec.toNat_ofInt] at h ⊢
  omega

/-- Narrowing a 64-bit word below 64 preserves its unsigned value. -/
theorem unsignedLowordOfLtu {n : I64}
    (h : ltu n (repr 64 64) = true) :
    unsigned (Int64.loword n) = unsigned n := by
  simp [ltu, Int64.loword, unsigned, repr, BitVec.toNat_ofInt] at h ⊢
  omega

/-- Zero-extension of a 32-bit unsigned value to 64 bits preserves it. -/
theorem unsignedRepr64Unsigned (n : I32) :
    unsigned (repr 64 (unsigned n)) = unsigned n := by
  have hnonneg : 0 ≤ (n.toNat : Int) := Int.natCast_nonneg _
  have hlt : (n.toNat : Int) < 18446744073709551616 := by
    have hn := n.isLt
    omega
  simp [unsigned, repr, BitVec.toNat_ofInt,
    Int.emod_eq_of_lt hnonneg hlt]

end CompCert.Wrd

/-! Modular subtraction facts for CompCert machine integers. -/

namespace CompCert.Wrd

/-- Unsigned interpretation of subtraction by a represented in-range integer. -/
theorem unsignedSubRepr {w : Nat} (n : Wrd w) (key : Int)
    (hkey0 : 0 ≤ key) (hkeylt : key < modulus w) :
    unsigned (sub n (repr w key)) = zmod (unsigned n - key) (modulus w) := by
  have hkeylt' : key < (2 : Int) ^ w := by
    simpa [modulus, Coqlib.two_power_nat] using hkeylt
  have hkeymod : key % (↑((2 : Nat) ^ w) : Int) = key := by
    rw [show (↑((2 : Nat) ^ w) : Int) = (2 : Int) ^ w by simp]
    exact Int.emod_eq_of_lt hkey0 hkeylt'
  unfold unsigned sub repr zmod modulus Coqlib.two_power_nat
  simp only [BitVec.toNat_sub, BitVec.toNat_ofInt]
  rw [hkeymod]
  rw [Int.fmod_eq_emod_of_nonneg _ (Int.pow_nonneg (by decide))]
  rw [show (2 : Int) ^ w = ((2 : Nat) ^ w : Nat) by simp]
  rw [Int.natCast_emod]
  have hkeyNat : (key.toNat : Int) = key := Int.toNat_of_nonneg hkey0
  have hpowcast : (↑((2 : Nat) ^ w) : Int) = (2 : Int) ^ w := by simp
  have hkeyNatLe : key.toNat ≤ 2 ^ w := by
    have hlt : (key.toNat : Int) < (↑((2 : Nat) ^ w) : Int) := by
      rw [hkeyNat, hpowcast]
      exact hkeylt'
    exact Nat.le_of_lt (by exact_mod_cast hlt)
  have hnumeq :
      (↑(2 ^ w - key.toNat + n.toNat) : Int) =
        (↑((2 : Nat) ^ w) : Int) + ((↑n.toNat : Int) - key) := by
    rw [Int.natCast_add, Int.natCast_sub hkeyNatLe, hkeyNat]
    omega
  rw [hnumeq, Int.add_emod, Int.emod_self]
  simp

end CompCert.Wrd

/-! Word-composition identities used by Selection. -/

namespace CompCert.Wrd

private theorem lowRepr (lo : I32) :
    BitVec.ofNat 32 (lo.toNat % 18446744073709551616) = lo := by
  apply BitVec.eq_of_toNat_eq
  simp
  have := lo.isLt
  omega

private theorem highZero (hi : I32) :
    BitVec.ofNat 32 (((hi.toNat % 18446744073709551616) <<< 32) %
      18446744073709551616) = 0 := by
  apply BitVec.eq_of_toNat_eq
  simp [Nat.shiftLeft_eq]

theorem lowordOfwords (hi lo : I32) : Int64.loword (Int64.ofwords hi lo) = lo := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi32
  simp [Int64.loword, Int64.ofwords, or, shl, repr, unsigned, Wrd.zwordsize, hi32, lowRepr lo, highZero hi]

end CompCert.Wrd

/-! Kernel-checked 32-bit shift identities corresponding to CompCert's
`Int.shr_shl` and `Int.shr_sign_ext`. -/

namespace CompCert.Wrd

private theorem signExtEqBmod32 (x : I32) (bits : Int)
    (hbits : 0 < bits) :
    sign_ext bits x = repr 32 (Int.bmod (unsigned x) ((2 : Nat) ^ bits.toNat)) := by
  have hnle : ¬ bits ≤ 0 := by omega
  have hkne : bits.toNat ≠ 0 := by omega
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hkne
  have hpnonneg : 0 ≤ (2 : Int) ^ bits.toNat :=
    Int.pow_nonneg (n := 2) (m := bits.toNat) (by decide)
  have hf : (unsigned x).fmod ((2 : Int) ^ bits.toNat) =
      unsigned x % ((2 : Int) ^ bits.toNat) :=
    Int.fmod_eq_emod_of_nonneg _ hpnonneg
  simp only [sign_ext, if_neg hnle, repr]
  change BitVec.ofInt 32
      (if (unsigned x).fmod ((2 : Int) ^ bits.toNat) ≥
          zdiv ((2 : Int) ^ bits.toNat) 2 then
        (unsigned x).fmod ((2 : Int) ^ bits.toNat) -
          ((2 : Int) ^ bits.toNat)
      else (unsigned x).fmod ((2 : Int) ^ bits.toNat)) =
    BitVec.ofInt 32 (Int.bmod (unsigned x) ((2 : Nat) ^ bits.toNat))
  rw [hf]
  have hpowcast : (2 : Int) ^ bits.toNat =
      (((2 : Nat) ^ bits.toNat : Nat) : Int) := by simp
  rw [hpowcast]
  simp only [hk, zdiv, Int.bmod_def, Nat.pow_succ,
    Int.natCast_mul, Int.natCast_pow]
  rw [Int.fdiv_eq_ediv_of_nonneg _ (by decide)]
  split <;> split <;> congr 1 <;> omega

/-- CompCert's 32-bit sign extension agrees with Lean's native bit-vector
sign extension.  This public form is also useful to prove abstract-domain
bitwise bounds. -/
theorem signExtEqNative32 (x : I32) (bits : Int)
    (hbits : 0 < bits) :
    sign_ext bits x = (x.setWidth bits.toNat).signExtend 32 := by
  rw [signExtEqBmod32 x bits hbits]
  change BitVec.ofInt 32
      (Int.bmod (↑x.toNat) ((2 : Nat) ^ bits.toNat)) =
    BitVec.ofInt 32 (x.setWidth bits.toNat).toInt
  rw [BitVec.toInt_setWidth]

theorem shrShlLt32 (x a n : I32)
    (ha : a.toNat < 32) (hn : n.toNat < 32) (hlt : n.toNat < a.toNat) :
    shr (shl x a) n =
      shl (sign_ext (32 - unsigned a) x) (a - n) := by
  have hsub : (a - n).toNat = a.toNat - n.toNat := by
    apply BitVec.toNat_sub_of_le
    simp [BitVec.le_def]
    omega
  have hwidth : (32 - unsigned a).toNat = 32 - a.toNat := by
    simp [unsigned]
  have hwidthPos : 0 < (32 - unsigned a : Int) := by
    simp [unsigned]
    omega
  rw [signExtEqNative32 x _ hwidthPos]
  unfold shr shl
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), hsub]
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp only [BitVec.getElem_sshiftRight, BitVec.getElem_shiftLeft,
    BitVec.getElem_signExtend, hwidth]
  by_cases hiShift : i < a.toNat - n.toNat
  · have hin : i + n.toNat < a.toNat := by omega
    have hsum : i + n.toNat < 32 := by omega
    have hsum' : n.toNat + i < 32 := by omega
    have hin' : n.toNat + i < a.toNat := by omega
    simp [hiShift, hin, hsum, hsum', hin']
  · have hin : ¬ i + n.toNat < a.toNat := by omega
    by_cases hsum : i + n.toNat < 32
    · have hidx : i - (a.toNat - n.toNat) = i + n.toNat - a.toNat := by omega
      have hidxLt : i - (a.toNat - n.toNat) < 32 - a.toNat := by omega
      have hsum' : n.toNat + i < 32 := by omega
      have hin' : ¬ n.toNat + i < a.toNat := by omega
      simp [hiShift, hin, hsum, hsum', hin', hidx, hidxLt]
      rw [if_pos (by omega)]
      rw [BitVec.getLsbD_eq_getElem (by omega)]
      congr 1
      omega
    · have hidxGe : ¬ i - (a.toNat - n.toNat) < 32 - a.toNat := by omega
      have hsum' : ¬ n.toNat + i < 32 := by omega
      have hmsbShift : (x <<< a.toNat).msb = x.getLsbD (31 - a.toNat) := by
        rw [BitVec.msb_shiftLeft, BitVec.getMsbD_eq_getElem]
        rw [← BitVec.getLsbD_eq_getElem]
        congr 1
      have hmsbSet : (x.setWidth (32 - a.toNat)).msb =
          x.getLsbD (31 - a.toNat) := by
        rw [BitVec.msb_setWidth]
        simp [show 0 < 32 - a.toNat by omega]
        congr 1
        omega
      simp [hiShift, hin, hsum, hsum', hidxGe, BitVec.msb_shiftLeft,
        BitVec.msb_setWidth, BitVec.getMsbD, hmsbShift, hmsbSet]
      have hau : unsigned a < 32 := by
        simp [unsigned]
        exact_mod_cast ha
      simp [hau, hwidth]
      congr 1
      omega

theorem shrShlGe32 (x a n : I32)
    (ha : a.toNat < 32) (hn : n.toNat < 32) (hge : a.toNat ≤ n.toNat) :
    shr (shl x a) n =
      sign_ext (32 - unsigned n) (shr x (n - a)) := by
  have hsub : (n - a).toNat = n.toNat - a.toNat := by
    apply BitVec.toNat_sub_of_le
    simp [BitVec.le_def]
    omega
  have hwidth : (32 - unsigned n).toNat = 32 - n.toNat := by
    simp [unsigned]
  have hwidthPos : 0 < (32 - unsigned n : Int) := by
    simp [unsigned]
    omega
  rw [signExtEqNative32 _ _ hwidthPos]
  unfold shr shl
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), hsub]
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp only [BitVec.getElem_sshiftRight, BitVec.getElem_shiftLeft,
    BitVec.getElem_signExtend, hwidth]
  by_cases hsum : n.toNat + i < 32
  · have hiWidth : i < 32 - n.toNat := by omega
    have hsrc : n.toNat + i - a.toNat = n.toNat - a.toNat + i := by omega
    have hsrcLt : n.toNat - a.toNat + i < 32 := by omega
    have hnot : ¬ n.toNat + i < a.toNat := by omega
    simp [hsum, hiWidth, hsrc, hsrcLt, hnot]
    rw [BitVec.getLsbD_sshiftRight]
    simp [hi, hsrcLt]
  · have hiWidth : ¬ i < 32 - n.toNat := by omega
    have hmsbShift : (x <<< a.toNat).msb = x.getLsbD (31 - a.toNat) := by
      rw [BitVec.msb_shiftLeft, BitVec.getMsbD_eq_getElem]
      rw [← BitVec.getLsbD_eq_getElem]
      congr 1
    have hmsbShr : ((x.sshiftRight (n.toNat - a.toNat)).setWidth
          (32 - n.toNat)).msb =
        x.getLsbD (31 - a.toNat) := by
      rw [BitVec.msb_setWidth]
      simp [show 0 < 32 - n.toNat by omega]
      rw [BitVec.getLsbD_sshiftRight]
      have hklt : 32 - n.toNat - 1 < 32 := by omega
      have hknot : ¬ 32 ≤ 32 - n.toNat - 1 := by omega
      have hsrcLt : n.toNat - a.toNat + (32 - n.toNat - 1) < 32 := by omega
      have hidx : n.toNat - a.toNat + (32 - n.toNat - 1) = 31 - a.toNat := by omega
      have hidxLt : 31 - a.toNat < 32 := by omega
      simp [hklt, hknot, hsrcLt, hidx, hidxLt]
    simp [hsum, hiWidth, hmsbShift]
    rw [hwidth]
    exact hmsbShr.symm

theorem shrSignExt32 (x n : I32) (bits : Int)
    (hn : n.toNat < 32) (hpos : 0 < bits - unsigned n)
    (hbound : bits < 32) :
    shr (sign_ext bits x) n =
      sign_ext (bits - unsigned n) (shr x n) := by
  have hbitsPos : 0 < bits := by
    simp [unsigned] at hpos
    omega
  have hbitsNat : bits.toNat < 32 := by omega
  have hnewNat : (bits - unsigned n).toNat = bits.toNat - n.toNat := by
    simp [unsigned]
  rw [signExtEqNative32 x bits hbitsPos,
    signExtEqNative32 (shr x n) (bits - unsigned n) hpos]
  unfold shr
  simp only [if_neg (by omega : ¬ 32 ≤ n.toNat)]
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp only [BitVec.getElem_sshiftRight, BitVec.getElem_signExtend,
    BitVec.getElem_setWidth, hnewNat]
  have hbaseSign : (x.setWidth bits.toNat).msb =
      x.getLsbD (bits.toNat - 1) := by
    rw [BitVec.msb_setWidth]
    simp [show 0 < bits.toNat by omega]
  have hshiftSign : ((x.sshiftRight n.toNat).setWidth
        (bits.toNat - n.toNat)).msb = x.getLsbD (bits.toNat - 1) := by
    rw [BitVec.msb_setWidth]
    simp [show 0 < bits.toNat - n.toNat by
      simp [unsigned] at hpos
      omega]
    rw [BitVec.getLsbD_sshiftRight]
    have hk : n.toNat + (bits.toNat - n.toNat - 1) = bits.toNat - 1 := by omega
    have hkBound : bits.toNat - n.toNat - 1 < 32 := by omega
    have hsrcBound : bits.toNat - 1 < 32 := by omega
    simp [hk, hkBound, hsrcBound]
  by_cases hiNew : i < bits.toNat - n.toNat
  · have hsumBits : n.toNat + i < bits.toNat := by omega
    have hsumWord : n.toNat + i < 32 := by omega
    simp [hiNew, hsumBits, hsumWord]
    rw [BitVec.getLsbD_sshiftRight]
    simp [hi, hsumWord]
  · have hsumBits : ¬ n.toNat + i < bits.toNat := by omega
    by_cases hsumWord : n.toNat + i < 32
    · simp [hiNew, hsumBits, hsumWord, hbaseSign]
      rw [hnewNat]
      exact hshiftSign.symm
    · have houterSign : ((x.setWidth bits.toNat).signExtend 32).msb =
          x.getLsbD (bits.toNat - 1) := by
        rw [BitVec.msb_signExtend]
        have hnot : ¬ 32 ≤ bits.toNat := by omega
        simp [hnot, hbaseSign]
      simp [hiNew, hsumWord, houterSign]
      rw [hnewNat]
      exact hshiftSign.symm

end CompCert.Wrd

/-! Arithmetic identities for CompCert's rounding signed right shift. -/

namespace CompCert.Wrd

private theorem tdivEqAdjustedEdiv (a d : Int) (ha : a < 0) (hd : 0 < d) :
    a.tdiv d = (a + d - 1) / d := by
  rw [Int.tdiv_eq_ediv]
  simp only [show ¬ 0 ≤ a by omega, false_or]
  rw [Int.sign_eq_one_iff_pos.mpr hd]
  by_cases hdiv : d ∣ a
  · rw [if_pos hdiv]
    obtain ⟨q, rfl⟩ := hdiv
    have hd0 : d ≠ 0 := by omega
    rw [show d * q + d - 1 = d * q + (d - 1) by omega]
    rw [Int.add_ediv_of_dvd_left (by exact ⟨q, by simp⟩)]
    rw [Int.mul_ediv_cancel_left q hd0]
    have hz : (d - 1) / d = 0 :=
      Int.ediv_eq_zero_of_lt (by omega) (by omega)
    rw [hz]
  · rw [if_neg hdiv]
    let q := a / d
    let r := a % d
    have hr0 : 0 < r :=
      (Int.emod_pos_of_not_dvd hdiv).resolve_left (by omega)
    have hrlt : r < d := Int.emod_lt_of_pos a hd
    have haeq : q * d + r = a := by
      dsimp [q, r]
      exact Int.ediv_mul_add_emod a d
    have hd0 : d ≠ 0 := by omega
    have heq : a + d - 1 = d * (q + 1) + (r - 1) := by
      rw [← haeq]
      simp [Int.mul_add, Int.mul_comm]
      omega
    rw [heq, Int.add_ediv_of_dvd_left (by exact ⟨q + 1, by simp⟩)]
    rw [Int.mul_ediv_cancel_left (q + 1) hd0]
    have hz : (r - 1) / d = 0 :=
      Int.ediv_eq_zero_of_lt (by omega) (by omega)
    rw [hz]
    simp [q]

private theorem powWord32ToInt (k : Nat) (hk : k < 31) :
    (BitVec.ofNat 32 (2 ^ k)).toInt = (2 ^ k : Nat) := by
  change (BitVec.ofInt 32 (2 ^ k : Int)).toInt = (2 ^ k : Nat)
  rw [BitVec.toInt_ofInt]
  apply Int.bmod_eq_of_le
  · have hp0 : (0 : Int) ≤ (2 : Int) ^ k := Int.pow_nonneg (by decide)
    omega
  · have hp : (2 : Nat) ^ k < 2 ^ 31 :=
      Nat.pow_lt_pow_right (by decide) hk
    have hhalf : (((2 ^ 32 : Nat) : Int) + 1) / 2 = 2147483648 := by decide
    rw [hhalf]
    have hp' : ((2 ^ k : Nat) : Int) < ((2 ^ 31 : Nat) : Int) :=
      Int.ofNat_lt.mpr hp
    have hpow : ((2 ^ 31 : Nat) : Int) = 2147483648 := by decide
    rwa [hpow] at hp'

theorem shrxShr32 (x n : I32)
    (h : ltu n (repr 32 31) = true) :
    shrx x n = shr
      (if lt x (0#32) then x + (shl (1 : I32) n - 1) else x) n := by
  simp only [ltu, repr, unsigned, BitVec.toNat_ofInt] at h
  have hnI : (n.toNat : Int) < 31 := by simpa using h
  have hn : n.toNat < 31 := by exact_mod_cast hnI
  have hone : ((1 : BitVec 32) <<< n.toNat) =
      BitVec.ofNat 32 (2 ^ n.toNat) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  have hd := powWord32ToInt n.toNat hn
  unfold shrx divs shl one shr lt
  simp only [if_neg (by omega : ¬ n.toNat ≥ 32), hone, signed]
  unfold repr zquot
  rw [BitVec.sshiftRight_eq]
  congr 1
  rw [hd, Int.shiftRight_eq_div_pow]
  change x.toInt.tdiv ((2 ^ n.toNat : Nat) : Int) = _
  by_cases hx : x.toInt < 0
  · rw [if_pos (by exact decide_eq_true (by simpa using hx))]
    have hdm1 : (BitVec.ofNat 32 (2 ^ n.toNat) - 1).toInt =
        ((2 ^ n.toNat : Nat) : Int) - 1 := by
      have honeInt : (1 : I32).toInt = 1 := by decide
      rw [BitVec.toInt_sub, hd, honeInt]
      change Int.bmod (((2 ^ n.toNat : Nat) : Int) - 1) (2 ^ 32) =
        ((2 ^ n.toNat : Nat) : Int) - 1
      apply Int.bmod_eq_of_le
      · have hp0 : 0 < ((2 ^ n.toNat : Nat) : Int) := by
          exact_mod_cast Nat.two_pow_pos n.toNat
        have hmod : ((2 ^ 32 : Nat) : Int) = 4294967296 := by decide
        rw [hmod]
        omega
      · have hp := Nat.pow_lt_pow_right (show 1 < 2 by decide) hn
        have hpow : ((2 ^ 31 : Nat) : Int) = 2147483648 := by decide
        have hp' : ((2 ^ n.toNat : Nat) : Int) < ((2 ^ 31 : Nat) : Int) :=
          Int.ofNat_lt.mpr hp
        rw [hpow] at hp'
        omega
    have hadj : (x + (BitVec.ofNat 32 (2 ^ n.toNat) - 1)).toInt =
        x.toInt + ((2 ^ n.toNat : Nat) : Int) - 1 := by
      rw [BitVec.toInt_add, hdm1]
      rw [show x.toInt + (((2 ^ n.toNat : Nat) : Int) - 1) =
          x.toInt + ((2 ^ n.toNat : Nat) : Int) - 1 by omega]
      change Int.bmod
          (x.toInt + ((2 ^ n.toNat : Nat) : Int) - 1) (2 ^ 32) =
        x.toInt + ((2 ^ n.toNat : Nat) : Int) - 1
      apply Int.bmod_eq_of_le
      · have hxlo := BitVec.le_toInt x
        have hp0 : 0 < ((2 ^ n.toNat : Nat) : Int) := by
          exact_mod_cast Nat.two_pow_pos n.toNat
        have hmod : ((2 ^ 32 : Nat) : Int) = 4294967296 := by decide
        rw [hmod]
        omega
      · have hp := Nat.pow_lt_pow_right (show 1 < 2 by decide) hn
        have hp' : ((2 ^ n.toNat : Nat) : Int) < ((2 ^ 31 : Nat) : Int) :=
          Int.ofNat_lt.mpr hp
        have hpow : ((2 ^ 31 : Nat) : Int) = 2147483648 := by decide
        rw [hpow] at hp'
        omega
    rw [hadj]
    have hpowPos : 0 < ((2 ^ n.toNat : Nat) : Int) := by
      exact_mod_cast Nat.two_pow_pos n.toNat
    exact tdivEqAdjustedEdiv _ _ hx hpowPos
  · rw [if_neg (by simpa using hx)]
    exact Int.tdiv_eq_ediv_of_nonneg (Int.le_of_not_gt hx)

private theorem powWord64ToInt (k : Nat) (hk : k < 63) :
    (BitVec.ofNat 64 (2 ^ k)).toInt = (2 ^ k : Nat) := by
  change (BitVec.ofInt 64 (2 ^ k : Int)).toInt = (2 ^ k : Nat)
  rw [BitVec.toInt_ofInt]
  apply Int.bmod_eq_of_le
  · have hp0 : (0 : Int) ≤ (2 : Int) ^ k := Int.pow_nonneg (by decide)
    omega
  · have hp : (2 : Nat) ^ k < 2 ^ 63 :=
      Nat.pow_lt_pow_right (by decide) hk
    have hhalf : (((2 ^ 64 : Nat) : Int) + 1) / 2 =
        9223372036854775808 := by decide
    rw [hhalf]
    have hp' : ((2 ^ k : Nat) : Int) < ((2 ^ 63 : Nat) : Int) :=
      Int.ofNat_lt.mpr hp
    have hpow : ((2 ^ 63 : Nat) : Int) = 9223372036854775808 := by decide
    rwa [hpow] at hp'

private theorem shrxShr64Core (x n : I64) (hn : n.toNat < 63) :
    shrx x n = shr
      (if lt x (0#64) then x + (shl (1 : I64) n - 1) else x) n := by
  have hone : ((1 : BitVec 64) <<< n.toNat) =
      BitVec.ofNat 64 (2 ^ n.toNat) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  have hd := powWord64ToInt n.toNat hn
  unfold shrx divs shl one shr lt
  simp only [if_neg (by omega : ¬ n.toNat ≥ 64), hone, signed]
  unfold repr zquot
  rw [BitVec.sshiftRight_eq]
  congr 1
  rw [hd, Int.shiftRight_eq_div_pow]
  change x.toInt.tdiv ((2 ^ n.toNat : Nat) : Int) = _
  by_cases hx : x.toInt < 0
  · rw [if_pos (by exact decide_eq_true (by simpa using hx))]
    have hdm1 : (BitVec.ofNat 64 (2 ^ n.toNat) - 1).toInt =
        ((2 ^ n.toNat : Nat) : Int) - 1 := by
      have honeInt : (1 : I64).toInt = 1 := by decide
      rw [BitVec.toInt_sub, hd, honeInt]
      change Int.bmod (((2 ^ n.toNat : Nat) : Int) - 1) (2 ^ 64) =
        ((2 ^ n.toNat : Nat) : Int) - 1
      apply Int.bmod_eq_of_le
      · have hp0 : 0 < ((2 ^ n.toNat : Nat) : Int) := by
          exact_mod_cast Nat.two_pow_pos n.toNat
        have hmod : ((2 ^ 64 : Nat) : Int) = 18446744073709551616 := by decide
        rw [hmod]
        omega
      · have hp := Nat.pow_lt_pow_right (show 1 < 2 by decide) hn
        have hpow : ((2 ^ 63 : Nat) : Int) = 9223372036854775808 := by decide
        have hp' : ((2 ^ n.toNat : Nat) : Int) < ((2 ^ 63 : Nat) : Int) :=
          Int.ofNat_lt.mpr hp
        rw [hpow] at hp'
        omega
    have hadj : (x + (BitVec.ofNat 64 (2 ^ n.toNat) - 1)).toInt =
        x.toInt + ((2 ^ n.toNat : Nat) : Int) - 1 := by
      rw [BitVec.toInt_add, hdm1]
      rw [show x.toInt + (((2 ^ n.toNat : Nat) : Int) - 1) =
          x.toInt + ((2 ^ n.toNat : Nat) : Int) - 1 by omega]
      change Int.bmod
          (x.toInt + ((2 ^ n.toNat : Nat) : Int) - 1) (2 ^ 64) =
        x.toInt + ((2 ^ n.toNat : Nat) : Int) - 1
      apply Int.bmod_eq_of_le
      · have hxlo := BitVec.le_toInt x
        have hp0 : 0 < ((2 ^ n.toNat : Nat) : Int) := by
          exact_mod_cast Nat.two_pow_pos n.toNat
        have hmod : ((2 ^ 64 : Nat) : Int) = 18446744073709551616 := by decide
        rw [hmod]
        omega
      · have hp := Nat.pow_lt_pow_right (show 1 < 2 by decide) hn
        have hp' : ((2 ^ n.toNat : Nat) : Int) < ((2 ^ 63 : Nat) : Int) :=
          Int.ofNat_lt.mpr hp
        have hpow : ((2 ^ 63 : Nat) : Int) = 9223372036854775808 := by decide
        rw [hpow] at hp'
        omega
    rw [hadj]
    have hpowPos : 0 < ((2 ^ n.toNat : Nat) : Int) := by
      exact_mod_cast Nat.two_pow_pos n.toNat
    exact tdivEqAdjustedEdiv _ _ hx hpowPos
  · rw [if_neg (by simpa using hx)]
    exact Int.tdiv_eq_ediv_of_nonneg (Int.le_of_not_gt hx)

private theorem shrTop64 (x : I64) :
    shr x (repr 64 63) = if signed x < 0 then mone else 0 := by
  unfold shr
  simp only [repr, BitVec.toNat_ofInt]
  change BitVec.sshiftRight x 63 = _
  rw [BitVec.sshiftRight_eq, Int.shiftRight_eq_div_pow]
  have hpow : (2 : Nat) ^ 63 = 9223372036854775808 := by decide
  rw [hpow]
  change BitVec.ofInt 64 (x.toInt / (9223372036854775808 : Int)) =
    if signed x < 0 then mone else 0
  have hlo := BitVec.le_toInt x
  have hhi := BitVec.toInt_lt (x := x)
  simp only [show 2 ^ (64 - 1) = (9223372036854775808 : Int) by decide]
    at hlo hhi
  by_cases hn : x.toInt < 0
  · rw [if_pos (show signed x < 0 by exact hn)]
    have hneg : -x.toInt > 0 := by omega
    have hle : -x.toInt ≤ 9223372036854775808 := by omega
    by_cases heq : -x.toInt = 9223372036854775808
    · rw [show x.toInt = -9223372036854775808 by omega]
      decide
    · have hlt : -x.toInt < 9223372036854775808 := by omega
      rw [show x.toInt = -(-x.toInt) by omega, Int.neg_ediv]
      have hz : (-x.toInt) / 9223372036854775808 = 0 :=
        Int.ediv_eq_zero_of_lt (by omega) hlt
      have hndiv : ¬ (9223372036854775808 : Int) ∣ -x.toInt := by
        intro hd
        obtain ⟨k, hk⟩ := hd
        have : k = 0 := by omega
        subst k
        omega
      rw [hz, if_neg hndiv]
      decide
  · rw [if_neg (show ¬ signed x < 0 by exact hn)]
    have hnonneg : 0 ≤ x.toInt := by omega
    have hz : x.toInt / 9223372036854775808 = 0 :=
      Int.ediv_eq_zero_of_lt hnonneg hhi
    rw [hz]
    rfl

private theorem allOnesDivPow64 (k : Nat) (hk : k < 64) :
    (2 ^ 64 - 1) / 2 ^ (64 - k) = 2 ^ k - 1 := by
  have hk' : k ≤ 64 := Nat.le_of_lt hk
  have hdpos : 0 < 2 ^ (64 - k) := Nat.two_pow_pos _
  have hppos : 0 < 2 ^ k := Nat.two_pow_pos _
  have hprod : 2 ^ k * 2 ^ (64 - k) = 2 ^ 64 := by
    rw [← Nat.pow_add]
    congr 1
    omega
  apply Nat.div_eq_of_lt_le
  · rw [Nat.sub_mul]
    rw [hprod]
    omega
  · have hone : 2 ^ k - 1 + 1 = 2 ^ k := by omega
    rw [hone, hprod]
    omega

private theorem shruMoneComplement64 (n : I32) (hn : n.toNat < 63) :
    shru (mone : I64)
        (repr 64 (unsigned (repr 32 64 - n))) =
      shl (1 : I64) (repr 64 (unsigned n)) - 1 := by
  have hnle : n.toNat ≤ 64 := by omega
  have hsub : (repr 32 64 - n).toNat = 64 - n.toNat := by
    apply BitVec.toNat_sub_of_le
    simp [BitVec.le_def, repr]
    omega
  have hleft : (repr 64 (unsigned (repr 32 64 - n))).toNat =
      64 - n.toNat := by
    simp [repr, unsigned]
    omega
  have hright : (repr 64 (unsigned n)).toNat = n.toNat := by
    simp [repr, unsigned]
    omega
  by_cases hz : n.toNat = 0
  · unfold shru shl mone
    apply BitVec.eq_of_toNat_eq
    simp [hleft, hright, hz, zero]
  · have hnpos : 0 < n.toNat := Nat.pos_of_ne_zero hz
    unfold shru shl mone
    rw [if_neg (by omega), if_neg (by omega)]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le]
    · simp [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft,
        Nat.shiftLeft_eq, hleft, hright]
      change (2 ^ 64 - 1) >>> (64 - n.toNat) =
        2 ^ n.toNat % 2 ^ 64 - 1
      rw [Nat.shiftRight_eq_div_pow,
        Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (show 1 < (2 : Nat) by decide)
          (by omega : n.toNat < 64))]
      rw [allOnesDivPow64 n.toNat (by omega)]
    · simp [BitVec.le_def, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
        hright]
      rw [Nat.mod_eq_of_lt]
      · exact Nat.one_le_two_pow
      · have hp : 2 ^ n.toNat < 2 ^ 64 :=
          Nat.pow_lt_pow_right (show 1 < (2 : Nat) by decide) (by omega)
        have hpow64 : (2 : Nat) ^ 64 = 18446744073709551616 := by decide
        rwa [hpow64] at hp

/-- CompCert's `Int64.shrx'_shr_2`: the 64-bit rounding signed shift,
whose shift count is a 32-bit integer, is implemented by a sign-mask
adjustment followed by an arithmetic right shift. -/
theorem shrxShr64 (x : I64) (n : I32)
    (h : ltu n (repr 32 63) = true) :
    shrx x (repr 64 (unsigned n)) =
      shr (x + shru (shr x (repr 64 63))
        (repr 64 (unsigned (repr 32 64 - n))))
        (repr 64 (unsigned n)) := by
  simp only [ltu, repr, unsigned, BitVec.toNat_ofInt] at h
  have hnI : (n.toNat : Int) < 63 := by simpa using h
  have hn : n.toNat < 63 := by exact_mod_cast hnI
  have hcount : (repr 64 (unsigned n)).toNat = n.toNat := by
    simp [repr, unsigned]
    omega
  rw [shrxShr64Core x (repr 64 (unsigned n)) (by simpa [hcount] using hn)]
  rw [shrTop64]
  by_cases hx : signed x < 0
  · have hltx : lt x (0#64) = true := by
      unfold lt
      apply decide_eq_true
      simpa [signed] using hx
    rw [if_pos hltx, if_pos hx]
    rw [shruMoneComplement64 n hn]
  · have hltx : ¬ lt x (0#64) = true := by
      unfold lt
      intro htrue
      apply hx
      simpa [signed] using of_decide_eq_true htrue
    rw [if_neg hltx, if_neg hx]
    have hzero : shru (0 : I64)
        (repr 64 (unsigned (repr 32 64 - n))) = 0 := by
      unfold shru
      simp [zero]
    rw [hzero]
    simp

/-- A zero 32-bit shift count remains zero when widened to the 64-bit
count expected by `shrx`; shifting by it is therefore the identity. -/
theorem shrxZero64 (x : I64) :
    shrx x (repr 64 (unsigned (0 : I32))) = x := by
  change repr 64 (zquot (signed x) (signed (one : I64))) = x
  rw [show signed (one : I64) = 1 by decide]
  simp [zquot, repr, signed]

end CompCert.Wrd

/-! Correctness facts for CompCert's power-of-two recognizer. -/

namespace CompCert.Wrd

theorem isPower2Correct {w : Nat} {n logn : Wrd w}
    (h : is_power2 n = some logn) : n.toNat = 2 ^ logn.toNat := by
  simp only [is_power2] at h
  split at h
  next htest =>
    simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at htest
    have hp : n.toNat.isPowerOfTwo :=
      (Nat.ne_zero_and_sub_one_eq_zero_iff_isPowerOfTwo).mp htest
    rcases hp with ⟨k, hk⟩
    cases h
    have hklt : k < w := by
      have hn := n.isLt
      rw [hk] at hn
      by_cases hkw : k < w
      · exact hkw
      · have hp := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.le_of_not_gt hkw)
        exact False.elim ((Nat.not_lt_of_ge hp) hn)
    have hkmod : k < 2 ^ w := Nat.lt_trans hklt Nat.lt_two_pow_self
    simp only [repr, BitVec.toNat_ofInt]
    rw [hk, Nat.log2_two_pow]
    have hki : (0 : Int) ≤ k := by omega
    have hkmodi : (k : Int) < ((2 ^ w : Nat) : Int) := by exact_mod_cast hkmod
    rw [Int.emod_eq_of_lt hki hkmodi]
    exact Int.toNat_natCast _
  next htest => contradiction

theorem isPower2Range {w : Nat} {n logn : Wrd w}
    (h : is_power2 n = some logn) : logn.toNat < w := by
  have hc := isPower2Correct h
  have hn := n.isLt
  by_cases hlt : logn.toNat < w
  · exact hlt
  · have hp : 2 ^ w ≤ 2 ^ logn.toNat :=
      Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt hlt)
    rw [hc] at hn
    exact False.elim ((Nat.not_lt_of_ge hp) hn)

theorem shlOneOfIsPower2 {w : Nat} {n logn : Wrd w}
    (h : is_power2 n = some logn) : shl one logn = n := by
  have hr := isPower2Range h
  have hc := isPower2Correct h
  apply BitVec.eq_of_toNat_eq
  unfold shl
  rw [if_neg (by omega)]
  rw [BitVec.toNat_shiftLeft]
  rw [Nat.shiftLeft_eq]
  have hw : 0 < w := by omega
  have hone : (one : Wrd w).toNat = 1 := by
    change (BitVec.ofNat w 1).toNat = 1
    rw [BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (Nat.one_lt_two_pow (Nat.ne_of_gt hw))]
  rw [hone, Nat.one_mul]
  have hp : 2 ^ logn.toNat < 2 ^ w :=
    Nat.pow_lt_pow_right (by decide) hr
  rw [Nat.mod_eq_of_lt hp]
  exact hc.symm

theorem divsPow2 {w : Nat} {x n logn : Wrd w}
    (h : is_power2 n = some logn) : divs x n = shrx x logn := by
  unfold shrx
  rw [shlOneOfIsPower2 h]

theorem divuPow2 {w : Nat} {x n logn : Wrd w}
    (h : is_power2 n = some logn) : divu x n = shru x logn := by
  have hr := isPower2Range h
  have hc := isPower2Correct h
  have hn0 : unsigned n ≠ 0 := by
    simp [unsigned, hc]
    have hp : (2 ^ logn.toNat : Nat) ≠ 0 := Nat.ne_of_gt (Nat.two_pow_pos _)
    exact_mod_cast hp
  apply BitVec.eq_of_toNat_eq
  unfold divu
  rw [show shru x logn =
      (if logn.toNat ≥ w then zero else x >>> logn.toNat) by rfl]
  rw [if_neg (by omega)]
  simp only [repr, BitVec.toNat_ofInt, unsigned, zdiv]
  rw [Int.fdiv_eq_ediv_of_nonneg _ (Int.natCast_nonneg _)]
  rw [show (n.toNat : Int) = ((2 ^ logn.toNat : Nat) : Int) by exact_mod_cast hc]
  rw [Int.ofNat_ediv_ofNat]
  have hq : x.toNat / 2 ^ logn.toNat < 2 ^ w :=
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) x.isLt
  rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hq)]
  rw [Int.toNat_natCast]
  simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem moduAndPow2 {w : Nat} {x n logn : Wrd w}
    (h : is_power2 n = some logn) : modu x n = and x (sub n one) := by
  have hc := isPower2Correct h
  have hn0 : unsigned n ≠ 0 := by
    simp [unsigned, hc]
    have hp : (2 ^ logn.toNat : Nat) ≠ 0 := Nat.ne_of_gt (Nat.two_pow_pos _)
    exact_mod_cast hp
  apply BitVec.eq_of_toNat_eq
  unfold modu and sub one
  rw [if_neg (by simpa using hn0)]
  simp only [repr, BitVec.toNat_ofInt, unsigned, zmod, BitVec.toNat_and,
    BitVec.toNat_sub, BitVec.toNat_ofNat]
  rw [Int.fmod_eq_emod_of_nonneg _ (Int.natCast_nonneg _)]
  rw [← Int.natCast_emod]
  have hr := isPower2Range h
  have hpLt : 2 ^ logn.toNat < 2 ^ w :=
    Nat.pow_lt_pow_right (by decide) hr
  have hnpos : 0 < n.toNat := by rw [hc]; exact Nat.two_pow_pos _
  have hnlt : n.toNat < 2 ^ w := by rw [hc]; exact hpLt
  have hrem : x.toNat % n.toNat < 2 ^ w :=
    Nat.lt_trans (Nat.mod_lt _ hnpos) hnlt
  rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hrem)]
  rw [Int.toNat_natCast]
  have hw : 0 < w := by omega
  have hone : (one : Wrd w).toNat = 1 := by
    change (BitVec.ofNat w 1).toNat = 1
    rw [BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (Nat.one_lt_two_pow (Nat.ne_of_gt hw))]
  rw [show (1 : BitVec w).toNat = 1 from hone, hc]
  have hmask : (2 ^ w - 1 + 2 ^ logn.toNat) % 2 ^ w =
      2 ^ logn.toNat - 1 := by
    rw [show 2 ^ w - 1 + 2 ^ logn.toNat =
      2 ^ w + (2 ^ logn.toNat - 1) by omega]
    rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  rw [hmask, Nat.and_two_pow_sub_one_eq_mod]

end CompCert.Wrd

/-! Mask identities used by the AArch64 smart constructors. -/

namespace CompCert.Wrd

theorem andZeroExtMask32 (bits : Int) (hbits : 0 ≤ bits) (x n : I32) :
    and (zero_ext bits x) n =
      and x (and n (repr 32 ((2 : Int) ^ bits.toNat - 1))) := by
  rcases (show bits = 0 ∨ 0 < bits by omega) with hzero | hpos
  · subst bits
    simp [zero_ext, and, repr, Wrd.zero]
  · by_cases hb : bits ≤ 32
    · have hm := andMaskEqZeroExt x bits hpos hb
      rw [← hm]
      unfold and
      ac_rfl
    · have hgt : 32 < bits := by omega
      have hz : zero_ext bits x = x := by
        have hnle : ¬ bits ≤ 0 := by omega
        unfold zero_ext
        rw [if_neg hnle]
        apply BitVec.eq_of_toNat_eq
        simp only [repr, BitVec.toNat_ofInt, unsigned, zmod, Coqlib.two_power_nat]
        have hge : (32 : Int) ≤ bits := by omega
        have hbnat : 32 ≤ bits.toNat := by
          have hto : (bits.toNat : Int) = bits := Int.toNat_of_nonneg (by omega)
          omega
        have hpNat : (2 : Nat) ^ 32 ≤ 2 ^ bits.toNat :=
          Nat.pow_le_pow_right (by decide) hbnat
        have hxlt : x.toNat < (2 : Nat) ^ bits.toNat :=
          Nat.lt_of_lt_of_le x.isLt hpNat
        rw [show (2 : Int) ^ bits.toNat = ((2 : Nat) ^ bits.toNat : Nat) by simp]
        have hxltInt : (x.toNat : Int) < ((2 : Nat) ^ bits.toNat : Nat) := by
          exact_mod_cast hxlt
        rw [Int.fmod_eq_of_lt (by omega) hxltInt]
        have hxNat : x.toNat < 4294967296 := by simpa using x.isLt
        have hx32 : (x.toNat : Int) < (4294967296 : Int) := by omega
        have hpow32 : (2 : Nat) ^ 32 = 4294967296 := by decide
        rw [hpow32]
        change ((x.toNat : Int) % (4294967296 : Int)).toNat = x.toNat
        rw [Int.emod_eq_of_lt (by omega) hx32]
        exact Int.toNat_natCast _
      have hmask : repr 32 ((2 : Int) ^ bits.toNat - 1) = mone := by
        apply BitVec.eq_of_toNat_eq
        simp only [repr, BitVec.toNat_ofInt, mone, BitVec.toNat_allOnes,
          Coqlib.two_power_nat]
        have hge : (32 : Int) ≤ bits := by omega
        have hbnat : 32 ≤ bits.toNat := by
          have hto : (bits.toNat : Int) = bits := Int.toNat_of_nonneg (by omega)
          omega
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hbnat
        rw [hk, Int.pow_add]
        simp
      rw [hz, hmask]
      unfold and mone
      rw [BitVec.and_allOnes]

theorem andMaskEqZeroExt64 (n : I64) (width : Int)
    (hwidth : 0 < width) (hbound : width ≤ 64) :
    and n (repr 64 ((2 : Int) ^ width.toNat - 1)) = zero_ext width n := by
  let k := width.toNat
  have hkpos : 0 < k := by simp only [k]; omega
  have hk : k ≤ 64 := by simp only [k]; omega
  have hp_le : (2 : Nat) ^ k ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) hk
  have hp_pos : 0 < (2 : Nat) ^ k := Nat.two_pow_pos k
  have hmask_lt : (2 : Nat) ^ k - 1 < 2 ^ 64 := by omega
  have hcast : (2 : Int) ^ k - 1 = (((2 : Nat) ^ k - 1 : Nat) : Int) := by
    symm
    simpa using (Int.natCast_sub (m := (2 : Nat) ^ k) (n := 1) (by omega))
  have hmask : (repr 64 ((2 : Int) ^ k - 1)).toNat = (2 : Nat) ^ k - 1 := by
    rw [hcast]
    simp [repr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmask_lt]
  have hrem_lt : n.toNat % (2 : Nat) ^ k < 2 ^ 64 := by
    have hr := Nat.mod_lt n.toNat hp_pos
    omega
  have hzero : (zero_ext width n).toNat = n.toNat % (2 : Nat) ^ k := by
    simp only [k] at hrem_lt ⊢
    have hnle : ¬ width ≤ 0 := by omega
    rw [zero_ext, if_neg hnle]
    simp only [unsigned, Coqlib.two_power_nat, zmod]
    rw [Int.fmod_eq_emod_of_nonneg _ (Int.pow_nonneg (by decide))]
    have hpowcast : (2 : Int) ^ width.toNat =
        ((2 : Nat) ^ width.toNat : Nat) := by simp
    rw [hpowcast, ← Int.natCast_emod]
    simp only [repr, BitVec.ofInt_natCast, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hrem_lt]
  change and n (repr 64 ((2 : Int) ^ k - 1)) = zero_ext width n
  apply BitVec.eq_of_toNat_eq
  simp only [and, BitVec.toNat_and]
  rw [hmask, hzero, Nat.and_two_pow_sub_one_eq_mod]

theorem andZeroExtMask64 (bits : Int) (hbits : 0 ≤ bits) (x n : I64) :
    and (zero_ext bits x) n =
      and x (and n (repr 64 ((2 : Int) ^ bits.toNat - 1))) := by
  rcases (show bits = 0 ∨ 0 < bits by omega) with hzero | hpos
  · subst bits
    simp [zero_ext, and, repr, Wrd.zero]
  · by_cases hb : bits ≤ 64
    · have hm := andMaskEqZeroExt64 x bits hpos hb
      rw [← hm]
      unfold and
      ac_rfl
    · have hgt : 64 < bits := by omega
      have hz : zero_ext bits x = x := by
        have hnle : ¬ bits ≤ 0 := by omega
        unfold zero_ext
        rw [if_neg hnle]
        apply BitVec.eq_of_toNat_eq
        simp only [repr, BitVec.toNat_ofInt, unsigned, zmod, Coqlib.two_power_nat]
        have hge : (64 : Int) ≤ bits := by omega
        have hbnat : 64 ≤ bits.toNat := by
          have hto : (bits.toNat : Int) = bits := Int.toNat_of_nonneg (by omega)
          omega
        have hpNat : (2 : Nat) ^ 64 ≤ 2 ^ bits.toNat :=
          Nat.pow_le_pow_right (by decide) hbnat
        have hxlt : x.toNat < (2 : Nat) ^ bits.toNat :=
          Nat.lt_of_lt_of_le x.isLt hpNat
        rw [show (2 : Int) ^ bits.toNat = ((2 : Nat) ^ bits.toNat : Nat) by simp]
        have hxltInt : (x.toNat : Int) < ((2 : Nat) ^ bits.toNat : Nat) := by
          exact_mod_cast hxlt
        rw [Int.fmod_eq_of_lt (by omega) hxltInt]
        have hxNat : x.toNat < 18446744073709551616 := by simpa using x.isLt
        have hx64 : (x.toNat : Int) < (18446744073709551616 : Int) := by omega
        have hpow64 : (2 : Nat) ^ 64 = 18446744073709551616 := by decide
        rw [hpow64]
        change ((x.toNat : Int) % (18446744073709551616 : Int)).toNat = x.toNat
        rw [Int.emod_eq_of_lt (by omega) hx64]
        exact Int.toNat_natCast _
      have hmask : repr 64 ((2 : Int) ^ bits.toNat - 1) = mone := by
        apply BitVec.eq_of_toNat_eq
        simp only [repr, BitVec.toNat_ofInt, mone, BitVec.toNat_allOnes,
          Coqlib.two_power_nat]
        have hge : (64 : Int) ≤ bits := by omega
        have hbnat : 64 ≤ bits.toNat := by
          have hto : (bits.toNat : Int) = bits := Int.toNat_of_nonneg (by omega)
          omega
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hbnat
        rw [hk, Int.pow_add]
        simp
      rw [hz, hmask]
      unfold and mone
      rw [BitVec.and_allOnes]

end CompCert.Wrd

/-! Kernel-checked 64-bit shift identities used by `SelectLong`. -/

namespace CompCert.Wrd

theorem zeroExtEqNative64 (x : I64) (bits : Int)
    (hpos : 0 < bits) (hbound : bits ≤ 64) :
    zero_ext bits x = (x.setWidth bits.toNat).setWidth 64 := by
  have hnle : ¬ bits ≤ 0 := by omega
  apply BitVec.eq_of_toNat_eq
  simp only [zero_ext, if_neg hnle, repr, BitVec.toNat_ofInt, unsigned,
    BitVec.toNat_setWidth, zmod, Coqlib.two_power_nat]
  conv =>
    lhs
    rw [show (2 : Int) ^ bits.toNat = ((2 : Nat) ^ bits.toNat : Nat) by simp]
    rw [Int.fmod_eq_emod_of_nonneg _ (Int.natCast_nonneg _)]
    rw [← Int.natCast_emod]
    rw [← Int.natCast_emod]
  exact Int.toNat_natCast _

private theorem zeroExtEqSelf64 (x : I64) (bits : Int) (hbound : 64 ≤ bits) :
    zero_ext bits x = x := by
  have hpos : 0 < bits := by omega
  have hnle : ¬ bits ≤ 0 := by omega
  apply BitVec.eq_of_toNat_eq
  simp only [zero_ext, if_neg hnle, repr, BitVec.toNat_ofInt, unsigned,
    zmod, Coqlib.two_power_nat]
  have hbnat : 64 ≤ bits.toNat := by
    have hto : (bits.toNat : Int) = bits := Int.toNat_of_nonneg (by omega)
    omega
  have hpNat : (2 : Nat) ^ 64 ≤ 2 ^ bits.toNat :=
    Nat.pow_le_pow_right (by decide) hbnat
  have hxlt : x.toNat < (2 : Nat) ^ bits.toNat :=
    Nat.lt_of_lt_of_le x.isLt hpNat
  rw [show (2 : Int) ^ bits.toNat = ((2 : Nat) ^ bits.toNat : Nat) by simp]
  have hxltInt : (x.toNat : Int) < ((2 : Nat) ^ bits.toNat : Nat) := by
    exact_mod_cast hxlt
  rw [Int.fmod_eq_of_lt (by omega) hxltInt]
  have hpow64 : (2 : Nat) ^ 64 = 18446744073709551616 := by decide
  rw [hpow64]
  change ((x.toNat : Int) % (18446744073709551616 : Int)).toNat = x.toNat
  have hxNat : x.toNat < 18446744073709551616 := by simpa using x.isLt
  have hxInt : (x.toNat : Int) < (18446744073709551616 : Int) := by omega
  rw [Int.emod_eq_of_lt (by omega) hxInt]
  exact Int.toNat_natCast _

private theorem signExtEqBmod64 (x : I64) (bits : Int)
    (hbits : 0 < bits) :
    sign_ext bits x = repr 64 (Int.bmod (unsigned x) ((2 : Nat) ^ bits.toNat)) := by
  have hnle : ¬ bits ≤ 0 := by omega
  have hkne : bits.toNat ≠ 0 := by omega
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hkne
  have hpnonneg : 0 ≤ (2 : Int) ^ bits.toNat :=
    Int.pow_nonneg (n := 2) (m := bits.toNat) (by decide)
  have hf : (unsigned x).fmod ((2 : Int) ^ bits.toNat) =
      unsigned x % ((2 : Int) ^ bits.toNat) :=
    Int.fmod_eq_emod_of_nonneg _ hpnonneg
  simp only [sign_ext, if_neg hnle, repr]
  change BitVec.ofInt 64
      (if (unsigned x).fmod ((2 : Int) ^ bits.toNat) ≥
          zdiv ((2 : Int) ^ bits.toNat) 2 then
        (unsigned x).fmod ((2 : Int) ^ bits.toNat) -
          ((2 : Int) ^ bits.toNat)
      else (unsigned x).fmod ((2 : Int) ^ bits.toNat)) =
    BitVec.ofInt 64 (Int.bmod (unsigned x) ((2 : Nat) ^ bits.toNat))
  rw [hf]
  have hpowcast : (2 : Int) ^ bits.toNat =
      (((2 : Nat) ^ bits.toNat : Nat) : Int) := by simp
  rw [hpowcast]
  simp only [hk, zdiv, Int.bmod_def, Nat.pow_succ,
    Int.natCast_mul, Int.natCast_pow]
  rw [Int.fdiv_eq_ediv_of_nonneg _ (by decide)]
  split <;> split <;> congr 1 <;> omega

theorem signExtEqNative64 (x : I64) (bits : Int) (hbits : 0 < bits) :
    sign_ext bits x = (x.setWidth bits.toNat).signExtend 64 := by
  rw [signExtEqBmod64 x bits hbits]
  change BitVec.ofInt 64
      (Int.bmod (↑x.toNat) ((2 : Nat) ^ bits.toNat)) =
    BitVec.ofInt 64 (x.setWidth bits.toNat).toInt
  rw [BitVec.toInt_setWidth]

theorem zeroExtShiftLeft64 (bits : Int) (amount : I64) (x : I64)
    (hpos : 0 < bits) (hbound : bits ≤ 64)
    (h : unsigned amount < bits) :
    shl (zero_ext (bits - unsigned amount) x)
        (repr 64 (unsigned amount)) =
      zero_ext bits (shl x (repr 64 (unsigned amount))) := by
  have hk : amount.toNat < bits.toNat := by
    have hk' : (amount.toNat : Int) < bits := by simpa [unsigned] using h
    have hbt : (bits.toNat : Int) = bits := Int.toNat_of_nonneg (by omega)
    omega
  have hk64 : amount.toNat < 64 := by omega
  have hbNat : bits.toNat ≤ 64 := by
    have hbt : (bits.toNat : Int) = bits := Int.toNat_of_nonneg (by omega)
    omega
  have hwpos : 0 < bits - unsigned amount := by omega
  have hwle : bits - unsigned amount ≤ 64 := by
    simp only [unsigned]
    omega
  have hrepr : (repr 64 (unsigned amount)).toNat = amount.toNat := by
    simp [repr, unsigned]
  rw [zeroExtEqNative64 x _ hwpos hwle,
    zeroExtEqNative64 _ bits hpos hbound]
  unfold shl
  simp only [hrepr, if_neg (Nat.not_le_of_lt hk64)]
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp only [BitVec.getElem_setWidth, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_shiftLeft]
  have hw : (bits - unsigned amount).toNat = bits.toNat - amount.toNat := by
    simp only [unsigned]
    omega
  rw [hw]
  by_cases hib : i < bits.toNat
  · by_cases hik : i < amount.toNat <;> simp [hib, hik, hi]
    have hsub : i - amount.toNat < bits.toNat - amount.toNat := by omega
    simp [hsub]
  · have hnot : ¬ i - amount.toNat < bits.toNat - amount.toNat := by omega
    simp [hib, hnot]

theorem shruShlLt64Raw (x a n : I64)
    (ha : a.toNat < 64) (hn : n.toNat < 64) (hlt : n.toNat < a.toNat) :
    shru (shl x a) n = shl (zero_ext (64 - unsigned a) x) (a - n) := by
  have hsub : (a - n).toNat = a.toNat - n.toNat := by
    apply BitVec.toNat_sub_of_le
    simp [BitVec.le_def]
    omega
  have hwidth : (64 - unsigned a).toNat = 64 - a.toNat := by simp [unsigned]
  have hpos : 0 < (64 - unsigned a : Int) := by simp [unsigned]; omega
  rw [zeroExtEqNative64 x _ hpos (by omega)]
  unfold shru shl
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), hsub]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth, hwidth]
  by_cases hia : i + n.toNat < a.toNat
  · have hiSub : i < a.toNat - n.toNat := by omega
    have hia' : n.toNat + i < a.toNat := by omega
    have hsum : n.toNat + i < 64 := by omega
    simp [hia', hiSub, hsum, hi]
  · have hiSub : ¬ i < a.toNat - n.toNat := by omega
    have hsrc : i + n.toNat - a.toNat = i - (a.toNat - n.toNat) := by omega
    by_cases hib : i - (a.toNat - n.toNat) < 64 - a.toNat
    · have hia' : ¬ n.toNat + i < a.toNat := by omega
      have hsum : n.toNat + i < 64 := by omega
      have hidx : n.toNat + i - a.toNat = i - (a.toNat - n.toNat) := by omega
      have hidx64 : i - (a.toNat - n.toNat) < 64 := by omega
      simp [hia', hiSub, hib, hsum, hidx, hidx64, hi]
    · have hsum : ¬ n.toNat + i < 64 := by omega
      simp [hiSub, hib, hsum, hi]

theorem shruShlGe64Raw (x a n : I64)
    (ha : a.toNat < 64) (hn : n.toNat < 64) (hge : a.toNat ≤ n.toNat) :
    shru (shl x a) n = zero_ext (64 - unsigned n) (shru x (n - a)) := by
  have hsub : (n - a).toNat = n.toNat - a.toNat := by
    apply BitVec.toNat_sub_of_le
    simp [BitVec.le_def]
    omega
  have hwidth : (64 - unsigned n).toNat = 64 - n.toNat := by simp [unsigned]
  have hpos : 0 < (64 - unsigned n : Int) := by simp [unsigned]; omega
  rw [zeroExtEqNative64 _ _ hpos (by omega)]
  unfold shru shl
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), hsub]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth, hwidth]
  by_cases hiw : i < 64 - n.toNat
  · have hsrc : n.toNat + i - a.toNat = n.toNat - a.toNat + i := by omega
    have hsum : n.toNat + i < 64 := by omega
    have hnot : ¬ n.toNat + i < a.toNat := by omega
    simp [hiw, hsrc, hsum, hnot, hi]
  · have hsum : 64 ≤ n.toNat + i := by omega
    have hsum' : ¬ n.toNat + i < 64 := by omega
    simp [hiw, hsum', hi]

theorem shruCompose64Raw (x a n sum : I64)
    (ha : a.toNat < 64) (hn : n.toNat < 64) (hs : sum.toNat < 64)
    (hsum : sum.toNat = a.toNat + n.toNat) :
    shru (shru x a) n = shru x sum := by
  unfold shru
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), hsum]
  exact (BitVec.shiftRight_add _ _ _).symm

theorem shrCompose64Raw (x a n sum : I64)
    (ha : a.toNat < 64) (hn : n.toNat < 64) (hs : sum.toNat < 64)
    (hsum : sum.toNat = a.toNat + n.toNat) :
    shr (shr x a) n = shr x sum := by
  unfold shr
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), hsum]
  exact BitVec.sshiftRight_add.symm

theorem shrShlLt64Raw (x a n : I64)
    (ha : a.toNat < 64) (hn : n.toNat < 64) (hlt : n.toNat < a.toNat) :
    shr (shl x a) n = shl (sign_ext (64 - unsigned a) x) (a - n) := by
  have hsub : (a - n).toNat = a.toNat - n.toNat := by
    apply BitVec.toNat_sub_of_le
    simp [BitVec.le_def]
    omega
  have hwidth : (64 - unsigned a).toNat = 64 - a.toNat := by simp [unsigned]
  have hwidthPos : 0 < (64 - unsigned a : Int) := by simp [unsigned]; omega
  rw [signExtEqNative64 x _ hwidthPos]
  unfold shr shl
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), hsub]
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp only [BitVec.getElem_sshiftRight, BitVec.getElem_shiftLeft,
    BitVec.getElem_signExtend, hwidth]
  by_cases hiShift : i < a.toNat - n.toNat
  · have hin : i + n.toNat < a.toNat := by omega
    have hsum : i + n.toNat < 64 := by omega
    have hsum' : n.toNat + i < 64 := by omega
    have hin' : n.toNat + i < a.toNat := by omega
    simp [hiShift, hsum', hin']
  · have hin : ¬ i + n.toNat < a.toNat := by omega
    by_cases hsum : i + n.toNat < 64
    · have hidx : i - (a.toNat - n.toNat) = i + n.toNat - a.toNat := by omega
      have hidxLt : i - (a.toNat - n.toNat) < 64 - a.toNat := by omega
      have hsum' : n.toNat + i < 64 := by omega
      have hin' : ¬ n.toNat + i < a.toNat := by omega
      simp [hiShift, hsum', hin', hidx]
      rw [if_pos (by omega)]
      rw [BitVec.getLsbD_eq_getElem (by omega)]
      congr 1
      omega
    · have hidxGe : ¬ i - (a.toNat - n.toNat) < 64 - a.toNat := by omega
      have hsum' : ¬ n.toNat + i < 64 := by omega
      have hmsbShift : (x <<< a.toNat).msb = x.getLsbD (63 - a.toNat) := by
        rw [BitVec.msb_shiftLeft, BitVec.getMsbD_eq_getElem]
        rw [← BitVec.getLsbD_eq_getElem]
        congr 1
      have hmsbSet : (x.setWidth (64 - a.toNat)).msb =
          x.getLsbD (63 - a.toNat) := by
        rw [BitVec.msb_setWidth]
        simp [show 0 < 64 - a.toNat by omega]
        congr 1
        omega
      simp [hiShift, hsum', hidxGe, BitVec.msb_setWidth, hmsbShift]
      have hau : unsigned a < 64 := by
        simp [unsigned]
        exact_mod_cast ha
      simp [hau, hwidth]
      congr 1
      omega

theorem shrShlGe64Raw (x a n : I64)
    (ha : a.toNat < 64) (hn : n.toNat < 64) (hge : a.toNat ≤ n.toNat) :
    shr (shl x a) n = sign_ext (64 - unsigned n) (shr x (n - a)) := by
  have hsub : (n - a).toNat = n.toNat - a.toNat := by
    apply BitVec.toNat_sub_of_le
    simp [BitVec.le_def]
    omega
  have hwidth : (64 - unsigned n).toNat = 64 - n.toNat := by simp [unsigned]
  have hwidthPos : 0 < (64 - unsigned n : Int) := by simp [unsigned]; omega
  rw [signExtEqNative64 _ _ hwidthPos]
  unfold shr shl
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), hsub]
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp only [BitVec.getElem_sshiftRight, BitVec.getElem_shiftLeft,
    BitVec.getElem_signExtend, hwidth]
  by_cases hsum : n.toNat + i < 64
  · have hiWidth : i < 64 - n.toNat := by omega
    have hsrc : n.toNat + i - a.toNat = n.toNat - a.toNat + i := by omega
    have hsrcLt : n.toNat - a.toNat + i < 64 := by omega
    have hnot : ¬ n.toNat + i < a.toNat := by omega
    simp [hsum, hiWidth, hsrc, hnot]
    rw [BitVec.getLsbD_sshiftRight]
    simp [hi, hsrcLt]
  · have hiWidth : ¬ i < 64 - n.toNat := by omega
    have hmsbShift : (x <<< a.toNat).msb = x.getLsbD (63 - a.toNat) := by
      rw [BitVec.msb_shiftLeft, BitVec.getMsbD_eq_getElem]
      rw [← BitVec.getLsbD_eq_getElem]
      congr 1
    have hmsbShr : ((x.sshiftRight (n.toNat - a.toNat)).setWidth
          (64 - n.toNat)).msb = x.getLsbD (63 - a.toNat) := by
      rw [BitVec.msb_setWidth]
      simp [show 0 < 64 - n.toNat by omega]
      rw [BitVec.getLsbD_sshiftRight]
      have hknot : ¬ 64 ≤ 64 - n.toNat - 1 := by omega
      have hidx : n.toNat - a.toNat + (64 - n.toNat - 1) = 63 - a.toNat := by omega
      have hidxLt : 63 - a.toNat < 64 := by omega
      simp [hknot, hidx, hidxLt]
    simp [hsum, hiWidth, hmsbShift]
    rw [hwidth]
    exact hmsbShr.symm

theorem shrSignExt64Raw (x n : I64) (bits : Int)
    (hn : n.toNat < 64) (hpos : 0 < bits - unsigned n)
    (hbound : bits < 64) :
    shr (sign_ext bits x) n = sign_ext (bits - unsigned n) (shr x n) := by
  have hbitsPos : 0 < bits := by simp [unsigned] at hpos; omega
  have hbitsNat : bits.toNat < 64 := by omega
  have hnewNat : (bits - unsigned n).toNat = bits.toNat - n.toNat := by simp [unsigned]
  rw [signExtEqNative64 x bits hbitsPos,
    signExtEqNative64 (shr x n) (bits - unsigned n) hpos]
  unfold shr
  simp only [if_neg (by omega : ¬ 64 ≤ n.toNat)]
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp only [BitVec.getElem_sshiftRight, BitVec.getElem_signExtend,
    BitVec.getElem_setWidth, hnewNat]
  have hbaseSign : (x.setWidth bits.toNat).msb = x.getLsbD (bits.toNat - 1) := by
    rw [BitVec.msb_setWidth]
    simp [show 0 < bits.toNat by omega]
  have hshiftSign : ((x.sshiftRight n.toNat).setWidth
        (bits.toNat - n.toNat)).msb = x.getLsbD (bits.toNat - 1) := by
    rw [BitVec.msb_setWidth]
    simp [show 0 < bits.toNat - n.toNat by simp [unsigned] at hpos; omega]
    rw [BitVec.getLsbD_sshiftRight]
    have hk : n.toNat + (bits.toNat - n.toNat - 1) = bits.toNat - 1 := by omega
    have hkBound : bits.toNat - n.toNat - 1 < 64 := by omega
    have hsrcBound : bits.toNat - 1 < 64 := by omega
    simp [hk, hkBound, hsrcBound]
  by_cases hiNew : i < bits.toNat - n.toNat
  · have hsumBits : n.toNat + i < bits.toNat := by omega
    have hsumWord : n.toNat + i < 64 := by omega
    simp [hiNew, hsumBits, hsumWord]
    rw [BitVec.getLsbD_sshiftRight]
    simp [hi, hsumWord]
  · have hsumBits : ¬ n.toNat + i < bits.toNat := by omega
    by_cases hsumWord : n.toNat + i < 64
    · simp [hiNew, hsumBits, hsumWord, hbaseSign]
      rw [hnewNat]
      exact hshiftSign.symm
    · have houterSign : ((x.setWidth bits.toNat).signExtend 64).msb =
          x.getLsbD (bits.toNat - 1) := by
        rw [BitVec.msb_signExtend]
        have hnot : ¬ 64 ≤ bits.toNat := by omega
        simp [hnot, hbaseSign]
      simp [hiNew, hsumWord, houterSign]
      rw [hnewNat]
      exact hshiftSign.symm

theorem shruZeroExtLt64Raw (x n : I64) (bits : Int)
    (hn : n.toNat < 64) (hlt : unsigned n < bits) :
    shru (zero_ext bits x) n = zero_ext (bits - unsigned n) (shru x n) := by
  have hpos : 0 < bits := by simp [unsigned] at hlt; omega
  have hnewpos : 0 < bits - unsigned n := by omega
  by_cases hb : bits ≤ 64
  · have hbnew : bits - unsigned n ≤ 64 := by simp [unsigned]; omega
    rw [zeroExtEqNative64 x bits hpos hb,
      zeroExtEqNative64 (shru x n) (bits - unsigned n) hnewpos hbnew]
    unfold shru
    simp only [if_neg (by omega : ¬ 64 ≤ n.toNat)]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth]
    by_cases hib : n.toNat + i < bits.toNat
    · have hinew : i < (bits - unsigned n).toNat := by
        simp [unsigned]
        omega
      have hsum : n.toNat + i < 64 := by
        have hbNat : bits.toNat ≤ 64 := by
          have hto : (bits.toNat : Int) = bits := Int.toNat_of_nonneg (by omega)
          omega
        omega
      simp [hib, hinew, hsum, hi]
    · have hinew : ¬ i < (bits - unsigned n).toNat := by
        simp [unsigned]
        omega
      simp [hib, hinew]
  · have hb64 : 64 ≤ bits := by omega
    rw [zeroExtEqSelf64 x bits hb64]
    by_cases hbnew : 64 ≤ bits - unsigned n
    · rw [zeroExtEqSelf64 (shru x n) _ hbnew]
    · have hbnew' : bits - unsigned n ≤ 64 := by omega
      rw [zeroExtEqNative64 (shru x n) _ hnewpos hbnew']
      unfold shru
      simp only [if_neg (by omega : ¬ 64 ≤ n.toNat)]
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_setWidth]
      by_cases hiw : i < (bits - unsigned n).toNat
      · simp [hiw, hi]
      · have hzero : n.toNat + i ≥ 64 := by
          simp [unsigned] at hiw
          omega
        simp [hiw, BitVec.getLsbD_ushiftRight, hzero]

theorem shruZeroExtGe64Raw (x n : I64) (bits : Int)
    (hn : n.toNat < 64) (hge : ¬ unsigned n < bits) :
    shru (zero_ext bits x) n = 0 := by
  by_cases hp : 0 < bits
  · have hb : bits ≤ 64 := by
      simp [unsigned] at hge
      omega
    rw [zeroExtEqNative64 x bits hp hb]
    unfold shru
    simp only [if_neg (by omega : ¬ 64 ≤ n.toNat)]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth]
    have hnot : ¬ n.toNat + i < bits.toNat := by
      simp [unsigned] at hge
      omega
    simp [hnot]
  · have hle : bits ≤ 0 := by omega
    have hz : zero_ext bits x = (0 : I64) := by
      simp only [zero_ext, if_pos hle, Wrd.zero]
    rw [hz]
    unfold shru
    rw [if_neg (show ¬ 64 ≤ n.toNat by omega)]
    exact BitVec.zero_ushiftRight

end CompCert.Wrd
