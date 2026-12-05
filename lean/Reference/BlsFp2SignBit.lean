import Reference.BlsFpSignBit

namespace Crypto.BlsFp2SignBit

open Crypto.BlsFpNeg (FieldElement modulus)
open Crypto.BlsFpCanonical (decode)
open EthLib.Base.ByteOrder (ofLE)
open EthLib.Cryptography.Bls (Fp Fp2)
open EthLib.Cryptography.Montgomery (Limbs)

def reference (low high : FieldElement) : BitVec 64 :=
  if validLow : ofLE low < modulus then
    if validHigh : ofLE high < modulus then
      BitVec.ofNat 64 (Fp2.signBit ⟨decode low validLow, decode high validHigh⟩).toNat
    else 0
  else 0

private theorem same_limbs {a b : Fp} (equal : a.limbs = b.limbs) : a = b := by
  cases a
  cases b
  cases equal
  rfl

theorem decode_zero (input : FieldElement) (valid : ofLE input < modulus) :
    (decode input valid).isZero = true ↔ ofLE input = 0 := by
  rw [Fp.isZero, beq_iff_eq]
  constructor
  · intro equal
    have raw : Limbs.val (decode input valid).limbs = ofLE input := by
      change Limbs.val (Limbs.ofNat (ofLE input) : Limbs.T 12) = ofLE input
      rw [Limbs.val_ofNat, Nat.mod_eq_of_lt (valid.trans (by decide +kernel))]
    rw [equal] at raw
    exact raw.symm.trans (show Limbs.val Fp.zero.limbs = 0 by decide +kernel)
  · intro isZero
    apply same_limbs
    change (Limbs.ofNat (ofLE input) : Limbs.T 12) = Fp.zero.limbs
    rw [isZero]
    decide +kernel

theorem reference_select (low high : FieldElement) (validLow : ofLE low < modulus)
    (validHigh : ofLE high < modulus) :
    reference low high = if ofLE high = 0 then Crypto.BlsFpSignBit.reference low
      else Crypto.BlsFpSignBit.reference high := by
  by_cases zero : ofLE high = 0
  · have branch := (decode_zero high validHigh).mpr zero
    have positive : 0 < modulus := by decide +kernel
    simp [reference, Fp2.signBit, validLow, validHigh, branch, zero, positive, Crypto.BlsFpSignBit.reference]
  · have branch : (decode high validHigh).isZero = false :=
      Bool.eq_false_iff.mpr (fun yes => zero ((decode_zero high validHigh).mp yes))
    simp [reference, Fp2.signBit, validLow, validHigh, branch, zero, Crypto.BlsFpSignBit.reference]

end Crypto.BlsFp2SignBit
