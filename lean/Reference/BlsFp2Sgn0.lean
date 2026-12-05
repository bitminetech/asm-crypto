import EthLib.Cryptography.Bls.Fp2
import Reference.BlsFpCanonical

namespace Crypto.BlsFp2Sgn0

set_option exponentiation.threshold 512

open Crypto.BlsFpNeg (FieldElement modulus)
open Crypto.BlsFpCanonical (decode referenceBytes)
open EthLib.Base.ByteOrder (ofLE)
open EthLib.Cryptography (BaseField FieldOps Fp2 Montgomery)
open EthLib.Cryptography.Bls (Fp)

def reference (low high : FieldElement) : BitVec 64 :=
  if validLow : ofLE low < modulus then
    if validHigh : ofLE high < modulus then
      BitVec.ofNat 64 (Fp2.sgn0 ⟨decode low validLow, decode high validHigh⟩).toNat
    else 0
  else 0

private theorem normalized (input : FieldElement) (valid : ofLE input < modulus) :
    ofLE (referenceBytes input) = (decode input valid).val := by
  have fit : (decode input valid).val < modulus := by
    rw [Fp.val]
    exact Montgomery.toNat_lt (decode input valid)
  have width : (decode input valid).val < 256 ^ 48 := fit.trans (by decide +kernel)
  rw [referenceBytes, dif_pos valid, EthLib.Base.ByteOrder.ofLE_toLE, Nat.mod_eq_of_lt width]

private theorem value_zero (x : Fp) : x.val = 0 ↔ x = Fp.zero := by
  have zero : Montgomery.toZMod Fp.zero = 0 := Montgomery.toZMod_zero
  constructor
  · intro vanishes
    rw [Fp.val, Montgomery.toNat_eq] at vanishes
    apply Montgomery.toZMod_injective
    rw [zero]
    exact (ZMod.val_eq_zero (Montgomery.toZMod x)).mp vanishes
  · rintro rfl
    rw [Fp.val, Montgomery.toNat_eq, zero, ZMod.val_zero]

private theorem is_zero (x : Fp) : FieldOps.isZero x = (x.val == 0) := by
  apply Bool.eq_iff_iff.mpr
  change (x == Fp.zero) = true ↔ (x.val == 0) = true
  rw [beq_iff_eq, beq_iff_eq, value_zero]

private theorem parity (x : Fp) : BaseField.sgn0 x = (x.val % 2 == 1) := rfl

theorem reference_normalized (low high : FieldElement) (validLow : ofLE low < modulus)
    (validHigh : ofLE high < modulus) :
    reference low high = BitVec.ofNat 64
      (((ofLE (referenceBytes low) % 2 == 1) ||
        ((ofLE (referenceBytes low) == 0) && (ofLE (referenceBytes high) % 2 == 1))).toNat) := by
  rw [reference, dif_pos validLow, dif_pos validHigh, normalized low validLow, normalized high validHigh, Fp2.sgn0]
  simp only [is_zero, parity]

end Crypto.BlsFp2Sgn0
