import Models.BlsFpSqrtImage
import Reference.BlsFpSqrt
import Proofs.BlsFp6Mul.ARMAddSub

namespace Crypto.BlsFpSqrt

open Crypto.BlsFpNeg (FieldElement Words)
open EthLib.Base.ByteOrder (ofLE)

def fixedExponent : FieldElement := ⟨exponentBytes, by decide⟩

theorem exponent_value : ofLE fixedExponent = exponent := by
  decide +kernel

def differences (a b : Words) : BitVec 64 :=
  (a.w0 ^^^ b.w0) ||| (a.w1 ^^^ b.w1) ||| (a.w2 ^^^ b.w2) |||
    (a.w3 ^^^ b.w3) ||| (a.w4 ^^^ b.w4) ||| (a.w5 ^^^ b.w5)

private theorem xor_zero_iff (a b : BitVec 64) : a ^^^ b = 0#64 ↔ a = b := by
  constructor
  · intro zero
    have canceled := congrArg (· ^^^ b) zero
    change (a ^^^ b) ^^^ b = 0#64 ^^^ b at canceled
    rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero, BitVec.zero_xor] at canceled
    exact canceled
  · rintro rfl
    exact BitVec.xor_self

/-- The wrapper scans all six limb pairs and accumulates their xor differences. -/
theorem differences_zero (a b : Words) : differences a b = 0#64 ↔ a.value = b.value := by
  constructor
  · intro zero
    simp only [differences, BitVec.or_eq_zero_iff, xor_zero_iff, and_assoc] at zero
    rcases zero with ⟨w0, w1, w2, w3, w4, w5⟩
    simp only [Words.value, w0, w1, w2, w3, w4, w5]
  · intro same
    have eq := Crypto.BlsFp6Mul.ARM64.words_injective a b same
    subst b
    simp [differences]

end Crypto.BlsFpSqrt
