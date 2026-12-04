import EthLib.Base.Proofs.ByteOrder

namespace Crypto.BlsFpNeg

open EthLib.Base.ByteOrder (ofLE)

abbrev FieldElement := Vector UInt8 48

/-- The base-field modulus of BLS12-381. -/
def modulus : Nat :=
  0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab

/-- Negation of the canonical integer representative. Montgomery encoding
    commutes with negation because it is multiplication by a fixed residue. -/
def reference (input : FieldElement) : Nat :=
  (modulus - ofLE input) % modulus

def Valid (input : FieldElement) : Prop := ofLE input < modulus

def Result (input output : FieldElement) : Prop := ofLE output = reference input

theorem modulus_positive : 0 < modulus := by decide

theorem reference_canonical (input : FieldElement) : reference input < modulus :=
  Nat.mod_lt _ modulus_positive

theorem neg_mask_eq_reference (input : FieldElement) (valid : Valid input) :
    (if ofLE input = 0 then 0 else modulus - ofLE input) = reference input := by
  unfold Valid at valid
  unfold reference
  by_cases zero : ofLE input = 0
  · simp [zero]
  · rw [if_neg zero, Nat.mod_eq_of_lt]
    omega

end Crypto.BlsFpNeg
