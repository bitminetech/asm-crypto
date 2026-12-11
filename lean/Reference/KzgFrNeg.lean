import EthLib.Base.Proofs.ByteOrder
import EthLib.Cryptography.Proofs.Bls.Fr

namespace Crypto.KzgFrNeg

open EthLib.Base.ByteOrder (ofLE toLE)
open EthLib.Cryptography (Montgomery)
open EthLib.Cryptography.Bls (Fr)

abbrev FieldElement := Vector UInt8 32

/-- The scalar-field modulus of BLS12-381. -/
def modulus : Nat :=
  0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001

/-- Interpret the raw Montgomery representative as a canonical integer. Multiplication
    by the Montgomery radix commutes with negation, so the resulting integer is
    also the raw representative of the negated encoded scalar. -/
def reference (input : FieldElement) : Nat :=
  (-(Fr.ofNat (ofLE input))).val

def referenceBytes (input : FieldElement) : FieldElement := toLE 32 (reference input)

theorem reference_modular (input : FieldElement) (valid : ofLE input < modulus) :
    reference input = (modulus - ofLE input) % modulus := by
  unfold reference
  have canonical : (Fr.ofNat (ofLE input)).val = ofLE input := Fr.val_ofNat_of_lt valid
  rw [Fr.val_eq, Montgomery.toZMod_neg, ZMod.neg_val', ← Fr.val_eq, canonical]
  rfl

def Valid (input : FieldElement) : Prop := ofLE input < modulus

def Result (input output : FieldElement) : Prop := ofLE output = reference input

theorem modulus_positive : 0 < modulus := by decide

theorem reference_canonical (input : FieldElement) : reference input < modulus :=
  Fr.val_lt _

theorem neg_mask_eq_reference (input : FieldElement) (valid : Valid input) :
    (if ofLE input = 0 then 0 else modulus - ofLE input) = reference input := by
  unfold Valid at valid
  rw [reference_modular input valid]
  by_cases zero : ofLE input = 0
  · simp [zero]
  · rw [if_neg zero, Nat.mod_eq_of_lt]
    omega

theorem result_canonical {input output : FieldElement} (result : Result input output) :
    Valid output := by
  unfold Valid
  rw [result]
  exact reference_canonical input

theorem result_has_pinned_bytes {input output : FieldElement} (result : Result input output) :
    output = referenceBytes input := by
  have exactOutput : ofLE output = reference input := result
  have roundTrip := EthLib.Base.ByteOrder.toLE_ofLE output
  simpa [referenceBytes, exactOutput] using roundTrip.symm

end Crypto.KzgFrNeg
