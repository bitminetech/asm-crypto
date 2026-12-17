import Proofs.BlsG2Uncompress.ARMParseReject

set_option maxRecDepth 18000
set_option maxHeartbeats 2100000

namespace Crypto.BlsG2Uncompress

open Crypto.BlsFp2Add (Coefficients Element)
open Crypto.BlsFpNeg (FieldElement Valid ofLE_words modulus)
open EthLib.Base.ByteOrder (toLE ofLE toLE_ofLE ofLE_toLE)

theorem parsed_valid {wire field : FieldElement} (accepted : BlsFpFromBytes.reference wire = some field) :
    Valid field := by
  by_cases ok : BlsFpFromBytes.inputValue wire < modulus
  · rw [BlsFpFromBytes.reference_valid wire ok, Option.some.injEq] at accepted
    rw [← accepted, Valid, ofLE_toLE]
    have bound : BlsFpMul.referenceValue (BlsFpFromBytes.inputValue wire) BlsFpFromBytes.radixSquared < modulus :=
      Nat.mod_lt _ BlsFpNeg.modulus_positive
    rw [Nat.mod_eq_of_lt (bound.trans (by decide +kernel : modulus < 256 ^ 48))]
    exact bound
  · rw [BlsFpFromBytes.reference_invalid wire (Nat.le_of_not_gt ok)] at accepted
    contradiction

theorem coeffs_valid {x : Coefficients} {v : Element} (bytes : x.bytes = v)
    (ok : BlsG2Neg.ValidCoordinate v) : x.canonical := by
  rw [← bytes] at ok
  simpa only [BlsG2Neg.ValidCoordinate, Valid, Coefficients.bytes, ofLE_words] using ok

theorem bytes_of_values {x : Coefficients} {v : Nat × Nat} (equal : x.values = v) :
    x.bytes = packed v := by
  rw [← equal, packed, Coefficients.values, ← ofLE_words, ← ofLE_words, toLE_ofLE, toLE_ofLE]
  rfl

def squared (x : Element) := packed (BlsFp2SquareStandard.ethlibReference x)
def cubed (x : Element) := packed (BlsFp2MulStandard.ethlibReference (squared x) x)

theorem squared_valid (x : Element) : BlsG2Neg.ValidCoordinate (squared x) := by
  unfold squared BlsFp2SquareStandard.ethlibReference
  rw [packed_eq]
  exact coordinate_valid _

theorem cubed_valid (x : Element) : BlsG2Neg.ValidCoordinate (cubed x) := by
  unfold cubed BlsFp2MulStandard.ethlibReference
  rw [packed_eq]
  exact coordinate_valid _

#print axioms parsed_valid
#print axioms coeffs_valid
#print axioms bytes_of_values
#print axioms squared_valid
#print axioms cubed_valid

end Crypto.BlsG2Uncompress
