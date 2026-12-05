import Proofs.BlsFpNeg.Limbs
import Reference.BlsFpCanonical

namespace Crypto.BlsFpCanonical

open Crypto.BlsFpNeg (Words modulus ofLE_words)
open EthLib.Base.ByteOrder (ofLE toLE toLE_ofLE)

def one : Words := ⟨1, 0, 0, 0, 0, 0⟩

theorem words_reference (result input : Words) (valid : input.value < modulus)
    (product : result.value = Crypto.BlsFpMul.referenceValue input.value one.value) :
    result.bytes = referenceBytes input.bytes := by
  have permitted : ofLE input.bytes < modulus := by rw [ofLE_words]; exact valid
  have unit : one.value = 1 := by decide +kernel
  calc
    result.bytes = toLE 48 result.value := by rw [← ofLE_words]; exact (toLE_ofLE result.bytes).symm
    _ = toLE 48 (input.value * Crypto.BlsFpMul.radixInverse % modulus) := by
      rw [product, Crypto.BlsFpMul.referenceValue, unit, Nat.mul_one]
    _ = referenceBytes input.bytes := by simpa only [ofLE_words] using (reference_eq input.bytes permitted).symm

end Crypto.BlsFpCanonical
