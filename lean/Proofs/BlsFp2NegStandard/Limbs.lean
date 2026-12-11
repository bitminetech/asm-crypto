import Reference.BlsFp2NegStandard
import Proofs.BlsFp2Add.Limbs
import Proofs.BlsFpNeg.Limbs

namespace Crypto.BlsFp2NegStandard

open Crypto.BlsFp2Add (Coefficients)
open Crypto.BlsFpNeg (negateWords)

def negateCoefficients (a : Coefficients) : Coefficients :=
  ⟨negateWords a.c0, negateWords a.c1⟩

theorem coefficients_reference (a : Coefficients) (valid : a.canonical) :
    (negateCoefficients a).values = reference a.bytes := by
  unfold negateCoefficients Coefficients.values reference Coefficients.bytes
  apply Prod.ext
  · simpa only [Crypto.BlsFpNeg.Result, Crypto.BlsFpNeg.ofLE_words] using
      Crypto.BlsFpNeg.negateWords_reference a.c0 valid.1
  · simpa only [Crypto.BlsFpNeg.Result, Crypto.BlsFpNeg.ofLE_words] using
      Crypto.BlsFpNeg.negateWords_reference a.c1 valid.2

theorem coefficients_ethlib (a : Coefficients) (valid : a.canonical) :
    (negateCoefficients a).values = ethlibReference a.bytes := by
  refine (coefficients_reference a valid).trans (reference_eq_ethlib a.bytes ?_ ?_)
  · simpa only [Coefficients.bytes, Crypto.BlsFpNeg.ofLE_words] using valid.1
  · simpa only [Coefficients.bytes, Crypto.BlsFpNeg.ofLE_words] using valid.2

end Crypto.BlsFp2NegStandard
