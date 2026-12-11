import Proofs.BlsFp12Conjugate.Halves
import Proofs.BlsFp12Inverse.Values
import Proofs.BlsFp6NegStandard.Limbs
import Reference.BlsFp12ConjugateEthLib

namespace Crypto.BlsFp12Conjugate

set_option maxRecDepth 18000
set_option maxHeartbeats 1000000

theorem reference_eq_ethlib (a : Limbs) (valid : a.canonical) :
    reference a.bytes = ethlibReference a.bytes := by
  change (representative a.c0.bytes, Crypto.BlsFp6Neg.reference a.c1.bytes) =
    (Crypto.BlsFp6Mul.fromFp6 (Crypto.BlsFp6Mul.toFp6 a.c0.bytes),
     Crypto.BlsFp6Mul.fromFp6 (-Crypto.BlsFp6Mul.toFp6 a.c1.bytes))
  exact Prod.ext ((representative_values a.c0).symm.trans
    (Crypto.BlsFp12Mul.decoded_values a.c0 valid.1).symm)
    (Crypto.BlsFp12Inverse.value_neg a.c1 valid.2).symm

theorem conjugated_value (a : Limbs) (valid : a.canonical) :
    (conjugated a).values = ethlibReference a.bytes := by
  rcases a with ⟨low, high⟩
  rw [← reference_eq_ethlib ⟨low, high⟩ valid]
  exact conjugate_values low high valid.2

private theorem negate_canonical (a : Crypto.BlsFpNeg.Words)
    (valid : a.value < Crypto.BlsFpNeg.modulus) :
    (Crypto.BlsFpNeg.negateWords a).value < Crypto.BlsFpNeg.modulus := by
  have accuracy := Crypto.BlsFpNeg.negateWords_reference a valid
  simp only [Crypto.BlsFpNeg.Result, Crypto.BlsFpNeg.ofLE_words] at accuracy
  rw [accuracy]
  exact Nat.mod_lt _ Crypto.BlsFpNeg.modulus_positive

private theorem negate_fp6_canonical (hi : Fp6) (valid : hi.canonical) :
    (Crypto.BlsFp6Neg.negateCoefficients hi).canonical := by
  obtain ⟨⟨a0, a1⟩, ⟨a2, a3⟩, a4, a5⟩ := valid
  exact ⟨⟨negate_canonical _ a0, negate_canonical _ a1⟩,
    ⟨negate_canonical _ a2, negate_canonical _ a3⟩, negate_canonical _ a4, negate_canonical _ a5⟩

theorem conjugated_canonical (a : Limbs) (valid : a.canonical) : (conjugated a).canonical := by
  rcases a with ⟨low, high⟩
  exact And.intro valid.1 (negate_fp6_canonical high valid.2)

end Crypto.BlsFp12Conjugate
