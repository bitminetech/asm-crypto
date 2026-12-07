import Proofs.BlsFp12Mul.Values
import Reference.BlsFp6Neg

namespace Crypto.BlsFp12Inverse

open Crypto.BlsFp6Neg (Coefficients)
open Crypto.BlsFp6Mul (toFp6 fromFp6 fromFp2 fromFp)
open Crypto.BlsFpNeg (modulus ofLE_words)
open EthLib.Cryptography.Bls (Fp Fp2)
open EthLib.Cryptography.Montgomery (Limbs subLimbs_spec zero)

private theorem fp_neg (a : Fp) : fromFp (-a) = (modulus - fromFp a) % modulus := by
  change Limbs.val (EthLib.Cryptography.Montgomery.subLimbs Fp.params
    (zero (M := Fp.params)).limbs a.limbs) = _
  rw [subLimbs_spec]
  · rfl
  · exact (zero (M := Fp.params)).lt
  · exact a.lt

private theorem fp2_neg (a : Fp2) :
    fromFp2 (-a) = ((modulus - (fromFp2 a).1) % modulus, (modulus - (fromFp2 a).2) % modulus) :=
  Prod.ext (fp_neg a.c0) (fp_neg a.c1)

theorem value_neg (a : Coefficients) (valid : a.canonical) :
    fromFp6 (-(toFp6 a.bytes)) = BlsFp6Neg.reference a.bytes := by
  have values := BlsFp12Mul.decoded_values a valid
  change (fromFp2 (toFp6 a.bytes).c0, fromFp2 (toFp6 a.bytes).c1, fromFp2 (toFp6 a.bytes).c2) =
    (a.c0.values, a.c1.values, a.c2.values) at values
  change (fromFp2 (-(toFp6 a.bytes).c0), fromFp2 (-(toFp6 a.bytes).c1),
    fromFp2 (-(toFp6 a.bytes).c2)) = _
  simp only [fp2_neg]
  rw [(Prod.mk.inj values).1, (Prod.mk.inj (Prod.mk.inj values).2).1,
    (Prod.mk.inj (Prod.mk.inj values).2).2]
  simp only [BlsFp6Neg.reference, BlsFp2Neg.reference, BlsFpNeg.reference,
    BlsFp2Add.Coefficients.bytes, Coefficients.bytes, ofLE_words]
  rfl

end Crypto.BlsFp12Inverse
