import Proofs.BlsG1InSubgroup.ComparisonRepresentative
import Proofs.BlsG1Mul.Infinity

namespace Crypto.BlsG1InSubgroup
open Crypto.BlsG1Double (onCurve)
open EthLib.Cryptography.Bls (Fp G1 blsX)

/-- The fixed-round scalar reference may choose different projective coordinates;
its two results still give the pinned EthLib subgroup decision. -/
theorem fixed_round_comparison (p : G1 Fp) (valid : onCurve p) :
    comparison p (Crypto.BlsG1Mul.reference blsX (Crypto.BlsG1Mul.reference blsX p)) =
      G1.inSubgroup p := by
  have bound : blsX < 2^256 := by decide +kernel
  have firstValid := Crypto.BlsG1Mul.reference_on_curve blsX p valid
  apply comparison_two_projective_products p (Crypto.BlsG1Mul.reference blsX p)
    (Crypto.BlsG1Mul.reference blsX (Crypto.BlsG1Mul.reference blsX p)) valid firstValid
    (Crypto.BlsG1Mul.reference_on_curve blsX _ firstValid)
  · exact Crypto.BlsG1Mul.reference_projective_all blsX p bound valid
  · exact Crypto.BlsG1Mul.reference_projective_all blsX _ bound firstValid
end Crypto.BlsG1InSubgroup
