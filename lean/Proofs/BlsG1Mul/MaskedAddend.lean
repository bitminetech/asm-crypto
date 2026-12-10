import Proofs.BlsG1Add.Curve

set_option autoImplicit false

namespace Crypto.BlsG1Mul

open EthLib.Cryptography.Bls (Fp G1)
open Crypto.BlsG1Double (onCurve)

/-- Masking the Z coordinate to zero gives a valid point at infinity,
    for any canonical decoded X and Y coordinates. -/
theorem masked_infinity_on_curve (p : G1 Fp) :
    onCurve ⟨p.x, p.y, 0⟩ := Or.inl rfl

/-- EthLib identifies that point with its canonical point at infinity. -/
theorem masked_infinity_projective (p : G1 Fp) :
    G1.projectiveEq ⟨p.x, p.y, 0⟩ (G1.zero : G1 Fp) = true := by
  unfold G1.projectiveEq G1.zero
  simp [Fp.isZero_iff.mpr rfl]

/-- The final add selects the canonical infinity without inspecting X or Y. -/
theorem canonicalize_infinity (p : G1 Fp) (hz : p.z = 0) :
    G1.add p G1.zero = G1.zero := by
  have h : EthLib.Cryptography.FieldOps.isZero p.z = true := Fp.isZero_iff.mpr hz
  simp only [G1.add, h, if_true]

/-- Canonicalizing leaves every finite triple unchanged. -/
theorem canonicalize_finite (p : G1 Fp) (hz : p.z ≠ 0) :
    G1.add p G1.zero = p := by
  have h : EthLib.Cryptography.FieldOps.isZero p.z = false := by
    cases hp : EthLib.Cryptography.FieldOps.isZero p.z with
    | false => rfl
    | true => exact False.elim (hz (Fp.isZero_iff.mp hp))
  have z : EthLib.Cryptography.FieldOps.isZero (G1.zero : G1 Fp).z = true := Fp.isZero_iff.mpr rfl
  simp only [G1.add, h, z, Bool.false_eq_true, if_false, if_true]

end Crypto.BlsG1Mul

#print axioms Crypto.BlsG1Mul.masked_infinity_on_curve
#print axioms Crypto.BlsG1Mul.masked_infinity_projective

#print axioms Crypto.BlsG1Mul.canonicalize_infinity

#print axioms Crypto.BlsG1Mul.canonicalize_finite
