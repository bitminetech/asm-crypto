import Proofs.BlsG1Mul.FiniteField

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Crypto.BlsG1Mul
open EthLib.Cryptography.Bls (Fp G1)

theorem valid_of_finite_onCurve (p : G1 Fp) (hz : p.z ≠ 0)
    (he : p.y ^ 2 = p.x ^ 3 + 4 * p.z ^ 6) : G1.Valid p := by
  have hzmap : G1.rep p 2 ≠ 0 := by
    intro h
    apply hz
    apply Fp.toZMod.injective
    exact (G1.rep_z p).symm.trans (h.trans Fp.toZMod_zero.symm)
  have hemap : G1.rep p 1 ^ 2 = G1.rep p 0 ^ 3 + 4 * G1.rep p 2 ^ 6 := by
    simpa only [G1.rep_x, G1.rep_y, G1.rep_z, map_pow, map_add, map_mul, map_ofNat] using
      congrArg Fp.toZMod he
  have h2 : (2 : ZMod Fp.modulus) ≠ 0 := by decide
  have h3 : (3 : ZMod Fp.modulus) ≠ 0 := by decide
  have h4 : (4 : ZMod Fp.modulus) ≠ 0 := by decide
  have hd := finite_derivatives (G1.rep p 0) (G1.rep p 1) (G1.rep p 2) h2 h3 h4 hzmap hemap
  unfold G1.Valid
  apply (WeierstrassCurve.Jacobian.nonsingular_iff _).mpr
  constructor
  · rw [WeierstrassCurve.Jacobian.equation_iff]
    simp only [G1.curve, G1.Law.curveOf, zero_mul, add_zero]
    exact sub_eq_zero.mpr hemap
  · simp only [G1.curve, G1.Law.curveOf, zero_mul, zero_add, sub_zero, neg_ne_zero]
    simp only [mul_zero, zero_mul, add_zero, zero_add, zero_sub, neg_ne_zero]
    exact hd.imp id Or.inl

/-- The fixed loop agrees with EthLib on every documented finite point. -/
theorem reference_projective_finite (k : Nat) (p : G1 Fp) (hk : k < 2^256)
    (hz : p.z ≠ 0) (he : p.y ^ 2 = p.x ^ 3 + 4 * p.z ^ 6) :
    G1.projectiveEq (reference k p) (G1.mulNat p k) = true :=
  reference_projective k p (valid_of_finite_onCurve p hz he) hk

#print axioms reference_projective_finite
#print axioms valid_of_finite_onCurve
end Crypto.BlsG1Mul
