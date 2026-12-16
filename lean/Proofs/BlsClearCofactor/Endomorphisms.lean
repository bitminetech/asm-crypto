import Proofs.BlsClearCofactor.Constants

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 4600000

namespace Crypto.BlsClearCofactor

open EthLib.Cryptography (FieldOps)
open EthLib.Cryptography.Bls (Fp Fp2 G1 G2 blsX)
open EthLib.Cryptography.Bls.HashToCurve (c1Psi c2Psi c1Psi2 psi psi2 mulNegX clearCofactor)
open Crypto.BlsG2Mul (Valid toPoint twist two_ne)
open Crypto.BlsG2MulNegX (positive negative)

open Crypto.BlsG2Mul (twist_eq valid_of_finite_onCurve)

private theorem equation {p : G2} (h : Valid p) :
    p.y ^ 2 = p.x ^ 3 + G2.bTwist * p.z ^ 6 := by
  unfold Valid G1.Law.Valid at h
  have eq := (WeierstrassCurve.Jacobian.nonsingular_iff _).mp h |>.1
  rw [WeierstrassCurve.Jacobian.equation_iff] at eq
  simp only [G1.Law.curveOf,zero_mul,add_zero] at eq
  rw [← twist_eq]
  exact sub_eq_zero.mp eq

private theorem normalize (x y z b : Fp2) (eq : y^2 = x^3 + b*z^6) (hz : z ≠ 0) :
    (y * (z⁻¹ * z⁻¹ * z⁻¹))^2 = (x * (z⁻¹ * z⁻¹))^3 + b := by
  rw [mul_pow,eq,add_mul,mul_pow x]
  refine congrArg₂ (· + ·) ?_ ?_
  · ring
  · calc
      _ = b * (z * z⁻¹)^6 := by ring
      _ = _ := by rw [mul_inv_cancel₀ hz,one_pow,mul_one]

private theorem affine {p : G2} (h : Valid p) (hz : p.z ≠ 0) :
    p.toAffine.2 ^ 2 = p.toAffine.1 ^ 3 + G2.bTwist := by
  have finite : ¬FieldOps.isZero p.z = true := fun t => hz (Fp2.isZero_iff.mp t)
  have eq := equation h
  rw [G1.toAffine,if_neg finite]
  exact normalize p.x p.y p.z G2.bTwist eq hz

private theorem transformed (x y : Fp2) (eq : y^2 = x^3 + G2.bTwist) :
    (c2Psi * y.conjugate)^2 = (c1Psi * x.conjugate)^3 + G2.bTwist := by
  have conj := congrArg (fun z : Fp2 => z.conjugate) eq
  simp only [pow_succ,pow_zero,one_mul,Fp2.conjugate_add,Fp2.conjugate_mul] at conj
  have conj' : y.conjugate ^ 2 = x.conjugate ^ 3 + (G2.bTwist : Fp2).conjugate := by
    simpa only [pow_succ,pow_zero,one_mul] using conj
  rw [mul_pow,conj',mul_add,twist_coefficient,twist_scale,mul_pow]

theorem psi_valid {p : G2} (h : Valid p) : Valid (psi p) := by
  unfold G2.psi
  split
  · exact h
  · rename_i hz
    have eq := affine h (fun z => hz (Fp2.isZero_iff.mpr z))
    apply valid_of_finite_onCurve
    · exact one_ne_zero
    · change (c2Psi * p.toAffine.2.conjugate)^2 =
        (c1Psi * p.toAffine.1.conjugate)^3 + G2.bTwist * (1:Fp2)^6
      rw [one_pow,mul_one]
      exact transformed _ _ eq

theorem psi2_valid {p : G2} (h : Valid p) : Valid (psi2 p) := by
  unfold psi2
  split
  · exact h
  · rename_i hz
    have eq := affine h (fun z => hz (Fp2.isZero_iff.mpr z))
    apply valid_of_finite_onCurve
    · exact one_ne_zero
    · change (-p.toAffine.2)^2 = (c1Psi2 * p.toAffine.1)^3 + G2.bTwist * (1:Fp2)^6
      rw [neg_sq,eq,mul_pow,psi2_scale,one_mul,one_pow,mul_one]

#print axioms psi_valid
#print axioms psi2_valid
end Crypto.BlsClearCofactor
