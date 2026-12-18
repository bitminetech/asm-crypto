import Proofs.BlsHashToG2Point.SourceCurve
import Proofs.BlsHashToG2Point.IsoFormula
import Proofs.BlsClearCofactor.Curve

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3700000

namespace Crypto.BlsHashToG2Point
open EthLib.Cryptography.Bls (Fp2 G1 G2)
open EthLib.Cryptography.Bls.HashToCurve
open Crypto.BlsFp6Mul (fromFp2 toFp2)

open Crypto.BlsG2Mul (twist two_ne Valid valid_of_finite_onCurve)
open Crypto.BlsG2Double (onCurve)

theorem affine_equation (x y : Fp2) (curve : sourceCurve x y) (nz : xd x ≠ 0) :
    (y * yn x / yd x)^2 = (xn x / xd x)^3 + G2.bTwist := by
  have h := image_equation x y curve
  rw [xd_eq] at nz
  have finite : x + shift ≠ 0 := fun e => nz (by rw [e,zero_pow (by decide)])
  rw [yd_eq,xd_eq,div_pow,div_pow,← pow_mul,← pow_mul,h]
  change (_ + _ * (x+shift)^6) / (x+shift)^6 = _ / (x+shift)^6 + _
  rw [add_div,mul_div_cancel_right₀ _ (pow_ne_zero _ finite)]

theorem iso_valid (x y : Fp2) (curve : sourceCurve x y) : Valid (isoMapG2 x y) := by
  change Valid (if (xd x).isZero || (yd x).isZero then G1.zero
    else ⟨xn x / xd x, y * yn x / yd x, 1⟩)
  split
  · exact G1.Law.valid_zero _ _
  · rename_i h
    apply valid_of_finite_onCurve _ (show (1 : Fp2) ≠ 0 from one_ne_zero)
    have nz : xd x ≠ 0 := by
      intro e
      exact h (by rw [Fp2.isZero_iff.mpr e]; rfl)
    simpa only [one_pow,mul_one] using affine_equation x y curve nz

theorem valid_curve {p : G2} (h : Valid p) : onCurve p := by
  unfold Valid G1.Law.Valid at h
  have eq := (WeierstrassCurve.Jacobian.nonsingular_iff _).mp h |>.1
  rw [WeierstrassCurve.Jacobian.equation_iff] at eq
  simp only [G1.Law.curveOf,zero_mul,add_zero] at eq
  right
  rw [← BlsG2Mul.twist_eq]
  exact sub_eq_zero.mp eq

theorem sum_curve {u v x y z w : Fp2}
    (first : simpleSwu u = .ok (x,y)) (second : simpleSwu v = .ok (z,w)) :
    onCurve (G1.add (isoMapG2 x y) (isoMapG2 z w)) :=
  valid_curve (G1.Law.valid_add _ _ two_ne
    (iso_valid _ _ (source_curve _ _ _ first)) (iso_valid _ _ (source_curve _ _ _ second)))

#print axioms affine_equation
#print axioms iso_valid
#print axioms valid_curve
#print axioms sum_curve

end Crypto.BlsHashToG2Point
