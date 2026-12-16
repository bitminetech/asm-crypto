import Proofs.BlsClearCofactor.Curve
import Reference.BlsG2InSubgroup

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 4600000

namespace Crypto.BlsG2InSubgroup

open EthLib.Cryptography (FieldOps)
open EthLib.Cryptography.Bls (Fp Fp2 G1 G2 blsX)
open EthLib.Cryptography.Bls.HashToCurve (psi)
open Crypto.BlsG2Mul (Valid toPoint twist two_ne reference_zeroz add_zeroz)
open Crypto.BlsClearCofactor (Related psi_valid)
open Crypto.BlsG2MulNegX (positive)

theorem infinity_iff (p : G2) (h : Valid p) : p.isInfinity = true ↔ toPoint p = 0 := by
  have eq := G1.Law.projectiveEq_eq_true_iff_toPoint_eq _ _ h (G1.Law.valid_zero Fp2.embedding twist)
  rw [G1.Law.toPoint_zero] at eq
  have z : FieldOps.isZero (G1.zero : G2).z = true := Fp2.isZero_iff.mpr rfl
  rw [G1.projectiveEq, if_pos z] at eq
  by_cases hx : FieldOps.isZero p.z = true <;> simpa [G1.isInfinity, hx, z] using eq

theorem finite_iff (p : G2) (h : Valid p) :
    test p = true ↔ G1.projectiveEq (psi p) (G1.neg (G1.mulNat p blsX)) = true := by
  have hp := psi_valid h
  have hx := (Related.identical h).mul
  have hv := G1.Law.valid_add _ _ two_ne hp hx.left
  rw [test, infinity_iff _ hv, G1.Law.projectiveEq_eq_true_iff_toPoint_eq _ _ hp
    (G1.Law.valid_neg _ _ hx.right)]
  unfold toPoint
  rw [G1.Law.toPoint_add _ _ two_ne hp hx.left, G1.Law.toPoint_neg _ _ hx.right]
  have same := hx.group
  unfold toPoint at same
  rw [same,add_eq_zero_iff_eq_neg]

theorem reference_agrees (p : G2) (h : BlsG2Double.onCurve p) :
    test p = G2.inSubgroup p := by
  by_cases hz : p.z = 0
  · have a : p.isInfinity = true := Fp2.isZero_iff.mpr hz
    have b : psi p = p := by rw [G2.psi, if_pos (Fp2.isZero_iff.mpr hz)]
    rw [G2.inSubgroup, if_pos a, test, b]
    exact Fp2.isZero_iff.mpr (add_zeroz _ _ hz (reference_zeroz blsX p hz))
  · have a : ¬p.isInfinity = true := fun h => hz (Fp2.isZero_iff.mp h)
    rw [G2.inSubgroup, if_neg a]
    exact Bool.eq_iff_iff.mpr (finite_iff p (BlsG2Mul.valid_of_finite_onCurve p hz (h.resolve_left hz)))

#print axioms reference_agrees
end Crypto.BlsG2InSubgroup
