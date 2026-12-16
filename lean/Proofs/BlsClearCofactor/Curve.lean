import Proofs.BlsClearCofactor.Endomorphisms
import Proofs.BlsClearCofactor.Relation

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 4600000

namespace Crypto.BlsClearCofactor

open EthLib.Cryptography (FieldOps)
open EthLib.Cryptography.Bls (Fp Fp2 G1 G2 blsX)
open EthLib.Cryptography.Bls.HashToCurve (c1Psi c2Psi c1Psi2 psi psi2 mulNegX clearCofactor)
open Crypto.BlsG2Mul (Valid toPoint twist two_ne)
open Crypto.BlsG2MulNegX (positive negative)

open Crypto.BlsG2Mul (add_zeroz double_zeroz mulNat_zeroz reference_zeroz)

private theorem psi_infinity (p : G2) (z : p.z = 0) : psi p = p := by
  rw [G2.psi,if_pos (Fp2.isZero_iff.mpr z)]

private theorem psi2_infinity (p : G2) (z : p.z = 0) : psi2 p = p := by
  rw [psi2,if_pos (Fp2.isZero_iff.mpr z)]

private theorem neg_zeroz {p : G2} (h : p.z = 0) : (G1.neg p).z = 0 := h

private theorem reference_infinity (p : G2) (z : p.z = 0) : (reference p).z = 0 := by
  have x : (positive p).z = 0 := reference_zeroz blsX p z
  have y := double_zeroz p z
  have z₂ : (psi p).z = 0 := by rw [psi_infinity p z,z]
  have z₃ : (psi2 p.double).z = 0 := by rw [psi2_infinity _ y,y]
  have sum : (G1.add (negative p) (psi p)).z = 0 := add_zeroz _ _ (neg_zeroz x) z₂
  have t5 : (G1.add (psi2 p.double) (G1.neg (psi p))).z = 0 := add_zeroz _ _ z₃ (neg_zeroz z₂)
  have t4 : (negative (G1.add (negative p) (psi p))).z = 0 := neg_zeroz (reference_zeroz blsX _ sum)
  unfold reference
  exact add_zeroz _ _ (add_zeroz _ _ (add_zeroz _ _ t5 t4) x) (neg_zeroz z)

private theorem ethlib_infinity (p : G2) (z : p.z = 0) : (clearCofactor p).z = 0 := by
  have x := mulNat_zeroz blsX p z
  have y := double_zeroz p z
  have z₂ : (psi p).z = 0 := by rw [psi_infinity p z,z]
  have z₃ : (psi2 p.double).z = 0 := by rw [psi2_infinity _ y,y]
  have sum : (G1.add (mulNegX p) (psi p)).z = 0 := add_zeroz _ _ (neg_zeroz x) z₂
  have t5 : (G1.add (psi2 p.double) (G1.neg (psi p))).z = 0 := add_zeroz _ _ z₃ (neg_zeroz z₂)
  have t4 : (mulNegX (G1.add (mulNegX p) (psi p))).z = 0 := neg_zeroz (mulNat_zeroz blsX _ sum)
  unfold clearCofactor
  exact add_zeroz _ _ (add_zeroz _ _ (add_zeroz _ _ t5 t4) (neg_zeroz (neg_zeroz x))) (neg_zeroz z)

theorem related (p : G2) (valid : Valid p) : Related (reference p) (clearCofactor p) := by
  have a := Related.identical valid
  have b := Related.identical (psi_valid valid)
  have c := Related.identical (psi2_valid (G1.Law.valid_double Fp2.embedding twist valid))
  have t5 := c.add b.neg
  have t4 := (a.signed.add b).signed
  exact ((t5.add t4).add a.retain).add a.neg

theorem reference_agrees (p : G2) (h : BlsG2Double.onCurve p) : agrees p (reference p) := by
  by_cases hz : p.z = 0
  · have l : FieldOps.isZero (reference p).z = true := Fp2.isZero_iff.mpr (reference_infinity p hz)
    have r : FieldOps.isZero (clearCofactor p).z = true := Fp2.isZero_iff.mpr (ethlib_infinity p hz)
    unfold agrees
    rw [G1.projectiveEq,if_pos l]
    exact r
  · exact (related p (BlsG2Mul.valid_of_finite_onCurve p hz (h.resolve_left hz))).projective

#print axioms related
#print axioms reference_agrees
end Crypto.BlsClearCofactor
