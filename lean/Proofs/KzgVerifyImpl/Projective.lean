import Reference.KzgVerifyImpl
import Proofs.KzgG1Fft.Group
import Proofs.BlsSkToPk.Agreement
import Proofs.BlsClearCofactor.Relation
import Proofs.BlsG2Mul.Curve
import Proofs.BlsHashToG2.Affine

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.VerifyImpl

open EthLib.Cryptography.Bls (G1 G2 Fp Fp2 Fr pairFactor pairingCheck)
open EthLib.Cryptography (FieldOps)
open Crypto.BlsClearCofactor (Related)
open Crypto.BlsG2Mul (Valid toPoint twist two_ne)
open scoped EthLib.Cryptography.Bls.Fp

theorem projected {p q : G1 Fp} (h : G1.projectiveEq p q = true) :
    p.isInfinity = q.isInfinity ∧ p.toAffine = q.toAffine := by
  unfold G1.projectiveEq at h
  by_cases a : FieldOps.isZero p.z = true
  · rw [if_pos a] at h
    simp only [G1.isInfinity,G1.toAffine,a,h,if_true,and_self]
  rw [if_neg a] at h
  by_cases b : FieldOps.isZero q.z = true
  · simp [b] at h
  rw [if_neg b,Bool.and_eq_true] at h
  change Fp.beq (p.x * (q.z * q.z)) (q.x * (p.z * p.z)) = true ∧
    Fp.beq (p.y * (q.z * q.z * q.z)) (q.y * (p.z * p.z * p.z)) = true at h
  rw [Fp.beq_iff,Fp.beq_iff] at h
  have affine : p.toAffine = q.toAffine := by
    rw [G1.toAffine,G1.toAffine,if_neg a,if_neg b]
    have ap : Fp.toZMod p.z ≠ 0 := fun eq => a (Fp.isZero_iff.mpr
      (Fp.toZMod.injective (by rw [eq,map_zero])))
    have bq : Fp.toZMod q.z ≠ 0 := fun eq => b (Fp.isZero_iff.mpr
      (Fp.toZMod.injective (by rw [eq,map_zero])))
    have x := congrArg Fp.toZMod h.1
    have y := congrArg Fp.toZMod h.2
    simp only [map_mul] at x y
    apply Prod.ext <;> apply Fp.toZMod.injective
    · change Fp.toZMod (p.x * (p.z.inverse * p.z.inverse)) =
        Fp.toZMod (q.x * (q.z.inverse * q.z.inverse))
      simp only [map_mul,Fp.toZMod_inverse]
      field_simp
      linear_combination x
    · change Fp.toZMod (p.y * (p.z.inverse * p.z.inverse * p.z.inverse)) =
        Fp.toZMod (q.y * (q.z.inverse * q.z.inverse * q.z.inverse))
      simp only [map_mul,Fp.toZMod_inverse]
      field_simp
      linear_combination y
  exact ⟨by simp [G1.isInfinity,a,b],affine⟩

theorem multiple {p q : G2} (k : Nat) (hk : k < 2^256) (a : Related p q) :
    Related (BlsG2Mul.reference k p) (G1.mulNat q k) := by
  have zero := G1.Law.valid_zero Fp2.embedding twist
  have vl : Valid (BlsG2Mul.reference k p) := G1.Law.valid_add Fp2.embedding twist two_ne
    (BlsG2Mul.run_valid k 256 p G1.zero a.left zero) zero
  refine ⟨vl,G1.Law.valid_mulNat Fp2.embedding twist two_ne a.right k,?_⟩
  rw [BlsG2Mul.reference_toPoint k p a.left hk]
  unfold toPoint
  rw [G1.Law.toPoint_mulNat _ _ two_ne a.left,G1.Law.toPoint_mulNat _ _ two_ne a.right]
  exact congrArg (k • ·) a.group


theorem generator_valid : Valid G2.generator := by
  apply BlsG2Mul.valid_of_finite_onCurve
  · decide +kernel
  · decide +kernel

theorem g2_delta (s : G2) (h : BlsG2Double.onCurve s) (r : Fr) :
    G1.projectiveEq (G1.add s (BlsG2Mul.reference r.val G2.generator))
      (G1.add s (G1.mul G2.generator r)) = true := by
  have fit := Nat.lt_trans (Fr.val_lt r) (by decide : Fr.modulus < 2^256)
  have m := multiple r.val fit (Related.identical generator_valid)
  by_cases z : s.z = 0
  · have hz : FieldOps.isZero s.z = true := Fp2.isZero_iff.mpr z
    change G1.projectiveEq (G1.add s _) (G1.add s _) = true
    rw [G1.add,if_pos hz,G1.add,if_pos hz]
    exact m.projective
  have v := BlsG2Mul.valid_of_finite_onCurve s z (h.resolve_left z)
  exact ((Related.identical v).add m).projective

theorem g1_delta (p : G1 Fp) (h : BlsG1Double.onCurve p) (r : Fr) :
    G1.projectiveEq (G1.add p (BlsG1Mul.reference r.val G1.generator))
      (G1.add p (G1.mul G1.generator r)) = true := by
  have g : BlsG1Double.onCurve G1.generator := .inr BlsSkToPk.generator_curve
  have a : G1Fft.Matches p p := ⟨h,h,rfl⟩
  have b : G1Fft.Matches G1.generator G1.generator := ⟨g,g,rfl⟩
  exact (a.add (b.mul r)).projective

#print axioms projected
#print axioms multiple
#print axioms generator_valid
#print axioms g2_delta
#print axioms g1_delta

end Crypto.Kzg.VerifyImpl
