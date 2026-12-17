import Proofs.BlsG1Compress.Encoding
import Proofs.KzgG1Fft.Group

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
namespace Crypto.Kzg.Fk20
open EthLib.Cryptography.Bls (G1 Fp)
open EthLib.Cryptography (FieldOps)
open scoped EthLib.Cryptography.Bls.Fp
open Crypto.BlsG1Compress (encode encode_agrees)

theorem compress_projective {p q : G1 Fp} (h : G1.projectiveEq p q = true) :
    G1.compress p = G1.compress q := by
  rw [← encode_agrees,← encode_agrees]
  unfold G1.projectiveEq at h
  by_cases a : FieldOps.isZero p.z = true
  · rw [if_pos a] at h
    simp only [encode,G1.isInfinity,G1.toAffine,a,h,if_true]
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
  simp only [encode,affine,G1.isInfinity,a,b]

#print axioms compress_projective
end Crypto.Kzg.Fk20
