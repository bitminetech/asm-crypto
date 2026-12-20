import Reference.KzgVerifyKzgProof

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.VerifyKzgProof

open EthLib.Cryptography.Kzg (validateKzgG1Point validateKzgG1 uncompressG1)
open EthLib.Cryptography.Kzg.Constants (G1_POINT_AT_INFINITY)
open EthLib.Cryptography.Bls (Fp G1)
open Crypto.BlsFpNeg (FieldElement)

theorem infinity : uncompressG1 G1_POINT_AT_INFINITY = .ok G1.zero := by rfl

theorem validation (b : FieldElement) :
    validateKzgG1 b = (validateKzgG1Point b).isOk ∧
    (∀ p, validateKzgG1Point b = .ok p → uncompressG1 b = .ok p) := by
  by_cases eq : b = G1_POINT_AT_INFINITY
  · subst b
    simp only [validateKzgG1,validateKzgG1Point,beq_self_eq_true,if_true]
    exact ⟨rfl,by rintro _ h; cases h; exact infinity⟩
  simp only [validateKzgG1,validateKzgG1Point,beq_iff_eq,if_neg eq]
  have ok : (G1.keyValidate b).isOk = (G1.keyValidatePoint b).isOk := by
    unfold G1.keyValidate
    cases G1.keyValidatePoint b <;> rfl
  rw [ok]
  cases h : G1.keyValidatePoint b with
  | error => exact ⟨rfl,by intro _ h; cases h⟩
  | ok p =>
    refine ⟨rfl,?_⟩
    intro q hq
    cases hq
    unfold G1.keyValidatePoint at h
    unfold uncompressG1
    cases hr : G1.uncompress b with
    | error e => rw [hr] at h;cases h
    | ok a =>
      rw [hr] at h
      cases hi : a.isInfinity <;> cases hg : a.inSubgroup <;>
        simp [hi,hg,Bind.bind,Except.bind,pure,Except.pure] at h
      subst p
      rfl

#print axioms infinity
#print axioms validation

end Crypto.Kzg.VerifyKzgProof
