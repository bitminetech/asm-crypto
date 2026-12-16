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

structure Related (p q : G2) : Prop where
  left : Valid p
  right : Valid q
  group : toPoint p = toPoint q

variable {p p' q q' : G2}

theorem Related.identical (h : Valid p) : Related p p := ⟨h,h,rfl⟩

theorem Related.add (a : Related p p') (b : Related q q') : Related (G1.add p q) (G1.add p' q') := by
  refine ⟨G1.Law.valid_add _ _ two_ne a.left b.left,G1.Law.valid_add _ _ two_ne a.right b.right,?_⟩
  unfold toPoint
  rw [G1.Law.toPoint_add _ _ two_ne a.left b.left,G1.Law.toPoint_add _ _ two_ne a.right b.right]
  exact congrArg₂ (· + ·) a.group b.group

theorem Related.neg (a : Related p q) : Related (G1.neg p) (G1.neg q) := by
  refine ⟨G1.Law.valid_neg _ _ a.left,G1.Law.valid_neg _ _ a.right,?_⟩
  unfold toPoint
  rw [G1.Law.toPoint_neg _ _ a.left,G1.Law.toPoint_neg _ _ a.right]
  exact congrArg Neg.neg a.group

private theorem Related.multiple (k : Nat) (hk : k < 2^256) (a : Related p q) :
    Related (BlsG2Mul.reference k p) (G1.mulNat q k) := by
  have zero := G1.Law.valid_zero Fp2.embedding twist
  have vl : Valid (BlsG2Mul.reference k p) := G1.Law.valid_add Fp2.embedding twist two_ne
    (BlsG2Mul.run_valid k 256 p G1.zero a.left zero) zero
  refine ⟨vl,G1.Law.valid_mulNat Fp2.embedding twist two_ne a.right k,?_⟩
  rw [BlsG2Mul.reference_toPoint k p a.left hk]
  unfold toPoint
  rw [G1.Law.toPoint_mulNat _ _ two_ne a.left,G1.Law.toPoint_mulNat _ _ two_ne a.right]
  exact congrArg (k • ·) a.group

theorem Related.mul (a : Related p q) : Related (positive p) (G1.mulNat q blsX) :=
  a.multiple blsX (by decide +kernel)

theorem Related.signed (a : Related p q) : Related (negative p) (mulNegX q) := a.mul.neg

theorem Related.retain (a : Related p q) : Related (positive p) (G1.neg (mulNegX q)) := by
  have neg := a.signed
  refine ⟨a.mul.left,G1.Law.valid_neg _ _ neg.right,?_⟩
  unfold toPoint
  rw [G1.Law.toPoint_neg _ _ neg.right]
  have same : toPoint (G1.neg (positive p)) = toPoint (mulNegX q) := neg.group
  unfold toPoint at same
  rw [G1.Law.toPoint_neg _ _ a.mul.left] at same
  rw [← same,neg_neg]

theorem Related.projective (a : Related p q) : G1.projectiveEq p q = true :=
  (G1.Law.projectiveEq_eq_true_iff_toPoint_eq _ _ a.left a.right).mpr a.group

#print axioms Related.retain
#print axioms Related.projective
end Crypto.BlsClearCofactor
