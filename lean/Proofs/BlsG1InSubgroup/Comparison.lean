import Reference.BlsG1InSubgroup
import Proofs.BlsG1Double.FieldAdapter

namespace Crypto.BlsG1InSubgroup

open EthLib.Cryptography (FieldOps)
open EthLib.Cryptography.Bls (Fp G1 blsX)
open scoped EthLib.Cryptography.Bls.Fp

/-- Cross multiply the Jacobian coordinates using the products made by the native comparison. -/
def comparison (p q : G1 Fp) : Bool :=
  let a := q.z * q.z
  let b := p.z * p.z
  let x := FieldOps.beq ((G1.beta * p.x) * a) (q.x * b)
  let y := FieldOps.isZero (p.y * (a * q.z) + q.y * (b * p.z))
  p.isInfinity || (!q.isInfinity && x && y)

theorem comparison_eq (p q : G1 Fp) :
    comparison p q = (p.isInfinity || G1.projectiveEq p.sigma q.neg) := by
  have y (a b : Fp) : FieldOps.isZero (a + b) = FieldOps.beq a (-b) := by
    apply Bool.eq_iff_iff.mpr
    change (a + b).isZero = true ↔ a.beq (-b) = true
    rw [Fp.isZero_iff,Fp.beq_iff]
    exact add_eq_zero_iff_eq_neg
  unfold comparison G1.projectiveEq G1.sigma G1.neg G1.isInfinity
  dsimp only
  cases h : FieldOps.isZero p.z <;> cases k : FieldOps.isZero q.z <;>
    simp only [h,k,if_true,if_false,Bool.true_or,Bool.false_or,Bool.not_true,Bool.not_false,
      Bool.false_and,Bool.true_and,Bool.false_eq_true,y,neg_mul]

theorem compare_scalar_products (p : G1 Fp) :
    comparison p (G1.mulNat (G1.mulNat p blsX) blsX) = G1.inSubgroup p := by
  rw [comparison_eq]
  unfold G1.inSubgroup
  cases p.isInfinity <;> rfl

end Crypto.BlsG1InSubgroup
