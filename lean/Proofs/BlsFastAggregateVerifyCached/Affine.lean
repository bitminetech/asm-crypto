import Proofs.BlsG1InSubgroup.Jacobian
import Proofs.BlsG1Affine.Arithmetic

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached

open Crypto.BlsG1InSubgroup (isInfinity_false)
open Crypto.BlsG1Double (onCurve)
open EthLib.Cryptography (FieldOps)
open EthLib.Cryptography.Bls (Fp G1)
open scoped EthLib.Cryptography.Bls.Fp
open private affine_formula from Proofs.BlsG1Affine.Arithmetic

def normalized (p : G1 Fp) : G1 Fp := ⟨p.toAffine.1,p.toAffine.2,Fp.one⟩

variable {p : G1 Fp}

theorem affine_equation (hp : onCurve p) (finite : p.z ≠ 0) :
    p.toAffine.2 ^ 2 = p.toAffine.1 ^ 3 + 4 := by
  have e := hp.resolve_left finite
  rw [affine_formula,Fp.inverse_eq_inv]
  dsimp only
  field_simp
  linear_combination e

theorem normalized_curve (hp : onCurve p) (finite : p.z ≠ 0) : onCurve (normalized p) := by
  right
  change p.toAffine.2 ^ 2 = p.toAffine.1 ^ 3 + 4 * (1:Fp) ^ 6
  rw [one_pow,mul_one]
  exact affine_equation hp finite

theorem normalized_same (finite : p.z ≠ 0) : p.projectiveEq (normalized p) = true := by
  have nz : (normalized p).z ≠ 0 := one_ne_zero
  have a : FieldOps.isZero p.z = false := isInfinity_false finite
  have b : FieldOps.isZero (normalized p).z = false := isInfinity_false nz
  rw [G1.projectiveEq,a,b]
  change (Fp.beq (p.x * (1 * 1)) (p.toAffine.1 * (p.z * p.z)) &&
    Fp.beq (p.y * (1 * 1 * 1)) (p.toAffine.2 * (p.z * p.z * p.z))) = true
  rw [Bool.and_eq_true,Fp.beq_iff,Fp.beq_iff,affine_formula,Fp.inverse_eq_inv]
  dsimp only
  constructor <;> field_simp

theorem normalized_neg (p : G1 Fp) : (normalized p).neg.toAffine = p.neg.toAffine := by
  rw [affine_formula,affine_formula p.neg]
  change (p.toAffine.1 * ((1:Fp).inverse * (1:Fp).inverse),
    -p.toAffine.2 * ((1:Fp).inverse * (1:Fp).inverse * (1:Fp).inverse)) =
    (p.x * (p.z.inverse * p.z.inverse),-p.y * (p.z.inverse * p.z.inverse * p.z.inverse))
  rw [affine_formula p]
  simp only [Fp.inverse_eq_inv,inv_one,mul_one,neg_mul]

#print axioms affine_equation
#print axioms normalized_curve
#print axioms normalized_same
#print axioms normalized_neg

end Crypto.BlsFastAggregateVerifyCached
