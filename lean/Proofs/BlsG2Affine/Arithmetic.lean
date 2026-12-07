import Reference.BlsG2Affine
import Reference.BlsFp2Inverse
import Proofs.BlsFp6Mul.EthLibAdapter
import EthLib.Cryptography.Proofs.Bls.Fp2

namespace Crypto.BlsG2Affine

open Crypto.BlsG2Neg (Point ValidCoordinate)
open Crypto.BlsFp6Mul (toFp2 fromFp2 fromFp_toFp fp2_mul product)
open Crypto.BlsFp6MulV (representative)
open EthLib.Cryptography.Bls (G2 Fp2)

private theorem affine_formula (p : G2) :
    p.toAffine =
      let zi := p.z.inverse
      let zi2 := zi * zi
      let zi3 := zi2 * zi
      (p.x * zi2, p.y * zi3) := by
  change (if p.z.isZero then (0, 0) else _) = _
  by_cases infinity : p.z.isZero = true
  · rw [if_pos infinity, Fp2.isZero_iff.mp infinity, Fp2.inverse_zero]
    simp only [mul_zero]
  · rw [if_neg infinity]
    rfl

def plan (p : Point) : Affine :=
  let zi := Crypto.BlsFp2Inverse.reference p.z
  let zi2 := product zi zi
  let zi3 := product zi2 zi
  (product (representative p.x) zi2, product (representative p.y) zi3)

private theorem decoded_coordinate (a : Crypto.BlsFp2Add.Element) (valid : ValidCoordinate a) :
    fromFp2 (toFp2 (representative a)) = representative a :=
  Prod.ext ((fromFp_toFp _).trans (Nat.mod_eq_of_lt valid.1))
    ((fromFp_toFp _).trans (Nat.mod_eq_of_lt valid.2))

theorem plan_eq_reference (p : Point) (valid : Crypto.BlsG2Neg.Valid p) : plan p = reference p := by
  unfold reference
  rw [affine_formula]
  simp only [decode, fp2_mul, decoded_coordinate p.x valid.1, decoded_coordinate p.y valid.2.1]
  rfl

end Crypto.BlsG2Affine
