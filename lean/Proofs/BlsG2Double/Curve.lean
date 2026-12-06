import Proofs.BlsG2Double.Plan
import Reference.BlsFp2Square
import EthLib.Cryptography.Proofs.Bls.Fp2
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000

namespace Crypto.BlsG2Double

open Crypto.BlsG1Double (Operation)
open Crypto.BlsFp6Mul (reduced)
open EthLib.Cryptography (FieldOps)
open EthLib.Cryptography.Bls (Fp2 G1 G2)

def onCurve (p : G2) : Prop := p.z = 0 ∨ p.y ^ 2 = p.x ^ 3 + G2.bTwist * p.z ^ 6

theorem arithmetic_on_curve (p : G2) (curve : p.y ^ 2 = p.x ^ 3 + G2.bTwist * p.z ^ 6) :
    (arithmetic p).y ^ 2 = (arithmetic p).x ^ 3 + G2.bTwist * (arithmetic p).z ^ 6 := by
  unfold arithmetic
  dsimp only
  linear_combination (64 * p.y ^ 6) * curve

theorem double_on_curve (p : G2) (valid : onCurve p) : onCurve (G1.double p) := by
  rw [formula]
  rcases valid with infinite | curve
  · have check : FieldOps.isZero p.z = true := Fp2.isZero_iff.mpr infinite
    rw [if_pos check]
    exact .inl infinite
  · cases bit : FieldOps.isZero p.z
    · exact .inr (arithmetic_on_curve p curve)
    · exact .inr curve

theorem residue_canonical (operation : Operation) (a b : Pair) : reduced (residue operation a b) := by
  cases operation
  · exact Crypto.BlsFp6Mul.add_reduced a b
  · exact Crypto.BlsFp6Mul.subtract_reduced a b
  · exact Crypto.BlsFp6Mul.product_reduced a b

theorem square_reference (a : Crypto.BlsFp2Add.Element) :
    residue .mul (representative a) (representative a) = Crypto.BlsFp2Square.reference a := by
  unfold residue Crypto.BlsFp6Mul.product Crypto.BlsFp2Square.reference representative
  refine Prod.ext ?_ ?_
  · rfl
  dsimp only
  let x := EthLib.Base.ByteOrder.ofLE a.c0
  let y := EthLib.Base.ByteOrder.ofLE a.c1
  have symmetry : Crypto.BlsFpMul.referenceValue y x = Crypto.BlsFpMul.referenceValue x y := by
    unfold Crypto.BlsFpMul.referenceValue
    rw [Nat.mul_comm y x]
  change (Crypto.BlsFpMul.referenceValue x y + Crypto.BlsFpMul.referenceValue y x) % _ =
    (2 * Crypto.BlsFpMul.referenceValue x y) % _
  rw [symmetry,two_mul]

end Crypto.BlsG2Double
