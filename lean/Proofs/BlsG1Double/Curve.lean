import Proofs.BlsG1Double.Arithmetic
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

namespace Crypto.BlsG1Double

open EthLib.Cryptography (FieldOps)
open EthLib.Cryptography.Bls (Fp G1)
open scoped EthLib.Cryptography.Bls.Fp

def onCurve (p : G1 Fp) : Prop := p.z = 0 ∨ p.y ^ 2 = p.x ^ 3 + 4 * p.z ^ 6

theorem arithmetic_on_curve (p : G1 Fp) (curve : p.y ^ 2 = p.x ^ 3 + 4 * p.z ^ 6) :
    (arithmetic p).y ^ 2 = (arithmetic p).x ^ 3 + 4 * (arithmetic p).z ^ 6 := by
  unfold arithmetic
  dsimp only
  linear_combination (64 * p.y ^ 6) * curve

theorem double_on_curve (p : G1 Fp) (valid : onCurve p) : onCurve p.double := by
  rw [formula]
  rcases valid with infinite | curve
  · have z : FieldOps.isZero p.z = true := Fp.isZero_iff.mpr infinite
    rw [if_pos z]
    exact .inl infinite
  · cases mode : FieldOps.isZero p.z
    · exact .inr (arithmetic_on_curve p curve)
    · exact .inr curve

end Crypto.BlsG1Double
