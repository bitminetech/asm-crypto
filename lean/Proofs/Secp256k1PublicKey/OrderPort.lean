-- Adapted from ethereum/EthLib@784bccaf1632af158cbe8fd7c056137cfd6c47b8 (Lean 4.29 port).
import Proofs.Secp256k1PublicKey.CurvePort
import EthLib.Cryptography.Proofs.Pratt
import Mathlib.Algebra.Module.ZMod
import Mathlib.GroupTheory.OrderOfElement

/-!
# Proofs: the order of secp256k1

The group of secp256k1 has exactly `n` points, and `G` generates it.

So `n X = 0` for every point, and the scalars of `Fn` act on the group.

Source: SEC 2 v2 §2.4.1, the order `n` of `G` and the cofactor `h = 1`.
-/



namespace EthLib.Cryptography.Secp256k1

open WeierstrassCurve

-- The kernel computes powers and multiples of 256-bit numbers, deeper than the default.
set_option maxRecDepth 8000

namespace Point

/-! ## The order of `G` -/

/-- The base point is on the curve. -/
theorem isOnCurve_generator : generator.isOnCurve = true := by decide +kernel

/-- `n G = O`, as the kernel computes it by double and add. -/
theorem mulBits_order_generator : mulBits 256 Fn.modulus generator = infinity := by
  rw [mulBits_eq_jacobian]
  decide +kernel

/-- `G` is not the point at infinity. -/
theorem toPoint_generator_ne_zero : toPoint generator ≠ 0 := fun h =>
  absurd ((toPoint_eq_zero isOnCurve_generator).mp h) (by decide)

/-- `G` has order `n`, a prime. -/
theorem addOrderOf_generator : addOrderOf (toPoint generator) = Fn.modulus := by
  refine addOrderOf_eq_prime ?_ toPoint_generator_ne_zero
  rw [← toPoint_mulBits 256 _ isOnCurve_generator (by decide), mulBits_order_generator]
  rfl

end Point

end EthLib.Cryptography.Secp256k1
