import Proofs.BlsG1Mul.MaskedAddend

set_option autoImplicit false

namespace Crypto.BlsG1Mul

open EthLib.Cryptography.Bls (Fp G1)
open Crypto.BlsG1Double (onCurve double_on_curve)

/-- The constant-trace loop adds either the point or canonical infinity. -/
def round (k bit : Nat) (p acc : G1 Fp) : G1 Fp :=
  G1.add acc.double (if k.testBit bit then p else G1.zero)

/-- Process bits from most significant to least significant. -/
def run (k : Nat) (p : G1 Fp) : Nat → G1 Fp → G1 Fp
  | 0, acc => acc
  | n + 1, acc => run k p n (round k n p acc)

/-- The operation followed by the native final infinity canonicalization. -/
def reference (k : Nat) (p : G1 Fp) : G1 Fp :=
  G1.add (run k p 256 G1.zero) G1.zero

theorem infinity_on_curve : onCurve (G1.zero : G1 Fp) := Or.inl rfl

theorem round_on_curve (k bit : Nat) (p acc : G1 Fp)
    (hp : onCurve p) (ha : onCurve acc) : onCurve (round k bit p acc) := by
  apply Crypto.BlsG1Add.add_on_curve
  · exact double_on_curve acc ha
  · split
    · exact hp
    · exact infinity_on_curve

theorem run_on_curve (k n : Nat) (p acc : G1 Fp)
    (hp : onCurve p) (ha : onCurve acc) : onCurve (run k p n acc) := by
  induction n generalizing acc with
  | zero => exact ha
  | succ n ih => exact ih _ (round_on_curve k n p acc hp ha)

theorem reference_on_curve (k : Nat) (p : G1 Fp) (hp : onCurve p) :
    onCurve (reference k p) := by
  exact Crypto.BlsG1Add.add_on_curve _ _ (run_on_curve k 256 p G1.zero hp infinity_on_curve)
    infinity_on_curve

#print axioms reference_on_curve
end Crypto.BlsG1Mul
