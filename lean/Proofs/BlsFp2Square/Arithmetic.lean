import Reference.BlsFp2Square
import Proofs.BlsFp2Mul.Karatsuba

namespace Crypto.BlsFp2Square

open Crypto.BlsFpNeg (modulus)
open Crypto.BlsFpMul (radixInverse referenceValue)
open Crypto.BlsFp2Mul (add subtract add_modular subtract_modular multiply_modular multiply_bound)

theorem square_real (x y : Nat) (hy : y < modulus) :
    referenceValue (add x y) (subtract x y) =
      subtract (referenceValue x x) (referenceValue y y) := by
  let m := modulus
  let r := radixInverse
  let delta := subtract x y
  let result := referenceValue (add x y) delta
  let real := subtract (referenceValue x x) (referenceValue y y)
  let padding := (x + y) * y * r
  have machine : result + padding ≡ (x + y) * x * r [MOD m] := by
    have reduced :
        result ≡ (x + y) * delta * r [MOD m] :=
      (multiply_modular _ _).trans (((add_modular x y).mul_right delta).mul_right r)
    have expand : (x + y) * delta * r + padding = (x + y) * (delta + y) * r := by
      dsimp [padding, r]
      ring
    exact ((reduced.add_right padding).trans (congrArg (· % m) expand)).trans
      (((subtract_modular x y hy).mul_left (x + y)).mul_right r)
  have direct : real + padding ≡ (x + y) * x * r [MOD m] := by
    have equalPad : padding = y * y * r + x * y * r := by dsimp [padding, r]; ring
    have p : padding ≡ referenceValue y y + x * y * r [MOD m] := by
      rw [equalPad]
      exact (multiply_modular y y).symm.add_right _
    calc
      real + padding ≡ real + (referenceValue y y + x * y * r) [MOD m] := p.add_left real
      _ ≡ referenceValue x x + x * y * r [MOD m] := by
        rw [← Nat.add_assoc]
        exact (subtract_modular _ _ (multiply_bound y y)).add_right _
      _ ≡ x * x * r + x * y * r [MOD m] := (multiply_modular x x).add_right _
      _ ≡ (x + y) * x * r [MOD m] := congrArg (· % m) (by ring)
  have equal := Nat.ModEq.add_right_cancel' padding (machine.trans direct.symm)
  exact (Nat.mod_eq_of_lt (multiply_bound _ _)).symm.trans
    (equal.trans (Nat.mod_eq_of_lt (Crypto.BlsFp2Mul.subtract_bound _ _)))

theorem square_imag (x y : Nat) :
    add (referenceValue x y) (referenceValue x y) = (2 * referenceValue x y) % modulus := by
  rw [add, Nat.two_mul]

theorem coefficients (a : Crypto.BlsFp2Add.Element) (canonical : EthLib.Base.ByteOrder.ofLE a.c1 < modulus) :
    let x := EthLib.Base.ByteOrder.ofLE a.c0
    let y := EthLib.Base.ByteOrder.ofLE a.c1
    (referenceValue (add x y) (subtract x y), add (referenceValue x y) (referenceValue x y)) =
      reference a := by
  intro x y
  exact Prod.ext (square_real x y canonical) (square_imag x y)

end Crypto.BlsFp2Square
