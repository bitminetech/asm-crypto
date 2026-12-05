import Reference.BlsFp2Mul
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring

namespace Crypto.BlsFp2Mul

open Crypto.BlsFpNeg (modulus)
open Crypto.BlsFpMul (radixInverse referenceValue)

def add (a b : Nat) : Nat := (a + b) % modulus
def subtract (a b : Nat) : Nat := (a + modulus - b) % modulus

theorem add_bound (a b : Nat) : add a b < modulus := Nat.mod_lt _ (by decide)
theorem subtract_bound (a b : Nat) : subtract a b < modulus := Nat.mod_lt _ (by decide)
theorem multiply_bound (a b : Nat) : referenceValue a b < modulus := Nat.mod_lt _ (by decide)

theorem add_modular (a b : Nat) : add a b ≡ a + b [MOD modulus] := Nat.mod_modEq _ _

theorem multiply_modular (a b : Nat) :
    referenceValue a b ≡ a * b * radixInverse [MOD modulus] := Nat.mod_modEq _ _

theorem subtract_modular (a b : Nat) (right : b < modulus) :
    subtract a b + b ≡ a [MOD modulus] := by
  have sum : a + modulus - b + b = a + modulus := Nat.sub_add_cancel (by omega)
  exact ((Nat.mod_modEq (a + modulus - b) modulus).add_right b).trans (by
    rw [sum]
    simp [Nat.ModEq])

theorem product_coefficients (a0 a1 b0 b1 : Nat) :
    let t0 := referenceValue a0 b0
    let t1 := referenceValue a1 b1
    let t2 := referenceValue (add a0 a1) (add b0 b1)
    subtract (subtract t2 t0) t1 = add (referenceValue a0 b1) (referenceValue a1 b0) := by
  intro t0 t1 t2
  let result := subtract (subtract t2 t0) t1
  let cross := add (referenceValue a0 b1) (referenceValue a1 b0)
  have decoded : t2 ≡ ((a0 + a1) * (b0 + b1)) * radixInverse [MOD modulus] :=
    (multiply_modular _ _).trans (((add_modular a0 a1).mul (add_modular b0 b1)).mul_right radixInverse)
  have padded : result + (t1 + t0) ≡ t2 [MOD modulus] := by
    rw [← Nat.add_assoc]
    exact ((subtract_modular _ _ (multiply_bound a1 b1)).add_right t0).trans
      (subtract_modular _ _ (multiply_bound a0 b0))
  have direct : cross + (t1 + t0) ≡ ((a0 + a1) * (b0 + b1)) * radixInverse [MOD modulus] := by
    refine (((add_modular _ _).trans ((multiply_modular a0 b1).add (multiply_modular a1 b0))).add
      ((multiply_modular a1 b1).add (multiply_modular a0 b0))).trans ?_
    have identity : a0 * b1 * radixInverse + a1 * b0 * radixInverse +
        (a1 * b1 * radixInverse + a0 * b0 * radixInverse) =
          (a0 + a1) * (b0 + b1) * radixInverse := by ring
    exact congrArg (fun v => v % modulus) identity
  have equal := Nat.ModEq.add_right_cancel' (t1 + t0) (padded.trans (decoded.trans direct.symm))
  exact (Nat.mod_eq_of_lt (subtract_bound _ _)).symm.trans
    (equal.trans (Nat.mod_eq_of_lt (add_bound _ _)))

end Crypto.BlsFp2Mul
