import Reference.BlsFp6Mul
import Proofs.BlsFp2Mul.Karatsuba
import Mathlib.Data.ZMod.Basic

namespace Crypto.BlsFp6Mul

open Crypto.BlsFpNeg (modulus)
open Crypto.BlsFpMul (referenceValue radixInverse)

abbrev Pair := Nat × Nat

def reduced (a : Pair) : Prop := a.1 < modulus ∧ a.2 < modulus

def subtract (a b : Pair) : Pair :=
  (Crypto.BlsFp2Mul.subtract a.1 b.1, Crypto.BlsFp2Mul.subtract a.2 b.2)

def product (a b : Pair) : Pair :=
  ((referenceValue a.1 b.1 + modulus - referenceValue a.2 b.2) % modulus,
   (referenceValue a.1 b.2 + referenceValue a.2 b.1) % modulus)

theorem add_reduced (a b : Pair) : reduced (add a b) :=
  ⟨Crypto.BlsFp2Mul.add_bound _ _, Crypto.BlsFp2Mul.add_bound _ _⟩

theorem subtract_reduced (a b : Pair) : reduced (subtract a b) :=
  ⟨Crypto.BlsFp2Mul.subtract_bound _ _, Crypto.BlsFp2Mul.subtract_bound _ _⟩

theorem product_reduced (a b : Pair) : reduced (product a b) :=
  ⟨Crypto.BlsFp2Mul.subtract_bound _ _, Crypto.BlsFp2Mul.add_bound _ _⟩

theorem product_reference (a b : Crypto.BlsFp2Add.Element) :
    product (Crypto.BlsFp6MulV.representative a) (Crypto.BlsFp6MulV.representative b) =
      Crypto.BlsFp2Mul.reference a b := rfl

def cross (a b c d : Pair) : Pair :=
  subtract (subtract (product (add a b) (add c d)) (product a c)) (product b d)

private abbrev Coefficient := ZMod modulus

private def decode (a : Pair) : Coefficient × Coefficient := (a.1, a.2)

private theorem decode_injective {a b : Pair} (ha : reduced a) (hb : reduced b)
    (eq : decode a = decode b) : a = b := by
  apply Prod.ext
  · simpa [decode, ZMod.val_natCast_of_lt ha.1, ZMod.val_natCast_of_lt hb.1] using
      congrArg (fun c => c.1.val) eq
  · simpa [decode, ZMod.val_natCast_of_lt ha.2, ZMod.val_natCast_of_lt hb.2] using
      congrArg (fun c => c.2.val) eq

private theorem decode_add (a b : Pair) :
    decode (add a b) = ((decode a).1 + (decode b).1, (decode a).2 + (decode b).2) := by
  simp [decode, add, ZMod.natCast_mod]

private theorem decode_sub (a b : Nat) (right : b < modulus) :
    ((Crypto.BlsFp2Mul.subtract a b : Nat) : Coefficient) = (a : Coefficient) - (b : Coefficient) := by
  unfold Crypto.BlsFp2Mul.subtract
  rw [ZMod.natCast_mod, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, add_zero]

private theorem decode_subtract (a b : Pair) (right : reduced b) :
    decode (subtract a b) = ((decode a).1 - (decode b).1, (decode a).2 - (decode b).2) := by
  exact Prod.ext (decode_sub a.1 b.1 right.1) (decode_sub a.2 b.2 right.2)

private theorem decode_mul (a b : Nat) :
    ((referenceValue a b : Nat) : Coefficient) = (a : Coefficient) * (b : Coefficient) * (radixInverse : Coefficient) := by
  simp [referenceValue, ZMod.natCast_mod]

private theorem decode_product (a b : Pair) :
    decode (product a b) =
      ((decode a).1 * (decode b).1 * (radixInverse : Coefficient) -
        (decode a).2 * (decode b).2 * (radixInverse : Coefficient),
       (decode a).1 * (decode b).2 * (radixInverse : Coefficient) +
        (decode a).2 * (decode b).1 * (radixInverse : Coefficient)) := by
  apply Prod.ext
  · change ((Crypto.BlsFp2Mul.subtract (referenceValue a.1 b.1) (referenceValue a.2 b.2) : Nat) :
        Coefficient) = _
    rw [decode_sub _ _ (Crypto.BlsFp2Mul.multiply_bound _ _), decode_mul, decode_mul]
    rfl
  · change (((referenceValue a.1 b.2 + referenceValue a.2 b.1) % modulus : Nat) : Coefficient) = _
    rw [ZMod.natCast_mod, Nat.cast_add, decode_mul, decode_mul]
    rfl

/-- The Karatsuba cross term for canonical Montgomery coefficients. -/
theorem cross_reference (a b c d : Pair) :
    cross a b c d = add (product a d) (product b c) := by
  apply decode_injective (subtract_reduced _ _) (add_reduced _ _)
  rw [decode_subtract _ _ (product_reduced _ _), decode_subtract _ _ (product_reduced _ _), decode_add]
  simp only [decode_product, decode_add]
  apply Prod.ext <;> simp only [Prod.fst, Prod.snd] <;> ring

end Crypto.BlsFp6Mul
