import Reference.P256PointLoad
import Reference.P256ModMul
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

namespace Crypto.P256.PointLoad

open Crypto.P256.ModMul (radix referenceValue)

def montgomery (x : Nat) : Nat := (x * radix) % prime

theorem primePositive : 0 < prime := by decide +kernel

theorem montgomery_range (x : Nat) : montgomery x < prime :=
  Nat.mod_lt _ primePositive

theorem product_range (x y : Nat) : referenceValue prime x y < prime := by
  unfold referenceValue
  apply Int.ofNat_lt.mp
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast Nat.ne_of_gt primePositive))]
  exact Int.emod_lt_of_pos _ (by exact_mod_cast primePositive)

private theorem castMod (x : Nat) : ((x % prime : Nat) : ZMod prime) = x :=
  (ZMod.natCast_eq_natCast_iff' _ _ _).2 (Nat.mod_mod _ _)

private theorem castMontgomery (x : Nat) : (montgomery x : ZMod prime) = (x : ZMod prime) * (radix : ZMod prime) := by
  rw [montgomery, castMod, Nat.cast_mul]

private theorem product_cast (x y : Nat) :
    (referenceValue prime x y : ZMod prime) = (x : ZMod prime) * (y : ZMod prime) * (radix.gcdA prime : ZMod prime) := by
  let product : Int := (x : Int) * (y : Int) * radix.gcdA prime
  have pos : 0 ≤ product % (prime : Int) := Int.emod_nonneg _ (by exact_mod_cast Nat.ne_of_gt primePositive)
  change (((product % (prime : Int)).toNat : Nat) : ZMod prime) = _
  rw [← Int.cast_natCast, Int.toNat_of_nonneg pos]
  have modEq : ((product % (prime : Int) : Int) : ZMod prime) = (product : ZMod prime) :=
    (ZMod.intCast_eq_intCast_iff' _ _ _).2 (Int.emod_emod _ _)
  rw [modEq]
  simp [product]

private theorem radix_unit : (radix : ZMod prime) * (radix.gcdA prime : ZMod prime) = 1 := by
  rw [← Int.cast_natCast, ← Int.cast_mul, ← Int.cast_one]
  exact (ZMod.intCast_eq_intCast_iff' _ _ _).2 (by decide +kernel)

private theorem bounded_congruent {a b : Nat} (aBound : a < prime) (bBound : b < prime)
    (congruence : (a : ZMod prime) = b) : a = b := by
  have eq := (ZMod.natCast_eq_natCast_iff' _ _ _).1 congruence
  simpa only [Nat.mod_eq_of_lt aBound, Nat.mod_eq_of_lt bBound] using eq

theorem montgomery_encode (x : Nat) :
    referenceValue prime x (radix ^ 2 % prime) = montgomery x := by
  apply bounded_congruent (product_range _ _) (montgomery_range _)
  simp only [product_cast, castMontgomery, castMod, Nat.cast_pow]
  calc
    _ = (x : ZMod prime) * (radix : ZMod prime) * ((radix : ZMod prime) * (radix.gcdA prime : ZMod prime)) := by ring
    _ = _ := by rw [radix_unit, mul_one]; simp only [radix, Crypto.P256.ModMul.wordRadix, Nat.cast_pow]

theorem montgomery_product (x y : Nat) :
    referenceValue prime (montgomery x) (montgomery y) = montgomery (x * y) := by
  apply bounded_congruent (product_range _ _) (montgomery_range _)
  simp only [product_cast, castMontgomery, Nat.cast_mul]
  calc
    _ = (x : ZMod prime) * (y : ZMod prime) * (radix : ZMod prime) *
        ((radix : ZMod prime) * (radix.gcdA prime : ZMod prime)) := by ring
    _ = _ := by rw [radix_unit, mul_one]

theorem montgomery_add (x y : Nat) :
    (montgomery x + montgomery y) % prime = montgomery (x + y) := by
  apply bounded_congruent (Nat.mod_lt _ primePositive) (montgomery_range _)
  simp only [castMod, Nat.cast_add, castMontgomery]
  ring

theorem montgomery_subtract (x y : Nat) :
    (montgomery x + prime - montgomery y) % prime = montgomery (x + (prime - y % prime)) := by
  apply bounded_congruent (Nat.mod_lt _ primePositive) (montgomery_range _)
  rw [castMod, Nat.cast_sub (by have := montgomery_range y; omega)]
  simp only [castMontgomery, Nat.cast_add, ZMod.natCast_self, add_zero]
  rw [Nat.cast_sub (Nat.mod_lt y primePositive).le, castMod, ZMod.natCast_self, zero_sub]
  ring

theorem montgomery_injective (x y : Nat) : montgomery x = montgomery y ↔ x % prime = y % prime := by
  constructor
  · intro h
    have units := congrArg (fun a : Nat => (a : ZMod prime) * (radix.gcdA prime : ZMod prime)) h
    change (montgomery x : ZMod prime) * (radix.gcdA prime : ZMod prime) =
      (montgomery y : ZMod prime) * (radix.gcdA prime : ZMod prime) at units
    simp only [castMontgomery, mul_assoc, radix_unit, mul_one] at units
    exact (ZMod.natCast_eq_natCast_iff' _ _ _).1 units
  · intro h
    apply bounded_congruent (montgomery_range _) (montgomery_range _)
    rw [castMontgomery, castMontgomery, (ZMod.natCast_eq_natCast_iff' _ _ _).2 h]

end Crypto.P256.PointLoad

namespace Crypto.P256.PointLoad

open Crypto.P256.ModMul (radix referenceValue)

def squareForCheck (p : Nat) : Nat :=
  let coordinate := referenceValue prime p (radix ^ 2 % prime)
  referenceValue prime coordinate coordinate

def rhsForCheck (x : Nat) : Nat :=
  let coordinate := referenceValue prime x (radix ^ 2 % prime)
  let square := referenceValue prime coordinate coordinate
  let cube := referenceValue prime square coordinate
  let twice := (coordinate + coordinate) % prime
  let thrice := (twice + coordinate) % prime
  let difference := (cube + prime - thrice) % prime
  (difference + montgomery coefficient) % prime

theorem check_montgomery (x y : Nat) : (squareForCheck y == rhsForCheck x) = onCurve x y := by
  unfold squareForCheck rhsForCheck onCurve
  simp only [montgomery_encode, montgomery_product, montgomery_add, montgomery_subtract]
  rw [show y * y = y ^ 2 by ring, show x * x * x = x ^ 3 by ring, show x + x + x = 3 * x by ring]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  exact montgomery_injective _ _

end Crypto.P256.PointLoad
