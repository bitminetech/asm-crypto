import Reference.Ed25519ScalarReduce
import Reference.P256ModMul
import Reference.ModularAdd
import Proofs.X25519Add.FieldLayout
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

namespace Crypto.Ed25519.ScalarReduce

open EthLib.Base.ByteOrder (ofLE toLE)
open Crypto.P256.ModMul (radix referenceValue)

def reduceLimbs (lo hi : Nat) : Nat :=
  let low := referenceValue order lo (radix ^ 2 % order)
  let high := referenceValue order hi (radix ^ 3 % order)
  referenceValue order ((low + high) % order) 1

private theorem orderPositive : 0 < order := by decide +kernel

theorem montgomeryBound (a b : Nat) : referenceValue order a b < order := by
  unfold referenceValue
  apply Int.ofNat_lt.mp
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast Nat.ne_of_gt orderPositive))]
  exact Int.emod_lt_of_pos _ (by exact_mod_cast orderPositive)

private theorem orderRadix : order < radix := by decide +kernel

private theorem castMontgomery (left right : Nat) :
    (referenceValue order left right : ZMod order) =
      (left : ZMod order) * (right : ZMod order) * (radix.gcdA order : ZMod order) := by
  let product : Int := (left : Int) * (right : Int) * radix.gcdA order
  have nonnegative : 0 ≤ product % (order : Int) :=
    Int.emod_nonneg _ (by exact_mod_cast Nat.ne_of_gt orderPositive)
  change (((product % (order : Int)).toNat : Nat) : ZMod order) = _
  rw [← Int.cast_natCast, Int.toNat_of_nonneg nonnegative]
  have congruent : ((product % (order : Int) : Int) : ZMod order) = (product : ZMod order) :=
    (ZMod.intCast_eq_intCast_iff' _ _ _).2 (Int.emod_emod _ _)
  rw [congruent]
  simp [product]

private theorem castMod (value : Nat) : ((value % order : Nat) : ZMod order) = (value : ZMod order) :=
  (ZMod.natCast_eq_natCast_iff' _ _ _).2 (Nat.mod_mod _ _)

private theorem inverse : (radix : ZMod order) * (radix.gcdA order : ZMod order) = 1 := by
  rw [← Int.cast_natCast, ← Int.cast_mul, ← Int.cast_one]
  exact (ZMod.intCast_eq_intCast_iff' _ _ _).2 (by decide +kernel)

theorem reduceLimbs_eq (lo hi : Nat) : reduceLimbs lo hi = (lo + radix * hi) % order := by
  have bound : reduceLimbs lo hi < order := montgomeryBound _ _
  have castEqual : (reduceLimbs lo hi : ZMod order) = (lo + radix * hi : Nat) := by
    simp only [reduceLimbs, castMontgomery, castMod, Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_one, mul_one]
    let r : ZMod order := (radix : ZMod order)
    let i : ZMod order := (radix.gcdA order : ZMod order)
    change ((lo : ZMod order) * r ^ 2 * i + (hi : ZMod order) * r ^ 3 * i) * i = lo + r * hi
    calc
      _ = ((lo : ZMod order) + r * hi) * (r * i)^2 := by ring
      _ = _ := by rw [show r * i = 1 from inverse]; ring
  have res := (ZMod.natCast_eq_natCast_iff' _ _ _).1 castEqual
  simpa only [Nat.mod_eq_of_lt bound] using res

theorem reference_append (lo hi : Vector UInt8 32) :
    reference (lo ++ hi) = toLE 32 (reduceLimbs (ofLE lo) (ofLE hi)) := by
  rw [reference, Crypto.X25519.Add.ofLE_append, reduceLimbs_eq]
  rfl

private theorem readEncoded {n : Nat} (safe : n < radix) : ofLE (toLE 32 n) = n := by
  exact (EthLib.Base.ByteOrder.ofLE_toLE 32 n).trans (Nat.mod_eq_of_lt safe)

theorem threeMontgomeryCalls (lo hi : Vector UInt8 32) :
    let m := toLE 32 order
    let low := Crypto.P256.ModMul.referenceBytes m lo (toLE 32 (radix ^ 2 % order))
    let high := Crypto.P256.ModMul.referenceBytes m hi (toLE 32 (radix ^ 3 % order))
    let sum := Crypto.P256.ModAdd.referenceBytes low high m
    Crypto.P256.ModMul.referenceBytes m sum (toLE 32 1) = reference (lo ++ hi) := by
  have low : radix ^ 2 % order < radix :=
    (Nat.mod_lt _ orderPositive).trans orderRadix
  have high : radix ^ 3 % order < radix :=
    (Nat.mod_lt _ orderPositive).trans orderRadix
  have one : 1 < radix := by decide +kernel
  simp only [Crypto.P256.ModMul.referenceBytes, Crypto.P256.ModAdd.referenceBytes,
    readEncoded orderRadix, readEncoded low, readEncoded high, readEncoded one]
  have packedLow := readEncoded ((montgomeryBound (ofLE lo) (radix ^ 2 % order)).trans orderRadix)
  have packedHigh := readEncoded ((montgomeryBound (ofLE hi) (radix ^ 3 % order)).trans orderRadix)
  simp only [packedLow, packedHigh]
  rw [readEncoded ((Nat.mod_lt _ orderPositive).trans orderRadix), reference_append]
  rfl

end Crypto.Ed25519.ScalarReduce
