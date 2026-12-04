import Reference.X25519AddField

namespace Crypto.Ed25519.Freeze

open EthLib.Base.ByteOrder (ofLE)
open Crypto.X25519.Add (FieldElement modulus wordBound)

def reference (input : FieldElement) : Nat := ofLE input % modulus

def Canonical (input result : FieldElement) : Prop :=
  ofLE result = reference input

private abbrev radix : Nat := 2 ^ 255

def foldTop (n : Nat) : Nat := n % radix + 19 * (n / radix)

def reduce (n : Nat) : Nat :=
  let folded := foldTop (foldTop n)
  let moved := folded + 19
  if radix ≤ moved then moved % radix else folded

theorem foldTop_residue (n : Nat) : foldTop n % modulus = n % modulus := by
  have modulus_step : radix = 19 + modulus := by decide
  have h : foldTop n + modulus * (n / radix) = n := by
    calc
      _ = n % radix + (19 + modulus) * (n / radix) := by
        unfold foldTop
        rw [Nat.add_mul]
        ac_rfl
      _ = n % radix + radix * (n / radix) := by
        exact congrArg (fun m => n % radix + m * (n / radix)) modulus_step.symm
      _ = n := Nat.mod_add_div n radix
  conv => rhs; rw [← h]
  exact (Nat.add_mul_mod_self_left _ _ _).symm

theorem foldTop_twice_bound (n : Nat) (bound : n < wordBound) :
    foldTop (foldTop n) < radix := by
  have nHalf : n < radix * 2 := bound
  have low := Nat.mod_lt n (by decide : 0 < radix)
  have top : n / radix < 2 := (Nat.div_lt_iff_lt_mul (by decide : 0 < radix)).2 (by omega)
  have first : foldTop n < radix + 19 := by
    unfold foldTop
    omega
  by_cases below : foldTop n < radix
  · change foldTop n % radix + 19 * (foldTop n / radix) < radix
    simpa only [Nat.mod_eq_of_lt below, Nat.div_eq_of_lt below,
      Nat.mul_zero, Nat.add_zero] using below
  · have h : radix ≤ foldTop n := Nat.le_of_not_gt below
    have largeRadix : 38 < radix := by decide
    have small : foldTop n < radix * 2 := by omega
    have topOne : foldTop n / radix = 1 := by
      apply Nat.div_eq_of_lt_le
      · simpa using h
      · simpa using small
    have split := Nat.mod_add_div (foldTop n) radix
    rw [topOne, Nat.mul_one] at split
    change foldTop n % radix + 19 * (foldTop n / radix) < radix
    rw [topOne]
    omega

theorem reduce_eq_modulus (n : Nat) (bound : n < wordBound) :
    reduce n = n % modulus := by
  let folded := foldTop (foldTop n)
  have small : folded < radix := foldTop_twice_bound n bound
  have residue : folded % modulus = n % modulus := by
    dsimp only [folded]
    rw [foldTop_residue, foldTop_residue]
  have modulus_step : radix = modulus + 19 := by decide
  have wideModulus : 19 < modulus := by decide
  have start : folded + 19 < radix * 2 := by omega
  have final_lt : folded < modulus * 2 := by omega
  change (if radix ≤ folded + 19 then (folded + 19) % radix else folded) = n % modulus
  split
  · rename_i h
    have top : (folded + 19) / radix = 1 := by
      apply Nat.div_eq_of_lt_le
      · simpa using h
      · simpa using start
    have modTop := Nat.mod_add_div (folded + 19) radix
    rw [top, Nat.mul_one] at modTop
    have k : modulus ≤ folded := by omega
    have div : folded / modulus = 1 := by
      apply Nat.div_eq_of_lt_le
      · simpa using k
      · simpa using final_lt
    have modFolded := Nat.mod_add_div folded modulus
    rw [div, Nat.mul_one] at modFolded
    omega
  · rename_i h
    have k : folded < modulus := by omega
    rw [← residue, Nat.mod_eq_of_lt k]

theorem canonical_of_reduced (input result : FieldElement)
    (readback : ofLE result = reduce (ofLE input)) : Canonical input result := by
  have bound : ofLE input < wordBound := EthLib.Base.ByteOrder.ofLE_lt input
  exact readback.trans (reduce_eq_modulus _ bound)

end Crypto.Ed25519.Freeze
