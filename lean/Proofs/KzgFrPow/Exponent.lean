import Reference.KzgFrPow
import Proofs.KzgFrInverse.PowBits
import EthLib.Base.Proofs.ByteOrder

set_option autoImplicit false

namespace Crypto.Kzg.FrPow

open Crypto.Kzg.FrSub (ScalarBytes)
open Crypto.Kzg.FrInverse (appendBit bitsFromHigh)
open EthLib.Base.ByteOrder (ofLE_lt)

theorem exponent_fits (e : ScalarBytes) : exponentValue e < 2 ^ 256 :=
  ofLE_lt e

def limb (e index : Nat) : BitVec 64 := BitVec.ofNat 64 (e >>> (64 * index))

theorem limb_bit (e i : Nat) :
    (limb e (i / 64)).getLsbD (i % 64) = e.testBit i := by
  have bound := Nat.mod_lt i (by decide : 0 < 64)
  simp only [limb, BitVec.getLsbD_ofNat, bound, decide_true, Bool.true_and, Nat.testBit_shiftRight]
  rw [Nat.add_comm (64 * (i / 64)), Nat.mod_add_div]

private theorem low_high (e n : Nat) :
    e % 2 ^ (n + 1) = e % 2 ^ n + 2 ^ n * (e.testBit n).toNat := by
  have low : e % 2 ^ (n + 1) % 2 ^ n = e % 2 ^ n :=
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (Nat.le_succ n))
  have high : e % 2 ^ (n + 1) / 2 ^ n = (e.testBit n).toNat := by
    rw [Nat.pow_succ, Nat.mod_mul_right_div_self, Nat.toNat_testBit]
  have value := Nat.mod_add_div (e % 2 ^ (n + 1)) (2 ^ n)
  rw [low, high] at value
  exact value.symm

theorem fold_bits (e n initial : Nat) :
    (bitsFromHigh e n).foldl appendBit initial = initial * 2 ^ n + e % 2 ^ n := by
  induction n generalizing initial with
  | zero => simp [bitsFromHigh, Nat.mod_one]
  | succ n ih =>
    rw [bitsFromHigh, List.foldl_cons, ih, low_high, appendBit, Nat.pow_succ]
    ring

/-- The number of rounds after leading zero bits have been skipped. -/
def rounds (e : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => if e.testBit n then n + 1 else rounds e n

theorem rounds_le (e n : Nat) : rounds e n ≤ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rounds]
    split
    · exact Nat.le_refl _
    · exact ih.trans (Nat.le_succ n)

theorem rounds_value (e n : Nat) : e % 2 ^ (rounds e n) = e % 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold rounds
    cases bit : e.testBit n
    · rw [if_neg (by simp [bit]), ih, low_high, bit, Bool.toNat_false, Nat.mul_zero, Nat.add_zero]
    · simp only [if_true]

theorem scan_value (e : Nat) (fits : e < 2 ^ 256) : e % 2 ^ (rounds e 256) = e :=
  (rounds_value e 256).trans (Nat.mod_eq_of_lt fits)

theorem scanned_bits (e : Nat) (fits : e < 2 ^ 256) :
    (bitsFromHigh e (rounds e 256)).foldl appendBit 0 = e := by
  rw [fold_bits, Nat.zero_mul, Nat.zero_add, scan_value e fits]

end Crypto.Kzg.FrPow
