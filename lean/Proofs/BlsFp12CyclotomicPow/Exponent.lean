import Reference.BlsFp12CyclotomicPow
import Proofs.BlsFp12CyclotomicSquare.Correctness

namespace Crypto.BlsFp12CyclotomicPow

open Crypto.BlsFp12CyclotomicSquare (InSubgroup ethlib_cyclotomic_square_correct)
open EthLib.Cryptography.Bls (Fp12)

/-- The hard part of final exponentiation also reaches zero on zero input. -/
def ValidBase (a : Fp12) : Prop := a = 0 ∨ InSubgroup a

theorem subgroup_powers (base : Fp12) (member : ValidBase base) (n : Nat) :
    ValidBase (base ^ n) := by
  rcases member with rfl | member
  · cases n with
    | zero => exact Or.inr (by simp [InSubgroup])
    | succ n => exact Or.inl (zero_pow (by omega))
  right
  unfold InSubgroup at *
  rw [← pow_mul, Nat.mul_comm n, pow_mul, member, one_pow]

theorem square_correct (a : Fp12) (member : ValidBase a) :
    a.cyclotomicSquare = a * a := by
  rcases member with rfl | h
  · apply Fp12.ext <;> apply EthLib.Cryptography.Bls.Fp6.ext <;>
      simp [Fp12.cyclotomicSquare, EthLib.Cryptography.Bls.Fp2.mulByOnePlusI_eq]
  exact ethlib_cyclotomic_square_correct _ h

def highBits (exponent : BitVec 64) (low : Nat) : Nat := exponent.toNat / 2 ^ low

theorem prefix_next (exponent : BitVec 64) (low : Nat) :
    highBits exponent low = 2 * highBits exponent (low + 1) + (exponent.getLsbD low).toNat := by
  change exponent.toNat / 2 ^ low =
    2 * (exponent.toNat / 2 ^ (low + 1)) + (exponent.toNat.testBit low).toNat
  rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, Nat.testBit_eq_decide_div_mod_eq]
  let x := exponent.toNat / 2 ^ low
  change x = 2 * (x / 2) + (decide (x % 2 = 1)).toNat
  by_cases h : x % 2 = 1
  · simp only [h, decide_true, Bool.toNat_true]
    omega
  · simp only [h, decide_false, Bool.toNat_false]
    omega

theorem prefix_zero (exponent : BitVec 64) : highBits exponent 0 = exponent.toNat := by
  simp [highBits]

def topBit (exponent : BitVec 64) : Nat := exponent.toNat.log2

theorem top_bounds (exponent : BitVec 64) (nonzero : exponent ≠ 0#64) :
    2 ^ (topBit exponent) ≤ exponent.toNat ∧ exponent.toNat < 2 ^ (topBit exponent + 1) := by
  have pos : 0 < exponent.toNat := Nat.pos_of_ne_zero (fun h => nonzero (BitVec.eq_of_toNat_eq h))
  exact (Nat.log2_eq_iff (Nat.ne_of_gt pos)).mp rfl

theorem top_in_word (exponent : BitVec 64) (nonzero : exponent ≠ 0#64) :
    topBit exponent < 64 := by
  obtain ⟨min, _⟩ := top_bounds exponent nonzero
  by_contra! overflow
  have below := Nat.pow_le_pow_right (by decide : 0 < 2) overflow
  have limit := exponent.isLt
  omega

theorem prefix_top (exponent : BitVec 64) (nonzero : exponent ≠ 0#64) :
    highBits exponent (topBit exponent) = 1 := by
  obtain ⟨min, max⟩ := top_bounds exponent nonzero
  have positive := Nat.two_pow_pos (topBit exponent)
  rw [Nat.pow_succ] at max
  unfold highBits
  have lower : 1 ≤ exponent.toNat / 2 ^ topBit exponent :=
    (Nat.le_div_iff_mul_le positive).mpr (by simpa using min)
  have upper : exponent.toNat / 2 ^ topBit exponent < 2 :=
    (Nat.div_lt_iff_lt_mul positive).mpr (by simpa [Nat.mul_comm] using max)
  omega

def round (base acc : Fp12) (set : Bool) : Fp12 :=
  let squared := acc.cyclotomicSquare
  if set then squared * base else squared

/-- The single left-to-right arithmetic transition used by each native loop. -/
theorem round_correct (base : Fp12) (member : ValidBase base) (exponent : BitVec 64) (low : Nat) :
    round base (base ^ highBits exponent (low + 1)) (exponent.getLsbD low) =
      base ^ highBits exponent low := by
  unfold round
  rw [square_correct _ (subgroup_powers base member _), prefix_next exponent low,
    pow_add, Nat.mul_comm 2, pow_mul, pow_two]
  cases exponent.getLsbD low <;> simp

def runLowBits (base acc : Fp12) (exponent : BitVec 64) : Nat → Fp12
  | 0 => acc
  | low+1 => runLowBits base (round base acc (exponent.getLsbD low)) exponent low

theorem run_low_bits_correct (base : Fp12) (member : ValidBase base) (exponent : BitVec 64) (n : Nat) :
    runLowBits base (base ^ highBits exponent n) exponent n = base ^ exponent.toNat := by
  induction n with
  | zero => simp only [runLowBits, prefix_zero]
  | succ n ih =>
    rw [runLowBits, round_correct base member, ih]

theorem scan_correct (base : Fp12) (member : ValidBase base) (exponent : BitVec 64) :
    (if exponent = 0 then 1 else runLowBits base base exponent (topBit exponent)) = base ^ exponent.toNat := by
  by_cases h : exponent = 0
  · simp [h]
  · rw [if_neg h]
    simpa only [prefix_top exponent h, pow_one] using run_low_bits_correct base member exponent (topBit exponent)

#print axioms scan_correct

end Crypto.BlsFp12CyclotomicPow
