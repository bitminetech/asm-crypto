import Proofs.ModularAdd.LimbArithmetic
import Proofs.Poly1305.RISCV64Emit

namespace Crypto.P256.ModAdd.RISCV64
open Crypto.Poly1305 (addWord addWord_value addWord_add addWord_result)
open Crypto.Poly1305.RISCV64 (carry_bit_right)

def flagWord (carry : Bool) : Word := BitVec.ofNat 64 carry.toNat

@[simp] theorem flag_value (carry : Bool) : (flagWord carry).toNat = carry.toNat := by
  cases carry <;> decide

private theorem add_carries (a b : Word) (input : Bool) :
    flagWord (addWord a b false).2 ||| flagWord (addWord (a + b) (flagWord input) false).2 =
      flagWord (addWord a b input).2 := by
  have low := addWord_value a b false
  have high := addWord_value (a + b) (BitVec.ofNat 64 input.toNat) false
  have both := addWord_value a b input
  rw [addWord_add] at low high
  rw [addWord_result] at both
  have data : (BitVec.ofNat 64 input.toNat).toNat = input.toNat := flag_value input
  rw [data] at high
  cases lo : (addWord a b false).2 <;>
    cases hi : (addWord (a + b) (BitVec.ofNat 64 input.toNat) false).2 <;>
    cases carry : (addWord a b input).2 <;>
    simp only [flagWord, lo, hi, carry, Bool.toNat_false, Bool.toNat_true, Nat.mul_zero, Nat.mul_one,
      Nat.add_zero] at low high both ⊢
  all_goals first | rfl | (have pos := Crypto.Poly1305.radix_positive; omega)

theorem add_sltu (a b : Word) (input : Bool) :
    let lo := a + b
    let hi := lo + flagWord input
    let carry1 : Word := if lo.toNat < b.toNat then 1#64 else 0#64
    let carry2 : Word := if hi.toNat < (flagWord input).toNat then 1#64 else 0#64
    hi = (addWord a b input).1 ∧ carry1 ||| carry2 = flagWord (addWord a b input).2 := by
  simp only [addWord_result, carry_bit_right]
  exact ⟨rfl, add_carries a b input⟩

private theorem sub_value (a b : Word) (input : Bool) :
    (subWord a b input).1 = a - b - flagWord input := by
  change (addWord a (~~~b) (!input)).1 = a - b - flagWord input
  rw [addWord_result]
  cases input
  · change a + ~~~b + 1#64 = a - b - 0#64
    rw [BitVec.sub_zero, BitVec.add_assoc, ← BitVec.neg_eq_not_add, BitVec.add_neg_eq_sub]
  · change a + ~~~b + 0#64 = a - b - 1#64
    rw [BitVec.add_zero, BitVec.not_eq_neg_add, BitVec.sub_eq_add_neg a b,
      BitVec.sub_eq_add_neg (a + -b) _, BitVec.sub_eq_add_neg (-b) _, BitVec.add_assoc]

theorem sub_sltu (a b : Word) (input : Bool) :
    let lo := a - b
    let hi := lo - flagWord input
    let borrow1 : Word := if a.toNat < b.toNat then 1#64 else 0#64
    let borrow2 : Word := if lo.toNat < (flagWord input).toNat then 1#64 else 0#64
    hi = (subWord a b input).1 ∧ borrow1 ||| borrow2 = flagWord (subWord a b input).2 := by
  refine ⟨(sub_value a b input).symm, ?_⟩
  have lo := subWord_value a b false
  have hi := subWord_value (a - b) (flagWord input) false
  have both := subWord_value a b input
  have underlying (x y : Word) : (subWord x y false).2 = decide (x.toNat < y.toNat) := by
    have value := subWord_value x y false
    have fit := (subWord x y false).1.isLt
    cases flag : (subWord x y false).2
    · rw [flag] at value
      simp only [Bool.toNat_false, Nat.mul_zero, Nat.add_zero] at value
      exact (decide_eq_false_iff_not.mpr (by omega)).symm
    · rw [flag] at value
      simp only [Bool.toNat_true, Bool.toNat_false, Nat.mul_one, Nat.add_zero, B] at value
      exact (decide_eq_true (by omega)).symm
  have asWord (p : Prop) [Decidable p] :
      (if p then 1#64 else 0#64) = flagWord (decide p) := by
    by_cases h : p <;> simp [h, flagWord]
  simp only [asWord, ← underlying]
  rw [sub_value a b false] at lo
  rw [sub_value (a - b) (flagWord input) false] at hi
  rw [sub_value a b input] at both
  simp only [show flagWord false = 0#64 from rfl, BitVec.sub_zero, flag_value] at lo hi
  simp only [flagWord] at hi both ⊢
  have positive : 0 < B := by decide
  cases c1 : (subWord a b false).2 <;> cases c2 : (subWord (a - b) (BitVec.ofNat 64 input.toNat) false).2 <;>
    cases borrow : (subWord a b input).2 <;>
    simp only [c1, c2, borrow, Bool.toNat_false, Bool.toNat_true, Nat.mul_zero, Nat.mul_one, Nat.add_zero,
      flagWord] at lo hi both ⊢
  all_goals first | rfl | omega

theorem select_mask (ordinary reduced : Word) (carry borrow : Bool) :
    ordinary ^^^ ((ordinary ^^^ reduced) &&& (flagWord (decide (carry.toNat < borrow.toNat)) - 1#64)) =
      (if carry.toNat < borrow.toNat then ordinary else reduced) := by
  have full_mask (value : Word) : value &&& 18446744073709551615#64 = value := by bv_kernel
  cases carry <;> cases borrow <;>
    simp [flagWord, full_mask, ← BitVec.xor_assoc]

end Crypto.P256.ModAdd.RISCV64
