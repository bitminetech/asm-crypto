import Reference.KzgBitReversal

namespace Crypto.KzgBitReversal

/-- The natural-number value accumulated by reversing the low bits one at a time. -/
def reverseLow : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, source => 2 ^ n * (source % 2) + reverseLow n (source / 2)

theorem reverseLow_bound (n source : Nat) : reverseLow n source < 2 ^ n := by
  induction n generalizing source with
  | zero => simp [reverseLow]
  | succ n ih =>
    have lower := ih (source / 2)
    rcases show source % 2 = 0 ∨ source % 2 = 1 by omega with zero | one
    · simp only [reverseLow, zero, Nat.mul_zero, Nat.zero_add, Nat.pow_succ]
      omega
    · simp only [reverseLow, one, Nat.mul_one, Nat.pow_succ]
      omega

private theorem testBit_div_two (source j : Nat) :
    (source / 2).testBit j = source.testBit (j + 1) := by
  rw [← show source >>> 1 = source / 2 by simp [Nat.shiftRight_eq_div_pow],
    Nat.testBit_shiftRight, Nat.add_comm]

theorem reverseLow_bit (n source j : Nat) :
    (reverseLow n source).testBit j = (decide (j < n) && source.testBit (n - 1 - j)) := by
  induction n generalizing source j with
  | zero => simp [reverseLow]
  | succ n ih =>
    rw [reverseLow, Nat.testBit_two_pow_mul_add _ (reverseLow_bound n _) j]
    by_cases below : j < n
    · simp only [below, if_true, ih, testBit_div_two, decide_true, Bool.true_and]
      have inside : j < n + 1 := by omega
      simp only [inside, decide_true, Bool.true_and]
      congr
      omega
    · by_cases top : j = n
      · subst j
        simp [Nat.testBit_mod_two_pow]
      · have above : n + 1 ≤ j := by omega
        have notInside : ¬j < n + 1 := by omega
        have away : ¬j - n < 1 := by omega
        have bound : source % 2 < 2 ^ (j - n) := by
          have start : source % 2 < 2 ^ 1 := Nat.mod_lt _ (by decide)
          exact Nat.lt_of_lt_of_le start (Nat.pow_le_pow_right (by decide) (by omega))
        simp [below, notInside, Nat.testBit_lt_two_pow bound]

theorem reverseLow_reference (bits : Nat) (i : Index bits) :
    reverseLow bits i.val = (reversed bits i).val := by
  apply Nat.eq_of_testBit_eq
  intro j
  unfold reversed
  rw [reverseLow_bit]
  change _ = ((BitVec.ofNat bits i.val).reverse.getLsbD j)
  rw [BitVec.getLsbD_reverse, BitVec.getMsbD_eq_getLsbD, BitVec.getLsbD_ofNat]
  by_cases inside : j < bits
  · have bit : bits - 1 - j < bits := by omega
    simp [inside, bit]
  · simp [inside]

/-- Index-reversal loop with the same initial accumulator as the two scalar loops. -/
def reverseLoop : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | n + 1, source, acc => reverseLoop n (source / 2) (2 * acc + source % 2)

theorem reverseLoop_formula (n source acc : Nat) :
    reverseLoop n source acc = 2 ^ n * acc + reverseLow n source := by
  induction n generalizing source acc with
  | zero => simp [reverseLoop, reverseLow]
  | succ n ih =>
    simp only [reverseLoop, reverseLow, Nat.pow_succ, ih, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]

@[simp] theorem reverseLoop_reference (bits : Nat) (i : Index bits) :
    reverseLoop bits i.val 0 = (reversed bits i).val := by
  rw [reverseLoop_formula, Nat.mul_zero, Nat.zero_add, reverseLow_reference]

end Crypto.KzgBitReversal
