import Proofs.Curve25519Sub.Limbs

namespace Crypto.Curve25519Sub

open Crypto.X25519.Add (Word Words B mask38)
open Crypto.Reference.Curve25519Sub (foldedDifference wordBound)

def subLastBorrow38 (x : Words × Bool) : Words :=
  { x.1 with low := x.1.low - mask38 x.2 }

theorem last_borrow_value (x : Words × Bool)
    (highWhenBorrowed : x.2 = true → wordBound - 38 ≤ x.1.value) :
    (subLastBorrow38 x).value + 38 * x.2.toNat = x.1.value := by
  have lowEnough : (mask38 x.2).toNat ≤ x.1.low.toNat := by
    cases h : x.2
    · simp [h]
    · have hwide := highWhenBorrowed h
      have ml := x.1.midLow.isLt
      have mh := x.1.midHigh.isLt
      have hi := x.1.high.isLt
      simp only [wordBound, Words.value, B, Nat.reducePow] at hwide
      simp only [h, Crypto.X25519.Add.mask38_value, Bool.toNat_true, Nat.mul_one]
      omega
  have aligned : mask38 x.2 ≤ x.1.low := lowEnough
  have low := BitVec.toNat_sub_of_le aligned
  simp only [subLastBorrow38, Words.value, low, Crypto.X25519.Add.mask38_value] at *
  omega

theorem last_input_bound (x : Words × Bool) (borrow : (subBorrow38 x).2 = true) :
    wordBound - 38 ≤ (subBorrow38 x).1.value := by
  have value := subBorrow38_value x
  simp only [borrow, Bool.toNat_true, Nat.mul_one] at value
  cases h : x.2 <;> simp [h] at value <;> omega

theorem last_borrow_agrees (x : Words × Bool)
    (highWhenBorrowed : x.2 = true → wordBound - 38 ≤ x.1.value) :
    (subLastBorrow38 x).value = (subBorrow38 x).1.value := by
  have last := last_borrow_value x highWhenBorrowed
  have next := subBorrow38_value x
  have lt := (subBorrow38 x).1.value_lt
  change (subBorrow38 x).1.value < wordBound at lt
  cases h : (subBorrow38 x).2
  · simp [h] at next
    omega
  · simp [h] at next
    omega

theorem final_arithmetic (a b : Words) :
    (subLastBorrow38 (subBorrow38 (subLimbs a b))).value =
      foldedDifference a.value b.value := by
  let initial := subLimbs a b
  let first := subBorrow38 initial
  have initialEq := subLimbs_value a b
  have firstEq := subBorrow38_value initial
  have lastEq := last_borrow_value first (last_input_bound initial)
  have initialBound : initial.1.value < wordBound := initial.1.value_lt
  have firstBound : first.1.value < wordBound := first.1.value_lt
  have aBound : a.value < wordBound := a.value_lt
  have bBound : b.value < wordBound := b.value_lt
  have space : 76 < wordBound := by decide
  change initial.1.value + b.value = a.value + wordBound * initial.2.toNat at initialEq
  change first.1.value + 38 * initial.2.toNat = initial.1.value + wordBound * first.2.toNat at firstEq
  change (subLastBorrow38 first).value = _
  cases h0 : initial.2 <;> cases h1 : first.2 <;> simp [h0, h1] at initialEq firstEq lastEq
  · have ordered : b.value ≤ a.value := by omega
    simp [foldedDifference, ordered]
    omega
  · omega
  · have ordered : ¬b.value ≤ a.value := by omega
    have once : b.value - a.value ≤ wordBound - 38 := by omega
    simp [foldedDifference, ordered, once]
    omega
  · have ordered : ¬b.value ≤ a.value := by omega
    have once : ¬b.value - a.value ≤ wordBound - 38 := by omega
    simp [foldedDifference, ordered, once]
    omega

end Crypto.Curve25519Sub
