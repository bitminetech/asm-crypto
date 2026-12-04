import Proofs.X25519Add.Limbs
import Reference.Curve25519Sub

namespace Crypto.Curve25519Sub

open Crypto.X25519.Add (Word Words B mask38)
open Crypto.Reference.Curve25519Sub (foldedDifference wordBound)

/-- A word subtraction with borrow, including the case where the subtrahend
    and incoming borrow sum to the radix. -/
def subWord (a b : Word) (borrow : Bool) : Word × Bool :=
  (a - b - BitVec.ofNat 64 borrow.toNat, decide (a.toNat < b.toNat + borrow.toNat))

private theorem borrowNat_lt (borrow : Bool) : borrow.toNat < B := by
  cases borrow <;> decide

theorem subWord_value (a b : Word) (borrow : Bool) :
    (subWord a b borrow).1.toNat + b.toNat + borrow.toNat =
      a.toNat + B * (subWord a b borrow).2.toNat := by
  have ha := a.isLt
  have hb := b.isLt
  have carryBound : borrow.toNat ≤ 1 := by cases borrow <;> decide
  let one := BitVec.ofNat 64 borrow.toNat
  have hone : one.toNat = borrow.toNat := by
    change borrow.toNat % B = borrow.toNat
    exact Nat.mod_eq_of_lt (borrowNat_lt borrow)
  change ((a - b) - one).toNat + b.toNat + borrow.toNat =
    a.toNat + B * (decide (a.toNat < b.toNat + borrow.toNat)).toNat
  by_cases hab : a.toNat < b.toNat
  · have hlt : a < b := hab
    have first := BitVec.toNat_sub_of_lt hlt
    have hnext : one ≤ a - b := by
      change one.toNat ≤ (a - b).toNat
      rw [hone, first]
      cases borrow <;> simp_all <;> omega
    have overall : a.toNat < b.toNat + borrow.toNat := by omega
    rw [BitVec.toNat_sub_of_le hnext, hone, first]
    simp only [overall, decide_true, Bool.toNat_true, Nat.mul_one, B, Nat.reducePow]
    omega
  · have hle : b ≤ a := by exact Nat.le_of_not_gt hab
    have first := BitVec.toNat_sub_of_le hle
    by_cases out : a.toNat < b.toNat + borrow.toNat
    · have hnext : a - b < one := by
        change (a - b).toNat < one.toNat
        rw [hone, first]
        omega
      rw [BitVec.toNat_sub_of_lt hnext, hone, first]
      simp only [out, decide_true, Bool.toNat_true, Nat.mul_one, B, Nat.reducePow]
      omega
    · have hnext : one ≤ a - b := by
        change one.toNat ≤ (a - b).toNat
        rw [hone, first]
        omega
      rw [BitVec.toNat_sub_of_le hnext, hone, first]
      simp only [out, decide_false, Bool.toNat_false, Nat.mul_zero, Nat.add_zero]
      omega

def subLimbs (a b : Words) : Words × Bool :=
  let low := subWord a.low b.low false
  let midLow := subWord a.midLow b.midLow low.2
  let midHigh := subWord a.midHigh b.midHigh midLow.2
  let high := subWord a.high b.high midHigh.2
  (⟨low.1, midLow.1, midHigh.1, high.1⟩, high.2)

theorem subLimbs_value (a b : Words) :
    (subLimbs a b).1.value + b.value =
      a.value + wordBound * (subLimbs a b).2.toNat := by
  let low := subWord a.low b.low false
  let midLow := subWord a.midLow b.midLow low.2
  let midHigh := subWord a.midHigh b.midHigh midLow.2
  let high := subWord a.high b.high midHigh.2
  have h0 := subWord_value a.low b.low false
  have h1 := subWord_value a.midLow b.midLow low.2
  have h2 := subWord_value a.midHigh b.midHigh midLow.2
  have h3 := subWord_value a.high b.high midHigh.2
  change low.1.toNat + B * midLow.1.toNat + B ^ 2 * midHigh.1.toNat + B ^ 3 * high.1.toNat +
      b.value = a.value + B ^ 4 * high.2.toNat
  change low.1.toNat + b.low.toNat + false.toNat = a.low.toNat + B * low.2.toNat at h0
  change midLow.1.toNat + b.midLow.toNat + low.2.toNat = a.midLow.toNat + B * midLow.2.toNat at h1
  change midHigh.1.toNat + b.midHigh.toNat + midLow.2.toNat = a.midHigh.toNat + B * midHigh.2.toNat at h2
  change high.1.toNat + b.high.toNat + midHigh.2.toNat = a.high.toNat + B * high.2.toNat at h3
  simp only [Words.value, B, Bool.toNat_false, Nat.add_zero, Nat.reducePow] at h0 h1 h2 h3 ⊢
  omega

def subBorrow38 (x : Words × Bool) : Words × Bool :=
  subLimbs x.1 ⟨mask38 x.2, 0, 0, 0⟩

theorem subBorrow38_value (x : Words × Bool) :
    (subBorrow38 x).1.value + 38 * x.2.toNat =
      x.1.value + wordBound * (subBorrow38 x).2.toNat := by
  simpa [subBorrow38, Words.value] using
    (subLimbs_value x.1 ⟨mask38 x.2, 0, 0, 0⟩)

end Crypto.Curve25519Sub
