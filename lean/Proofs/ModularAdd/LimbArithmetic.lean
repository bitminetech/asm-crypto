import Proofs.Poly1305.Words

namespace Crypto.P256.ModAdd

open Crypto.Poly1305 (addWord addWord_value)
abbrev Word := BitVec 64
abbrev B : Nat := 2 ^ 64

structure Words where
  low : Word
  midLow : Word
  midHigh : Word
  high : Word

/-- Four little-endian limbs as the natural number read by the reference. -/
def Words.value (a : Words) : Nat :=
  a.low.toNat + B * a.midLow.toNat + B ^ 2 * a.midHigh.toNat + B ^ 3 * a.high.toNat

theorem Words.value_lt (a : Words) : a.value < B ^ 4 := by
  have l := a.low.isLt
  have ml := a.midLow.isLt
  have mh := a.midHigh.isLt
  have h := a.high.isLt
  simp only [Words.value, B, Nat.reducePow] at *
  omega

def addLimbs (a b : Words) : Words × Bool :=
  let low := addWord a.low b.low false
  let midLow := addWord a.midLow b.midLow low.2
  let midHigh := addWord a.midHigh b.midHigh midLow.2
  let high := addWord a.high b.high midHigh.2
  (⟨low.1, midLow.1, midHigh.1, high.1⟩, high.2)

theorem addLimbs_value (a b : Words) :
    (addLimbs a b).1.value + B ^ 4 * (addLimbs a b).2.toNat = a.value + b.value := by
  let low := addWord a.low b.low false
  let midLow := addWord a.midLow b.midLow low.2
  let midHigh := addWord a.midHigh b.midHigh midLow.2
  let high := addWord a.high b.high midHigh.2
  have h0 : low.1.toNat + B * low.2.toNat = a.low.toNat + b.low.toNat := addWord_value a.low b.low false
  have h1 : midLow.1.toNat + B * midLow.2.toNat = a.midLow.toNat + b.midLow.toNat + low.2.toNat :=
    addWord_value a.midLow b.midLow low.2
  have h2 : midHigh.1.toNat + B * midHigh.2.toNat = a.midHigh.toNat + b.midHigh.toNat + midLow.2.toNat :=
    addWord_value a.midHigh b.midHigh midLow.2
  have h3 : high.1.toNat + B * high.2.toNat = a.high.toNat + b.high.toNat + midHigh.2.toNat :=
    addWord_value a.high b.high midHigh.2
  change low.1.toNat + B * midLow.1.toNat + B ^ 2 * midHigh.1.toNat + B ^ 3 * high.1.toNat + B ^ 4 * high.2.toNat = _
  simp only [Words.value, B, Nat.reducePow] at h0 h1 h2 h3 ⊢
  omega

def subWord (a b : Word) (borrow : Bool) : Word × Bool :=
  let sum := addWord a (~~~b) (!borrow)
  (sum.1, !sum.2)

private theorem complement_bit (b : Bool) : b.toNat + (!b).toNat = 1 := by cases b <;> decide

theorem subWord_value (a b : Word) (borrow : Bool) :
    (subWord a b borrow).1.toNat + b.toNat + borrow.toNat = a.toNat + B * (subWord a b borrow).2.toNat := by
  let sum := addWord a (~~~b) (!borrow)
  have value : sum.1.toNat + B * sum.2.toNat = a.toNat + (~~~b).toNat + (!borrow).toNat :=
    addWord_value _ _ _
  have carry := complement_bit sum.2
  have bit := complement_bit borrow
  have bound := b.isLt
  change sum.1.toNat + b.toNat + borrow.toNat = a.toNat + B * (!sum.2).toNat
  rw [BitVec.toNat_not] at value
  simp only [B, Nat.reducePow] at value bound ⊢
  omega

def subLimbs (a b : Words) : Words × Bool :=
  let low := subWord a.low b.low false
  let midLow := subWord a.midLow b.midLow low.2
  let midHigh := subWord a.midHigh b.midHigh midLow.2
  let high := subWord a.high b.high midHigh.2
  (⟨low.1, midLow.1, midHigh.1, high.1⟩, high.2)

theorem subLimbs_value (a b : Words) :
    (subLimbs a b).1.value + b.value = a.value + B ^ 4 * (subLimbs a b).2.toNat := by
  let low := subWord a.low b.low false
  let midLow := subWord a.midLow b.midLow low.2
  let midHigh := subWord a.midHigh b.midHigh midLow.2
  let high := subWord a.high b.high midHigh.2
  have h0 : low.1.toNat + b.low.toNat = a.low.toNat + B * low.2.toNat := subWord_value a.low b.low false
  have h1 : midLow.1.toNat + b.midLow.toNat + low.2.toNat = a.midLow.toNat + B * midLow.2.toNat :=
    subWord_value a.midLow b.midLow low.2
  have h2 : midHigh.1.toNat + b.midHigh.toNat + midLow.2.toNat = a.midHigh.toNat + B * midHigh.2.toNat :=
    subWord_value a.midHigh b.midHigh midLow.2
  have h3 : high.1.toNat + b.high.toNat + midHigh.2.toNat = a.high.toNat + B * high.2.toNat :=
    subWord_value a.high b.high midHigh.2
  change low.1.toNat + B * midLow.1.toNat + B ^ 2 * midHigh.1.toNat + B ^ 3 * high.1.toNat + b.value =
    a.value + B ^ 4 * high.2.toNat
  simp only [Words.value, B, Nat.reducePow] at h0 h1 h2 h3 ⊢
  omega

/-- The upper carry and borrow decide whether the widened subtraction wraps. -/
def selectLimbs (a b m : Words) : Words :=
  let sum := addLimbs a b
  let reduced := subLimbs sum.1 m
  if sum.2.toNat < reduced.2.toNat then sum.1 else reduced.1

theorem selectLimbs_value (a b m : Words) (aBound : a.value < m.value) (bBound : b.value < m.value) :
    (selectLimbs a b m).value = (a.value + b.value) % m.value := by
  let sum := addLimbs a b
  let reduced := subLimbs sum.1 m
  have aEq : sum.1.value + B ^ 4 * sum.2.toNat = a.value + b.value := addLimbs_value a b
  have sEq : reduced.1.value + m.value = sum.1.value + B ^ 4 * reduced.2.toNat := subLimbs_value sum.1 m
  have sFit := sum.1.value_lt
  have rFit := reduced.1.value_lt
  have mFit := m.value_lt
  change (if sum.2.toNat < reduced.2.toNat then sum.1 else reduced.1).value = _
  cases carry : sum.2 <;> cases borrow : reduced.2 <;>
    simp only [carry, borrow, Bool.toNat_true, Bool.toNat_false, Nat.mul_zero, Nat.mul_one] at aEq sEq ⊢
  all_goals simp only [Nat.reduceLT, if_true, if_false] at ⊢
  all_goals first
    | omega
    | rw [Nat.mod_eq_of_lt (by omega)]; omega
    | rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega

end Crypto.P256.ModAdd
