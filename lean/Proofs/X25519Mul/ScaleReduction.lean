import Proofs.X25519Mul.Reduction

namespace Crypto.X25519.Mul

open Crypto.X25519.Add (Word Words B wordBound packed packed_sum addLimbs addLastCarry38 foldCarry)
open Crypto.Poly1305 (mulWords mulWords_value addWord addWord_value)
open Crypto.X25519.MulA24 (reduceWide)

/-- One machine product column with the carry from lower limbs. -/
def scale38Word (a carry : Word) : Word × Word :=
  let pair := mulWords a (38 : Word)
  let low := addWord pair.1 carry false
  (low.1, pair.2 + BitVec.ofNat 64 low.2.toNat)

theorem scale38Word_value (a carry : Word) :
    ((scale38Word a carry).1.toNat + B * (scale38Word a carry).2.toNat =
      a.toNat * 38 + carry.toNat) := by
  let pair := mulWords a (38 : Word)
  let low := addWord pair.1 carry false
  have product := mulWords_value a (38 : Word)
  change pair.1.toNat + B * pair.2.toNat = a.toNat * 38 at product
  have bound := a.isLt
  have top : pair.2.toNat < 38 := by
    simp only [B, Nat.reducePow] at product ⊢
    omega
  have lowEq := addWord_value pair.1 carry false
  change low.1.toNat + B * low.2.toNat = pair.1.toNat + carry.toNat + 0 at lowEq
  let bit : Word := BitVec.ofNat 64 low.2.toNat
  have bitNat : bit.toNat = low.2.toNat := by
    cases h : low.2 <;> simp [bit, h]
  have bitBound : low.2.toNat ≤ 1 := by cases low.2 <;> decide
  have fits : pair.2.toNat + bit.toNat < 2 ^ 64 := by
    rw [bitNat]
    omega
  change low.1.toNat + B * (pair.2 + bit).toNat = a.toNat * 38 + carry.toNat
  rw [BitVec.toNat_add_of_lt fits, bitNat]
  simp only [B, Nat.reducePow] at product lowEq ⊢
  omega

theorem scale38Word_carry_bound (a carry : Word) (bound : carry.toNat < 38) :
    (scale38Word a carry).2.toNat < 38 := by
  have equation := scale38Word_value a carry
  have fit := a.isLt
  simp only [B, Nat.reducePow] at equation bound ⊢
  omega

def scale38Limbs (a : Words) : Words × Word :=
  let low := scale38Word a.low 0#64
  let midLow := scale38Word a.midLow low.2
  let midHigh := scale38Word a.midHigh midLow.2
  let high := scale38Word a.high midHigh.2
  (⟨low.1, midLow.1, midHigh.1, high.1⟩, high.2)

theorem scale38Limbs_value (a : Words) :
    (scale38Limbs a).1.value + wordBound * (scale38Limbs a).2.toNat = a.value * 38 := by
  let low := scale38Word a.low 0#64
  let midLow := scale38Word a.midLow low.2
  let midHigh := scale38Word a.midHigh midLow.2
  let high := scale38Word a.high midHigh.2
  have lo := scale38Word_value a.low 0
  have ml := scale38Word_value a.midLow low.2
  have mh := scale38Word_value a.midHigh midLow.2
  have hi := scale38Word_value a.high midHigh.2
  change low.1.toNat + B * low.2.toNat = a.low.toNat * 38 + 0 at lo
  change midLow.1.toNat + B * midLow.2.toNat = a.midLow.toNat * 38 + low.2.toNat at ml
  change midHigh.1.toNat + B * midHigh.2.toNat = a.midHigh.toNat * 38 + midLow.2.toNat at mh
  change high.1.toNat + B * high.2.toNat = a.high.toNat * 38 + midHigh.2.toNat at hi
  change (⟨low.1, midLow.1, midHigh.1, high.1⟩ : Words).value + wordBound * high.2.toNat = _
  simp only [Words.value, wordBound, B, Nat.reducePow] at lo ml mh hi ⊢
  omega

theorem scale38Limbs_top (a : Words) : (scale38Limbs a).2.toNat < 38 := by
  have eq := scale38Limbs_value a
  have ha : a.value < wordBound := a.value_lt
  simp only [wordBound, Nat.reducePow] at eq ha ⊢
  omega

private theorem no_carry_add_zero (a : Word) : addWord a 0#64 false = (a, false) := by
  have bound := a.isLt
  simp [addWord, Crypto.Poly1305.radix, Nat.not_le_of_lt bound]

theorem scale38Word_zero (a : Word) : scale38Word a 0#64 = mulWords a 38 := by
  simp [scale38Word, no_carry_add_zero]

def addScaledLow (lo hi : Words) : Words × Word :=
  let scaled := scale38Limbs hi
  let sum := addLimbs scaled.1 lo
  (sum.1, scaled.2 + BitVec.ofNat 64 sum.2.toNat)

theorem add_scaled_low_value (lo hi : Words) : wideValue (addScaledLow lo hi) = lo.value + 38 * hi.value := by
  let scaled := scale38Limbs hi
  let sum := addLimbs scaled.1 lo
  have scale := scale38Limbs_value hi
  have top := scale38Limbs_top hi
  have carry : (BitVec.ofNat 64 sum.2.toNat).toNat = sum.2.toNat := by cases sum.2 <;> decide
  have small : sum.2.toNat ≤ 1 := by cases sum.2 <;> decide
  have noWrap : scaled.2.toNat + (BitVec.ofNat 64 sum.2.toNat).toNat < 2 ^ 64 := by
    change scaled.2.toNat < 38 at top
    rw [carry]
    omega
  have packed := packed_sum scaled.1 lo
  change sum.1.value + wordBound * sum.2.toNat = _ at packed
  change sum.1.value + wordBound * (scaled.2 + BitVec.ofNat 64 sum.2.toNat).toNat = _
  rw [BitVec.toNat_add_of_lt noWrap, carry]
  change scaled.1.value + wordBound * scaled.2.toNat = _ at scale
  simp only [wordBound, Nat.reducePow] at packed scale ⊢
  omega

theorem finish_scaled_value (lo hi : Words) :
    (addLastCarry38 (reduceWide (addScaledLow lo hi))).value = reduceProduct (lo.value + wordBound * hi.value) := by
  let wide := addScaledLow lo hi
  have wideEq : wideValue wide = foldCarry (lo.value + wordBound * hi.value) :=
    (add_scaled_low_value lo hi).trans ((first_reduction_value lo hi).symm.trans (first_reduction_fold lo hi))
  have lowFit : wide.1.value < wordBound := wide.1.value_lt
  have top : wide.2.toNat < 39 := by
    have eq : wideValue wide = lo.value + 38 * hi.value := add_scaled_low_value lo hi
    have loFit := lo.value_lt
    have hiFit := hi.value_lt
    simp only [wideValue, wordBound, B, Nat.reducePow] at eq loFit hiFit
    omega
  have packedEq : packed (reduceWide wide) = foldCarry (wideValue wide) := by
    unfold reduceWide wideValue foldCarry
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt lowFit,
      Nat.add_mul_div_left _ _ (by decide : 0 < wordBound), Nat.div_eq_of_lt lowFit, Nat.zero_add,
      packed_sum]
    have fit : wide.2.toNat * 38 < 2 ^ 64 := by omega
    have mul := BitVec.toNat_mul_of_lt (x := wide.2) (y := 38#64) fit
    simp [Words.value, mul, Nat.mul_comm]
  have packedFit : packed (reduceWide wide) < wordBound + 38 * Crypto.X25519.MulA24.factor := by
    rw [packedEq]
    apply Crypto.X25519.MulA24.first_fold_bound
    unfold wideValue
    simp only [wordBound, Crypto.X25519.MulA24.factor, Nat.reducePow] at lowFit ⊢
    omega
  change (addLastCarry38 (reduceWide wide)).value = _
  rw [Crypto.X25519.MulA24.final_fold _ packedFit, packedEq, wideEq]
  rfl

end Crypto.X25519.Mul
