import Proofs.X25519MulA24.Limbs
import Reference.X25519Mul

namespace Crypto.X25519.Mul

open Crypto.X25519.Add
  (Word Words B wordBound packed packed_sum addLimbs_value addLimbs
   addLastCarry38 foldCarry)
open Crypto.Poly1305 (mulWords mulWords_value)

def wideValue (w : Words × Word) : Nat := w.1.value + wordBound * w.2.toNat

/-- ARM adds the low word of each partial product before adding the shifted
    high words. The two carry flags update the fifth limb. -/
def combinePartials (low : Words) (p0 p1 p2 p3 : Word × Word) : Words × Word :=
  let first := addLimbs low ⟨p0.1, p1.1, p2.1, p3.1⟩
  let second := addLimbs first.1 ⟨0, p0.2, p1.2, p2.2⟩
  (second.1, p3.2 + BitVec.ofNat 64 first.2.toNat + BitVec.ofNat 64 second.2.toNat)

def firstReduction (low high : Words) : Words × Word :=
  combinePartials low (mulWords high.low 38) (mulWords high.midLow 38)
    (mulWords high.midHigh 38) (mulWords high.high 38)

private theorem upper_mul38 (a : Word) : (mulWords a 38).2.toNat < 38 := by
  have h := mulWords_value a (38 : Word)
  have fit := a.isLt
  change (mulWords a 38).1.toNat + B * (mulWords a 38).2.toNat = a.toNat * 38 at h
  simp only [B, Nat.reducePow] at h
  omega

private theorem add_encoding (a : Word) (b : Bool) (bound : a.toNat < 64) :
    (a + BitVec.ofNat 64 b.toNat).toNat = a.toNat + b.toNat := by
  have bn : (BitVec.ofNat 64 b.toNat).toNat = b.toNat := by cases b <;> decide
  have bit : b.toNat ≤ 1 := by cases b <;> decide
  rw [BitVec.toNat_add_of_lt, bn]
  simpa only [bn, Nat.reducePow] using (show a.toNat + b.toNat < 2^64 by omega)

theorem first_reduction_value (low high : Words) :
    wideValue (firstReduction low high) = low.value + 38 * high.value := by
  let p0 := mulWords high.low 38
  let p1 := mulWords high.midLow 38
  let p2 := mulWords high.midHigh 38
  let p3 := mulWords high.high 38
  let first := addLimbs low ⟨p0.1, p1.1, p2.1, p3.1⟩
  let second := addLimbs first.1 ⟨0, p0.2, p1.2, p2.2⟩
  have p0Eq := mulWords_value high.low (38 : Word)
  have p1Eq := mulWords_value high.midLow (38 : Word)
  have p2Eq := mulWords_value high.midHigh (38 : Word)
  have p3Eq := mulWords_value high.high (38 : Word)
  change p0.1.toNat + B * p0.2.toNat = high.low.toNat * 38 at p0Eq
  change p1.1.toNat + B * p1.2.toNat = high.midLow.toNat * 38 at p1Eq
  change p2.1.toNat + B * p2.2.toNat = high.midHigh.toNat * 38 at p2Eq
  change p3.1.toNat + B * p3.2.toNat = high.high.toNat * 38 at p3Eq
  have top : p3.2.toNat < 38 := upper_mul38 high.high
  have top1 := add_encoding p3.2 first.2 (by omega)
  have top1Bound : (p3.2 + BitVec.ofNat 64 first.2.toNat).toNat < 64 := by
    have bit : first.2.toNat ≤ 1 := by cases first.2 <;> decide
    rw [top1]
    omega
  have top2 := add_encoding (p3.2 + BitVec.ofNat 64 first.2.toNat) second.2 top1Bound
  have f1 := addLimbs_value low ⟨p0.1, p1.1, p2.1, p3.1⟩
  have f2 := addLimbs_value first.1 ⟨0, p0.2, p1.2, p2.2⟩
  change first.1.value + wordBound * first.2.toNat = low.value + (⟨p0.1, p1.1, p2.1, p3.1⟩ : Words).value at f1
  change second.1.value + wordBound * second.2.toNat = first.1.value + (⟨0, p0.2, p1.2, p2.2⟩ : Words).value at f2
  change second.1.value + wordBound * (p3.2 + BitVec.ofNat 64 first.2.toNat + BitVec.ofNat 64 second.2.toNat).toNat = _
  rw [top2, top1]
  simp only [Words.value, B, wordBound, show (0 : Word).toNat = 0 from rfl, Nat.zero_add, Nat.reducePow]
    at p0Eq p1Eq p2Eq p3Eq f1 f2 ⊢
  omega

theorem first_reduction_fold (lo hi : Words) :
    wideValue (firstReduction lo hi) = foldCarry (lo.value + wordBound * hi.value) := by
  have bound : lo.value < wordBound := lo.value_lt
  rw [first_reduction_value, foldCarry, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt bound,
    Nat.add_mul_div_left _ _ (by decide : 0 < wordBound), Nat.div_eq_of_lt bound, Nat.zero_add]

theorem first_reduction_top (lo hi : Words) : (firstReduction lo hi).2.toNat < 39 := by
  have a : lo.value < wordBound := lo.value_lt
  have b : hi.value < wordBound := hi.value_lt
  have eq := first_reduction_value lo hi
  simp only [wideValue, wordBound, Nat.reducePow] at a b eq
  omega

def finishReduction (lo hi : Words) : Words :=
  addLastCarry38 (Crypto.X25519.MulA24.reduceWide (firstReduction lo hi))

theorem finish_reduction_value (lo hi : Words) :
    (finishReduction lo hi).value = reduceProduct (lo.value + wordBound * hi.value) := by
  let wide := firstReduction lo hi
  have top := first_reduction_top lo hi
  have lowFit : wide.1.value < wordBound := wide.1.value_lt
  have part : packed (Crypto.X25519.MulA24.reduceWide wide) = foldCarry (wideValue wide) := by
    unfold Crypto.X25519.MulA24.reduceWide wideValue foldCarry
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt lowFit,
      Nat.add_mul_div_left _ _ (by decide : 0 < wordBound), Nat.div_eq_of_lt lowFit, Nat.zero_add,
      packed_sum]
    have fit : wide.2.toNat * 38 < 2 ^ 64 := by
      change wide.2.toNat < 39 at top
      omega
    have mul := BitVec.toNat_mul_of_lt (x := wide.2) (y := 38#64) fit
    simp [Words.value, mul, Nat.mul_comm]
  have packedFit : packed (Crypto.X25519.MulA24.reduceWide wide) <
      wordBound + 38 * Crypto.X25519.MulA24.factor := by
    rw [part]
    apply Crypto.X25519.MulA24.first_fold_bound
    unfold wideValue
    change wide.2.toNat < 39 at top
    simp only [wordBound, Crypto.X25519.MulA24.factor, Nat.reducePow] at lowFit ⊢
    omega
  change (addLastCarry38 (Crypto.X25519.MulA24.reduceWide wide)).value = _
  rw [Crypto.X25519.MulA24.final_fold _ packedFit, part]
  unfold reduceProduct
  rw [show wideValue wide = _ from first_reduction_fold lo hi]

end Crypto.X25519.Mul
