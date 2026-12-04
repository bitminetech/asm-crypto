import Reference.BlsFpSub
import Proofs.BlsFpNeg.Limbs

namespace Crypto.BlsFpSub

open Crypto.X25519.Add (Word B)
open Crypto.BlsFpNeg (Words modulus modulusWords modulusWords_value subLimbs subLimbs_value ofLE_words)
open Crypto.Poly1305 (addWord addWord_value)
open EthLib.Base.ByteOrder (ofLE)

def addLimbs (a b : Words) : Words × Bool :=
  let q0 := addWord a.w0 b.w0 false
  let q1 := addWord a.w1 b.w1 q0.2
  let q2 := addWord a.w2 b.w2 q1.2
  let q3 := addWord a.w3 b.w3 q2.2
  let q4 := addWord a.w4 b.w4 q3.2
  let q5 := addWord a.w5 b.w5 q4.2
  (⟨q0.1, q1.1, q2.1, q3.1, q4.1, q5.1⟩, q5.2)

theorem addLimbs_value (a b : Words) :
    (addLimbs a b).1.value + B ^ 6 * (addLimbs a b).2.toNat = a.value + b.value := by
  let q0 := addWord a.w0 b.w0 false
  let q1 := addWord a.w1 b.w1 q0.2
  let q2 := addWord a.w2 b.w2 q1.2
  let q3 := addWord a.w3 b.w3 q2.2
  let q4 := addWord a.w4 b.w4 q3.2
  let q5 := addWord a.w5 b.w5 q4.2
  have h0 := addWord_value a.w0 b.w0 false
  have h1 := addWord_value a.w1 b.w1 q0.2
  have h2 := addWord_value a.w2 b.w2 q1.2
  have h3 := addWord_value a.w3 b.w3 q2.2
  have h4 := addWord_value a.w4 b.w4 q3.2
  have h5 := addWord_value a.w5 b.w5 q4.2
  change q0.1.toNat + B * q1.1.toNat + B ^ 2 * q2.1.toNat + B ^ 3 * q3.1.toNat +
      B ^ 4 * q4.1.toNat + B ^ 5 * q5.1.toNat + B ^ 6 * q5.2.toNat = a.value + b.value
  change q0.1.toNat + B * q0.2.toNat = a.w0.toNat + b.w0.toNat + false.toNat at h0
  change q1.1.toNat + B * q1.2.toNat = a.w1.toNat + b.w1.toNat + q0.2.toNat at h1
  change q2.1.toNat + B * q2.2.toNat = a.w2.toNat + b.w2.toNat + q1.2.toNat at h2
  change q3.1.toNat + B * q3.2.toNat = a.w3.toNat + b.w3.toNat + q2.2.toNat at h3
  change q4.1.toNat + B * q4.2.toNat = a.w4.toNat + b.w4.toNat + q3.2.toNat at h4
  change q5.1.toNat + B * q5.2.toNat = a.w5.toNat + b.w5.toNat + q4.2.toNat at h5
  simp only [Words.value, B, Nat.reducePow, Bool.toNat_false, Nat.add_zero] at h0 h1 h2 h3 h4 h5 ⊢
  omega

def subtractResidues (a b : Words) : Words :=
  let diff := subLimbs a b
  if diff.2 then (addLimbs diff.1 modulusWords).1 else diff.1

private theorem subtract_value (a b m span difference corrected : Nat)
    (borrow carry : Bool) (left : a < m) (right : b < m)
    (diffFits : difference < span) (correctedFits : corrected < span)
    (subValue : difference + b = a + span * borrow.toNat)
    (addValue : corrected + span * carry.toNat = difference + m) :
    (if borrow then corrected else difference) = (a + m - b) % m := by
  cases borrow
  · simp only [Bool.false_eq_true, if_false, Bool.toNat_false, Nat.mul_zero, Nat.add_zero] at subValue ⊢
    rw [Nat.mod_eq_sub_mod (show m ≤ a + m - b by omega),
      Nat.mod_eq_of_lt (show a + m - b - m < m by omega)]
    omega
  · simp only [if_true, Bool.toNat_true, Nat.mul_one] at subValue ⊢
    rw [Nat.mod_eq_of_lt (show a + m - b < m by omega)]
    cases carry <;> simp only [Bool.toNat_false, Bool.toNat_true,
      Nat.mul_zero, Nat.mul_one, Nat.add_zero] at addValue <;> omega

private theorem result_value (a b : Words) :
    (subtractResidues a b).value =
      let diff := subLimbs a b
      if diff.2 then (addLimbs diff.1 modulusWords).1.value else diff.1.value := by
  unfold subtractResidues
  dsimp only
  cases (subLimbs a b).2 <;> rfl

attribute [local irreducible] subLimbs addLimbs

set_option maxRecDepth 8192 in
theorem residues_reference (a b : Words) (left : a.value < modulus) (right : b.value < modulus) :
    (subtractResidues a b).value = reference a.bytes b.bytes := by
  let diff := subLimbs a b
  let sum := addLimbs diff.1 modulusWords
  have difference : diff.1.value + b.value = a.value + B ^ 6 * diff.2.toNat := subLimbs_value a b
  have addition : sum.1.value + B ^ 6 * sum.2.toNat = diff.1.value + modulus :=
    (addLimbs_value _ _).trans (by rw [modulusWords_value])
  have values := subtract_value a.value b.value modulus (B ^ 6) diff.1.value sum.1.value
    diff.2 sum.2 left right diff.1.value_lt sum.1.value_lt difference addition
  rw [reference, ofLE_words, ofLE_words, result_value]
  exact values

private def zeroWords : Words := ⟨0, 0, 0, 0, 0, 0⟩

private theorem add_zero_word (w : Word) : addWord w 0#64 false = (w, false) := by
  have equation := addWord_value w 0#64 false
  have inputBound := w.isLt
  have outputBound := (addWord w 0#64 false).1.isLt
  have flag : (addWord w 0#64 false).2 = false := by
    cases q : (addWord w 0#64 false).2
    · rfl
    · simp [q, Crypto.Poly1305.radix] at equation
      omega
  simp only [flag, Bool.toNat_false, Nat.mul_zero, BitVec.toNat_zero, Nat.add_zero] at equation
  exact Prod.ext (BitVec.eq_of_toNat_eq equation) flag

private theorem add_zero_words (w : Words) : (addLimbs w zeroWords).1 = w := by
  cases w
  simp [addLimbs, zeroWords, add_zero_word]

private theorem all_bits (w : Word) : w &&& 18446744073709551615#64 = w := by bv_kernel

private theorem mask_words (w : Words) (borrow : Bool) :
    w.mask (if borrow then 18446744073709551615#64 else 0#64) = if borrow then w else zeroWords := by
  cases borrow <;> cases w <;> simp [Words.mask, all_bits, zeroWords]

theorem correction_value (difference : Words) (borrow : Bool) :
    (addLimbs difference (modulusWords.mask (if borrow then 18446744073709551615#64 else 0#64))).1 =
      if borrow then (addLimbs difference modulusWords).1 else difference := by
  rw [mask_words]
  cases borrow <;> simp [add_zero_words]

end Crypto.BlsFpSub
