import Reference.BlsFpNeg
import Proofs.X25519Add.FieldLayout
import Proofs.Curve25519Sub.Limbs

namespace Crypto.BlsFpNeg

open Crypto.X25519.Add (Word B ofLE_append ofLE_wordBytes wordBytes)
open Crypto.Curve25519Sub (subWord subWord_value)
open EthLib.Base.ByteOrder (ofLE)

structure Words where
  w0 : Word
  w1 : Word
  w2 : Word
  w3 : Word
  w4 : Word
  w5 : Word

def Words.value (w : Words) : Nat :=
  w.w0.toNat + B * w.w1.toNat + B ^ 2 * w.w2.toNat + B ^ 3 * w.w3.toNat +
    B ^ 4 * w.w4.toNat + B ^ 5 * w.w5.toNat

def Words.bytes (w : Words) : FieldElement :=
  wordBytes w.w0 ++ (wordBytes w.w1 ++ (wordBytes w.w2 ++
    (wordBytes w.w3 ++ (wordBytes w.w4 ++ wordBytes w.w5))))

theorem ofLE_words (w : Words) : ofLE w.bytes = w.value := by
  simp only [Words.bytes, ofLE_append, ofLE_wordBytes, Words.value, B, Nat.reducePow]
  omega

theorem Words.value_lt (w : Words) : w.value < B ^ 6 := by
  have b0 := w.w0.isLt
  have b1 := w.w1.isLt
  have b2 := w.w2.isLt
  have b3 := w.w3.isLt
  have b4 := w.w4.isLt
  have b5 := w.w5.isLt
  simp only [Words.value, B, Nat.reducePow] at *
  omega

def modulusWords : Words :=
  ⟨0xb9feffffffffaaab, 0x1eabfffeb153ffff, 0x6730d2a0f6b0f624,
   0x64774b84f38512bf, 0x4b1ba7b6434bacd7, 0x1a0111ea397fe69a⟩

theorem modulusWords_value : modulusWords.value = modulus := by decide +kernel

def subLimbs (a b : Words) : Words × Bool :=
  let q0 := subWord a.w0 b.w0 false
  let q1 := subWord a.w1 b.w1 q0.2
  let q2 := subWord a.w2 b.w2 q1.2
  let q3 := subWord a.w3 b.w3 q2.2
  let q4 := subWord a.w4 b.w4 q3.2
  let q5 := subWord a.w5 b.w5 q4.2
  (⟨q0.1, q1.1, q2.1, q3.1, q4.1, q5.1⟩, q5.2)

theorem subLimbs_value (a b : Words) :
    (subLimbs a b).1.value + b.value = a.value + B ^ 6 * (subLimbs a b).2.toNat := by
  let q0 := subWord a.w0 b.w0 false
  let q1 := subWord a.w1 b.w1 q0.2
  let q2 := subWord a.w2 b.w2 q1.2
  let q3 := subWord a.w3 b.w3 q2.2
  let q4 := subWord a.w4 b.w4 q3.2
  let q5 := subWord a.w5 b.w5 q4.2
  have h0 := subWord_value a.w0 b.w0 false
  have h1 := subWord_value a.w1 b.w1 q0.2
  have h2 := subWord_value a.w2 b.w2 q1.2
  have h3 := subWord_value a.w3 b.w3 q2.2
  have h4 := subWord_value a.w4 b.w4 q3.2
  have h5 := subWord_value a.w5 b.w5 q4.2
  change q0.1.toNat + B * q1.1.toNat + B ^ 2 * q2.1.toNat + B ^ 3 * q3.1.toNat +
      B ^ 4 * q4.1.toNat + B ^ 5 * q5.1.toNat + b.value = a.value + B ^ 6 * q5.2.toNat
  change q0.1.toNat + b.w0.toNat + false.toNat = a.w0.toNat + B * q0.2.toNat at h0
  change q1.1.toNat + b.w1.toNat + q0.2.toNat = a.w1.toNat + B * q1.2.toNat at h1
  change q2.1.toNat + b.w2.toNat + q1.2.toNat = a.w2.toNat + B * q2.2.toNat at h2
  change q3.1.toNat + b.w3.toNat + q2.2.toNat = a.w3.toNat + B * q3.2.toNat at h3
  change q4.1.toNat + b.w4.toNat + q3.2.toNat = a.w4.toNat + B * q4.2.toNat at h4
  change q5.1.toNat + b.w5.toNat + q4.2.toNat = a.w5.toNat + B * q5.2.toNat at h5
  simp only [Words.value, B, Bool.toNat_false, Nat.add_zero, Nat.reducePow] at h0 h1 h2 h3 h4 h5 ⊢
  omega

theorem subLimbs_no_borrow (a b : Words) (bounded : b.value ≤ a.value) :
    (subLimbs a b).1.value = a.value - b.value := by
  have eq := subLimbs_value a b
  have range := (subLimbs a b).1.value_lt
  by_cases borrow : (subLimbs a b).2 = true <;> simp_all <;> omega

def Words.orReduce (w : Words) : Word :=
  w.w0 ||| w.w1 ||| w.w2 ||| w.w3 ||| w.w4 ||| w.w5

def nonzeroMask (w : Words) : Word := if w.orReduce = 0 then 0 else -1

def Words.mask (w : Words) (m : Word) : Words :=
  ⟨w.w0 &&& m, w.w1 &&& m, w.w2 &&& m, w.w3 &&& m, w.w4 &&& m, w.w5 &&& m⟩

def negateWords (w : Words) : Words := (subLimbs modulusWords w).1.mask (nonzeroMask w)

private theorem or_reduce_zero (w : Words) : w.orReduce = 0 ↔ w.value = 0 := by
  have or_zero (a b : Word) : a ||| b = 0 ↔ a = 0 ∧ b = 0 := BitVec.or_eq_zero_iff
  simp only [Words.orReduce, or_zero, and_assoc]
  simp only [← BitVec.toNat_inj]
  change (w.w0.toNat = 0 ∧ w.w1.toNat = 0 ∧ w.w2.toNat = 0 ∧ w.w3.toNat = 0 ∧
    w.w4.toNat = 0 ∧ w.w5.toNat = 0) ↔ w.value = 0
  simp only [Words.value, B, Nat.reducePow]
  constructor
  · rintro ⟨h0, h1, h2, h3, h4, h5⟩
    simp [h0, h1, h2, h3, h4, h5]
  · intro h
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

private theorem mask_all (w : Words) : w.mask (-1) = w := by
  have ones (a : Word) : a &&& (-1 : Word) = a := by
    change a &&& (-1#64) = a
    bv_kernel
  cases w
  simp only [Words.mask, ones]

theorem negateWords_reference (input : Words) (valid : input.value < modulus) :
    Result input.bytes (negateWords input).bytes := by
  unfold Result
  rw [ofLE_words, ← neg_mask_eq_reference input.bytes (by simpa only [Valid, ofLE_words] using valid),
    ofLE_words, negateWords]
  by_cases zero : input.value = 0
  · have masked := (or_reduce_zero input).2 zero
    rw [if_pos zero, nonzeroMask, if_pos masked]
    simp [Words.mask, Words.value]
  · have nonzero := fun h => zero ((or_reduce_zero input).1 h)
    rw [if_neg zero, nonzeroMask, if_neg nonzero, mask_all,
      subLimbs_no_borrow modulusWords input (by rw [modulusWords_value]; omega), modulusWords_value]

end Crypto.BlsFpNeg
