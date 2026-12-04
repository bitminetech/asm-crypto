import Reference.KzgFrNeg
import Proofs.X25519Add.FieldLayout
import Proofs.Curve25519Sub.Limbs

namespace Crypto.KzgFrNeg

open Crypto.X25519.Add (Word B ofLE_words)

abbrev Words := Crypto.X25519.Add.Words
open Crypto.Curve25519Sub (subLimbs subLimbs_value)
open EthLib.Base.ByteOrder (ofLE)

def modulusWords : Words :=
  ⟨0xffffffff00000001, 0x53bda402fffe5bfe, 0x3339d80809a1d805, 0x73eda753299d7d48⟩

theorem modulusWords_value : modulusWords.value = modulus := by decide +kernel

private theorem subLimbs_no_borrow (a b : Words) (bounded : b.value ≤ a.value) :
    (subLimbs a b).1.value = a.value - b.value := by
  have eq := subLimbs_value a b
  have range := (subLimbs a b).1.value_lt
  change (subLimbs a b).1.value + b.value = a.value + B ^ 4 * (subLimbs a b).2.toNat at eq
  by_cases borrow : (subLimbs a b).2 = true <;> simp_all <;> omega

def Words.orReduce (w : Words) : Word :=
  w.low ||| w.midLow ||| w.midHigh ||| w.high

def nonzeroMask (w : Words) : Word := if Words.orReduce w = 0 then 0 else -1

def Words.mask (w : Words) (m : Word) : Words :=
  ⟨w.low &&& m, w.midLow &&& m, w.midHigh &&& m, w.high &&& m⟩

def negateWords (w : Words) : Words := Words.mask (subLimbs modulusWords w).1 (nonzeroMask w)

private theorem or_reduce_zero (w : Words) : Words.orReduce w = 0 ↔ w.value = 0 := by
  have or_zero (a b : Word) : a ||| b = 0 ↔ a = 0 ∧ b = 0 := BitVec.or_eq_zero_iff
  simp only [Words.orReduce, or_zero, and_assoc]
  simp only [← BitVec.toNat_inj]
  change (w.low.toNat = 0 ∧ w.midLow.toNat = 0 ∧ w.midHigh.toNat = 0 ∧ w.high.toNat = 0) ↔ w.value = 0
  simp only [Crypto.X25519.Add.Words.value, B, Nat.reducePow]
  constructor
  · rintro ⟨h0, h1, h2, h3⟩
    simp [h0, h1, h2, h3]
  · intro h
    exact ⟨by omega, by omega, by omega, by omega⟩

private theorem mask_all (w : Words) : Words.mask w (-1) = w := by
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
    simp [Words.mask, Crypto.X25519.Add.Words.value]
  · have nonzero := fun h => zero ((or_reduce_zero input).1 h)
    rw [if_neg zero, nonzeroMask, if_neg nonzero, mask_all,
      subLimbs_no_borrow modulusWords input (by rw [modulusWords_value]; omega), modulusWords_value]

end Crypto.KzgFrNeg
