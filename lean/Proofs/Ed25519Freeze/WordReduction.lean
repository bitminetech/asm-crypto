import Reference.Ed25519Freeze
import Proofs.X25519Add.FieldLayout

namespace Crypto.Ed25519.Freeze

open Crypto.X25519.Add (Word Words B wordBound addLimbs packed packed_sum packed_remainder ofLE_words)

def clearTop (w : Word) : Word :=
  w &&& 0x7fffffffffffffff#64

def topBit (w : Word) : Word := w >>> 63

def clearHigh (w : Words) : Words := { w with high := clearTop w.high }

def addSmall (w : Words) (n : Word) : Words := (addLimbs w ⟨n, 0, 0, 0⟩).1

private theorem topBit_nat (w : Word) : (topBit w).toNat = w.toNat / 2 ^ 63 := by
  simp [topBit, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

private theorem clearTop_nat (w : Word) : (clearTop w).toNat = w.toNat % 2 ^ 63 := by
  have masked : clearTop w = BitVec.zeroExtend 64 (w.truncate 63) := by
    unfold clearTop
    bv_kernel
  simp [masked, BitVec.toNat_setWidth]
  exact (Nat.mod_lt _ (by decide : 0 < 2 ^ 63)).trans (by decide)

theorem split_high (w : Words) :
    (clearHigh w).value = w.value % 2 ^ 255 ∧ (topBit w.high).toNat = w.value / 2 ^ 255 := by
  have low := w.low.isLt
  have midLow := w.midLow.isLt
  have midHigh := w.midHigh.isLt
  have high := w.high.isLt
  have modHigh := Nat.mod_lt w.high.toNat (by decide : 0 < 2 ^ 63)
  have split := Nat.mod_add_div w.high.toNat (2 ^ 63)
  simp only [Words.value, clearHigh, clearTop_nat, topBit_nat, B, Nat.reducePow]
  constructor <;> omega

theorem addSmall_value (w : Words) (n : Word) :
    (addSmall w n).value = (w.value + n.toNat) % wordBound := by
  have actual := packed_remainder (addLimbs w ⟨n, 0, 0, 0⟩)
  rw [packed_sum] at actual
  simpa [addSmall, Words.value] using actual.symm

def foldWords (w : Words) : Words :=
  addSmall (clearHigh w) (topBit w.high * 19)

theorem foldWords_value (w : Words) : (foldWords w).value = foldTop w.value := by
  have split := split_high w
  have bound := w.value_lt
  change w.value < 2 ^ 256 at bound
  have bitLt : (topBit w.high).toNat < 2 := by
    rw [split.2]
    omega
  have mulBound : (topBit w.high).toNat * 19 < 2 ^ 64 := by omega
  rw [foldWords, addSmall_value, BitVec.toNat_mul]
  change ((clearHigh w).value + (topBit w.high).toNat * 19 % 2 ^ 64) % wordBound = _
  rw [Nat.mod_eq_of_lt mulBound, split.1, split.2]
  change (w.value % 2 ^ 255 + w.value / 2 ^ 255 * 19) % wordBound =
    w.value % 2 ^ 255 + 19 * (w.value / 2 ^ 255)
  rw [Nat.mul_comm (w.value / 2 ^ 255) 19]
  apply Nat.mod_eq_of_lt
  change _ < 2 ^ 256
  have low := Nat.mod_lt w.value (by decide : 0 < 2 ^ 255)
  rw [split.2] at bitLt
  omega

def reduceWords (w : Words) : Words :=
  let folded := foldWords (foldWords w)
  let moved := addSmall folded 19
  if topBit moved.high = 1 then clearHigh moved else folded

theorem reduceWords_value (w : Words) : (reduceWords w).value = reduce w.value := by
  have wordLimit : w.value < wordBound := w.value_lt
  let folded := foldWords (foldWords w)
  let moved := addSmall folded 19
  have foldedValue : folded.value = foldTop (foldTop w.value) := by
    dsimp only [folded]
    rw [foldWords_value, foldWords_value]
  have foldedBound : folded.value < 2 ^ 255 := by
    rw [foldedValue]
    exact foldTop_twice_bound w.value wordLimit
  have movedValue : moved.value = folded.value + 19 := by
    rw [addSmall_value]
    change (folded.value + 19) % wordBound = _
    exact Nat.mod_eq_of_lt (show folded.value + 19 < 2 ^ 256 by omega)
  have split := split_high moved
  have isHigh : topBit moved.high = 1 ↔ 2 ^ 255 ≤ folded.value + 19 := by
    rw [← BitVec.toNat_inj, split.2, movedValue]
    change (folded.value + 19) / 2 ^ 255 = 1 ↔ 2 ^ 255 ≤ folded.value + 19
    omega
  change (if topBit moved.high = 1 then clearHigh moved else folded).value = _
  split
  · rename_i high
    have threshold : 2 ^ 255 ≤ foldTop (foldTop w.value) + 19 := by
      rw [← foldedValue]
      exact isHigh.mp high
    simp only [reduce, if_pos threshold, split.1, movedValue, foldedValue]
  · rename_i low
    have threshold : ¬ (2 ^ 255 ≤ foldTop (foldTop w.value) + 19) := by
      rw [← foldedValue]
      exact fun h => low (isHigh.mpr h)
    simpa only [reduce, if_neg threshold] using foldedValue

theorem canonical_words (w : Words) : Canonical w.bytes (reduceWords w).bytes := by
  apply canonical_of_reduced
  simpa only [ofLE_words] using reduceWords_value w

end Crypto.Ed25519.Freeze
