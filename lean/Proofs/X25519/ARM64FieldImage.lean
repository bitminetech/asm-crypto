import Proofs.X25519.LadderFields
import Proofs.X25519Invert.ARM64Accumulator

namespace Crypto.X25519.Ladder.ARM64

open Crypto.X25519.Add (Words)
open Crypto.X25519.Add.ARM64 (readWords storeWords)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside read64_eq_of_cells)
open Crypto.X25519.Invert.ARM64 (read_store translated_difference)
open Crypto.X25519.Invert.ARM64 (nthWord)

def fieldImage (memory : Arm64.Memory) (sp : BitVec 64) : FieldImage :=
  fun slot => (readWords memory (sp + BitVec.ofNat 64 slot.offset)).bytes

private theorem valid_slot (slot : Slot) : slot.offset % 32 = 0 ∧ slot.offset ≤ 480 := by
  cases slot <;> decide +kernel

private theorem slot_injective (left right : Slot) (same : left.offset = right.offset) : left = right := by
  cases left <;> cases right <;> simp [Slot.offset] at same ⊢

theorem offset_outside (read dest : Slot) (distinct : read ≠ dest) {i : Nat} (bound : i < 32) :
    32 ≤ (BitVec.ofNat 64 (read.offset + i) - BitVec.ofNat 64 dest.offset).toNat := by
  obtain ⟨alignedRead, readBound⟩ := valid_slot read
  obtain ⟨alignedDest, destBound⟩ := valid_slot dest
  have inequal : read.offset ≠ dest.offset := fun same => distinct (slot_injective _ _ same)
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : read.offset + i < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : dest.offset < 2 ^ 64)]
  by_cases after : dest.offset < read.offset
  · have range : 2 ^ 64 - dest.offset + (read.offset + i) =
        2 ^ 64 + (read.offset + i - dest.offset) := by omega
    have inside : read.offset + i - dest.offset < 2 ^ 64 := by omega
    rw [range, Nat.add_comm (2 ^ 64),
      Nat.add_mod_right, Nat.mod_eq_of_lt inside]
    omega
  · have inside : 2 ^ 64 - dest.offset + (read.offset + i) < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt inside]
    omega

theorem slotWords_of_cells (memory out : Arm64.Memory) (sp : BitVec 64) (slot : Slot)
    (cells : ∀ i : Nat, i < 32 → out.cells (sp + BitVec.ofNat 64 (slot.offset + i)) =
      memory.cells (sp + BitVec.ofNat 64 (slot.offset + i))) :
    readWords out (sp + BitVec.ofNat 64 slot.offset) =
      readWords memory (sp + BitVec.ofNat 64 slot.offset) := by
  have limbs (k : Nat) (bound : k < 4) :
      out.read64
        (sp + BitVec.ofNat 64 slot.offset + BitVec.ofNat 64 (8 * k)) =
      memory.read64 (sp + BitVec.ofNat 64 slot.offset + BitVec.ofNat 64 (8 * k)) := by
    apply read64_eq_of_cells
    intro j
    rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    exact cells (8 * k + j.val) (by have h := j.isLt; omega)
  have low := limbs 0 (by decide)
  have midLow := limbs 1 (by decide)
  have midHigh := limbs 2 (by decide)
  have high := limbs 3 (by decide)
  change _ = _ at low midLow midHigh high
  simp only [Nat.reduceMul, BitVec.add_zero] at low midLow midHigh high
  simp only [readWords, BitVec.ofNat_eq_ofNat, low, midLow, midHigh, high]

theorem fieldImage_store (memory : Arm64.Memory) (sp : BitVec 64) (dest : Slot) (value : Words) :
    fieldImage (storeWords memory (sp + BitVec.ofNat 64 dest.offset) value) sp =
      (fieldImage memory sp).store dest value.bytes := by
  funext slot
  by_cases same : slot = dest
  · subst slot
    simp only [fieldImage, FieldImage.store, if_true, read_store]
  · have stores : storeWords memory (sp + BitVec.ofNat 64 dest.offset) value =
        writeWords memory (sp + BitVec.ofNat 64 dest.offset) (nthWord value) 4 := by
      simp [storeWords, writeWords, nthWord]
    have cells (i : Nat) (inside : i < 32) :
        (storeWords memory (sp + BitVec.ofNat 64 dest.offset) value).cells (sp + BitVec.ofNat 64 (slot.offset + i)) =
          memory.cells (sp + BitVec.ofNat 64 (slot.offset + i)) := by
      rw [stores]
      apply writeWords_outside
      rw [translated_difference]
      exact offset_outside slot dest same inside
    simp only [fieldImage, FieldImage.store, if_neg same, slotWords_of_cells _ _ _ _ cells]

theorem fieldImage_callee_scratch (memory : Arm64.Memory) (sp : BitVec 64) (words : Nat → BitVec 64) :
    fieldImage (writeWords memory (sp - 64#64) words 8) sp = fieldImage memory sp := by
  funext slot
  have each (i : Nat) (inSlot : i < 32) :
      (writeWords memory (sp - 64#64) words 8).cells (sp + BitVec.ofNat 64 (slot.offset + i)) =
        memory.cells (sp + BitVec.ofNat 64 (slot.offset + i)) := by
    apply writeWords_outside
    rw [BitVec.sub_eq_add_neg sp, translated_difference, BitVec.sub_eq_add_neg, BitVec.neg_neg,
      BitVec.toNat_add, BitVec.toNat_ofNat]
    have max := (valid_slot slot).2
    rw [Nat.mod_eq_of_lt (by omega : slot.offset + i < 2 ^ 64)]
    change 64 ≤ (slot.offset + i + 64) % 2 ^ 64
    rw [Nat.mod_eq_of_lt (by omega : slot.offset + i + 64 < 2 ^ 64)]
    omega
  simp only [fieldImage, slotWords_of_cells _ _ _ _ each]

end Crypto.X25519.Ladder.ARM64
