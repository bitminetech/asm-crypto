import Proofs.X25519.ARM64FieldImage
import Proofs.X25519Add.X86Serial

namespace Crypto.X25519.Ladder.X86_64

open X86
open Crypto.X86_64 (byteView byteView_read64 byteView_write64)
open Crypto.X25519.Add (Words)
open Crypto.X25519.Add.ARM64 (readWords)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside)
open Crypto.X25519.Invert.ARM64 (translated_difference)
open Crypto.X25519.Add.X86_64 (memoryWords)

def fieldImage (s : Cpu) : FieldImage :=
  ARM64.fieldImage (byteView s.mem) (s.regs.get .rsp)

theorem words_byteView (s : Cpu) (p : Val) : memoryWords s p = readWords (byteView s.mem) p := by
  simp only [memoryWords, readWords, byteView_read64]

theorem fieldImage_words (s : Cpu) (slot : Slot) :
    fieldImage s slot = (memoryWords s (s.regs.get .rsp + BitVec.ofNat 64 slot.offset)).bytes := by
  rw [words_byteView]
  rfl

theorem store_at_slot (s out : Cpu) (slot : Slot) (words : Words)
    (stack : out.regs.get .rsp = s.regs.get .rsp)
    (stored : byteView out.mem = Crypto.X25519.Add.ARM64.storeWords
      (byteView s.mem) (s.regs.get .rsp + BitVec.ofNat 64 slot.offset) words) :
    fieldImage out = (fieldImage s).store slot words.bytes := by
  unfold fieldImage
  rw [stack, stored, ARM64.fieldImage_store]

theorem below_slots_with_gap (m : Arm64.Memory) (sp : Val) (words : Nat → Val) (n gap : Nat)
    (bounded : n + gap ≤ 28) :
    ARM64.fieldImage (writeWords m (sp - BitVec.ofNat 64 (8 * (n + gap))) words n) sp =
      ARM64.fieldImage m sp := by
  funext slot
  have each (i : Nat) (inSlot : i < 32) :
      (writeWords m (sp - BitVec.ofNat 64 (8 * (n + gap))) words n).cells
        (sp + BitVec.ofNat 64 (slot.offset + i)) = m.cells (sp + BitVec.ofNat 64 (slot.offset + i)) := by
    apply writeWords_outside
    rw [BitVec.sub_eq_add_neg sp, translated_difference, BitVec.sub_eq_add_neg, BitVec.neg_neg,
      BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    have max : slot.offset ≤ 480 := by cases slot <;> decide
    rw [Nat.mod_eq_of_lt (by omega : slot.offset + i < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 8 * (n + gap) < 2 ^ 64)]
    rw [Nat.mod_eq_of_lt (by omega : slot.offset + i + 8 * (n + gap) < 2 ^ 64)]
    omega
  simp only [ARM64.fieldImage, ARM64.slotWords_of_cells _ _ _ _ each]

theorem below_slots (m : Arm64.Memory) (sp : Val) (words : Nat → Val) (n : Nat)
    (bounded : n ≤ 28) :
    ARM64.fieldImage (writeWords m (sp - BitVec.ofNat 64 (8 * n)) words n) sp =
      ARM64.fieldImage m sp :=
  below_slots_with_gap m sp words n 0 bounded

theorem call_word_outside (m : Mem) (sp link : Val) :
    ARM64.fieldImage (byteView (m.writeSize .q (sp - 8#64) link)) sp = ARM64.fieldImage (byteView m) sp := by
  rw [byteView_write64]
  have stable := below_slots (byteView m) sp (fun _ => link) 1 (by decide)
  simpa only [writeWords, show BitVec.ofNat 64 (8 * 1) = 8#64 from rfl,
    show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero] using stable

end Crypto.X25519.Ladder.X86_64
