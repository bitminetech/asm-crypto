import Proofs.Ed25519PublicKey.X86WordCopy
import Proofs.Ed25519PublicKey.X86PointLocalResult

namespace Crypto.Ed25519.PublicKey.X86_64

open X86
open Crypto.X86_64 (byteView_read64)
open Crypto.HMACSHA256.ARM64 (writeWords_word)
open Crypto.X25519.Add.X86_64 (memoryWords)

def ReadingCopy (s : Cpu) (start count : Nat) : Prop :=
  ∀ i : Fin count, ∀ j : Fin 8,
    8 * i.val ≤ (stackCopySource s start + BitVec.ofNat 64 (8 * i.val) +
      BitVec.ofNat 64 j.val - stackCopyTarget s).toNat

private theorem copiedWord (s : Cpu) (start count : Nat) (live : s.ms = none)
    (apart : ReadingCopy s start count) (i : Fin count) (limit : 8 * count < 2 ^ 64) :
    (stackCopyPrefix s start count).mem.readSize .q (stackCopyTarget s + BitVec.ofNat 64 (8 * i.val)) =
      s.mem.readSize .q (stackCopySource s start + BitVec.ofNat 64 (8 * i.val)) := by
  rw [byteView_read64, (stackCopyPrefix_effect s start count live apart count (Nat.le_refl _)).mem]
  exact writeWords_word _ _ _ count i.val i.isLt limit

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem copiedField {s : Cpu} {start count : Nat} (live : s.ms = none)
    (apart : ReadingCopy s start count) (i : Nat) (window : 4 * (i + 1) ≤ count) (limit : 8 * count < 2 ^ 64) :
    fieldAt (stackCopyPrefix s start count) (stackCopyTarget s + BitVec.ofNat 64 (32 * i)) =
      fieldAt s (stackCopySource s start + BitVec.ofNat 64 (32 * i)) := by
  have word (j : Fin 4) :
      (stackCopyPrefix s start count).mem.readSize .q
        (stackCopyTarget s + BitVec.ofNat 64 (32 * i) + BitVec.ofNat 64 (8 * j.val)) =
      s.mem.readSize .q (stackCopySource s start + BitVec.ofNat 64 (32 * i) + BitVec.ofNat 64 (8 * j.val)) := by
    let k : Fin count := ⟨4 * i + j.val, by have := j.isLt; omega⟩
    have off : BitVec.ofNat 64 (32 * i) + BitVec.ofNat 64 (8 * j.val) = BitVec.ofNat 64 (8 * k.val) := by
      rw [← BitVec.ofNat_add]
      congr 1
      dsimp only [k]
      omega
    rw [BitVec.add_assoc, BitVec.add_assoc, off]
    exact copiedWord s start count live apart k limit
  have a : (stackCopyPrefix s start count).mem.readSize .q (stackCopyTarget s + BitVec.ofNat 64 (32 * i)) =
      s.mem.readSize .q (stackCopySource s start + BitVec.ofNat 64 (32 * i)) := by simpa using word 0
  have b : (stackCopyPrefix s start count).mem.readSize .q (stackCopyTarget s + BitVec.ofNat 64 (32 * i) + 8#64) =
      s.mem.readSize .q (stackCopySource s start + BitVec.ofNat 64 (32 * i) + 8#64) := word 1
  have c : (stackCopyPrefix s start count).mem.readSize .q (stackCopyTarget s + BitVec.ofNat 64 (32 * i) + 16#64) =
      s.mem.readSize .q (stackCopySource s start + BitVec.ofNat 64 (32 * i) + 16#64) := word 2
  have d : (stackCopyPrefix s start count).mem.readSize .q (stackCopyTarget s + BitVec.ofNat 64 (32 * i) + 24#64) =
      s.mem.readSize .q (stackCopySource s start + BitVec.ofNat 64 (32 * i) + 24#64) := word 3
  unfold fieldAt memoryWords
  change (⟨(stackCopyPrefix s start count).mem.readSize .q _, (stackCopyPrefix s start count).mem.readSize .q (_ + 8#64),
    (stackCopyPrefix s start count).mem.readSize .q (_ + 16#64), (stackCopyPrefix s start count).mem.readSize .q (_ + 24#64)⟩ :
    Crypto.X25519.Add.Words).bytes = _
  rw [a, b, c, d]
  rfl

set_option maxRecDepth 8192 in
theorem copiedPoint (s : Cpu) (live : s.ms = none) (apart : ReadingCopy s 0 16) :
    pointAt (run mulOutputCode s) (s.regs.get .rbx) = pointAt s (s.regs.get .rsp) := by
  rw [pointCopy_code]
  have x : fieldAt (stackCopyPrefix s 0 16) (s.regs.get .rbx) = fieldAt s (s.regs.get .rsp) := by
    simpa [stackCopyTarget, stackCopySource] using copiedField live apart 0 (by decide) (by decide)
  have y : fieldAt (stackCopyPrefix s 0 16) (s.regs.get .rbx + 32) = fieldAt s (s.regs.get .rsp + 32) := by
    simpa [stackCopyTarget, stackCopySource] using copiedField live apart 1 (by decide) (by decide)
  have z : fieldAt (stackCopyPrefix s 0 16) (s.regs.get .rbx + 64) = fieldAt s (s.regs.get .rsp + 64) := by
    simpa [stackCopyTarget, stackCopySource] using copiedField live apart 2 (by decide) (by decide)
  have t : fieldAt (stackCopyPrefix s 0 16) (s.regs.get .rbx + 96) = fieldAt s (s.regs.get .rsp + 96) := by
    simpa [stackCopyTarget, stackCopySource] using copiedField live apart 3 (by decide) (by decide)
  simp only [pointAt, x, y, z, t]

theorem copiedPower (s : Cpu) (live : s.ms = none) (apart : ReadingCopy s 32 4) :
    fieldAt (run powerOutputCode s) (s.regs.get .rbx) = fieldAt s (s.regs.get .rsp + 32#64) := by
  rw [powerCopy_code]
  simpa [stackCopyTarget, stackCopySource] using copiedField live apart 0 (by decide) (by decide)

end Crypto.Ed25519.PublicKey.X86_64
