import Proofs.Ed25519Expand.RISCV64Setup
import Proofs.Poly1305.RISCV64AeadGatePath
import Proofs.Poly1305.RISCV64MacFinish
import Proofs.Ed25519PublicKey.RISCV64SharedText
import Proofs.Ed25519PublicKey.RISCV64ExpandPruneSail
import Proofs.Poly1305.RISCV64BlocksGrants

namespace Crypto.Ed25519.Expand.RISCV64

open Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr Access Width)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm FrameSlot frameSlots)
open Crypto.ARM64.Imported (allPerm_true_iff)
open Crypto.Keccak256 (byteLength)

private abbrev image := expandImage

structure ExpandPruneMemory (base : Addr) (s : CPU) : Prop where
  text : CallerText image base 138 s
  origin : s.pc = base + 78#64
  even : s.pc.toNat % 2 = 0
  output : RAMWindow (s.reg 8#5) 32
  lowRead : s.mem.canRead (s.reg 8#5) 1 = true
  highRead : s.mem.canRead (s.reg 8#5 + 31#64) 1 = true
  lowWrite : s.mem.canWrite (s.reg 8#5) 1 = true
  highWrite : s.mem.canWrite (s.reg 8#5 + 31#64) 1 = true
  stack : RAMWindow (s.reg 2#5 + 64#64) 104
  aligned : (s.reg 2#5 + 64#64).toNat % 8 = 0
  savedRead : ∀ j < 104, s.mem.canRead (s.reg 2#5 + 64#64 + BitVec.ofNat 64 j) 1 = true

private theorem load_data (s : CPU) :
    dataEvents clampLoadCode s = [.read (s.reg 8#5) .byte, .write (s.reg 8#5) .byte,
      .read (s.reg 8#5 + 31#64) .byte] := by
  simp (config := {decide := true}) [clampLoadCode, dataEvents, Crypto.Poly1305.RISCV64.scalar, Crypto.SHA512Block.RISCV64.scalar, Op.accesses, Op.step,
    Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Op.accesses, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.reg_put,
    Crypto.RISCV64.reg_advance, Crypto.RISCV64.reg_write]

private theorem byteAtClamp (j : Fin 4) :
    (image.flatMap Array.toList)[98 + j.val]! = clampOrImage[j.val]! := by
  revert j
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem ed25519Prune_fromMemory {base : Addr} {s : CPU} (entry : ExpandPruneMemory base s) :
    PrunePlacement s := by
  let loaded := clampLoaded s
  let masked := clampMasked s
  let output := runPrune s
  have lowRAM : RAMWindow (s.reg 8#5) 1 := by
    simpa only [BitVec.add_zero] using entry.output.offset (k := 0) (size := 1) (by decide) (by decide)
  have highRAM : RAMWindow (s.reg 8#5 + 31#64) 1 := entry.output.offset (k := 31) (size := 1) (by decide) (by decide)
  have reads (a : Access) (m : a ∈ dataEvents clampLoadCode s) :
      a.permitted s.mem = true ∧ RAMWindow a.span.1 a.span.2 := by
    rw [load_data] at m
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl
    · exact ⟨by simpa [Access.permitted, Width.bytes, Nat.mod_one] using entry.lowRead, lowRAM⟩
    · exact ⟨by simpa [Access.permitted, Width.bytes, Nat.mod_one] using entry.lowWrite, lowRAM⟩
    · exact ⟨by simpa [Access.permitted, Width.bytes, Nat.mod_one] using entry.highRead, highRAM⟩
  have split : image.take 32 ++ clampLoadImage ++ image.drop 37 = image := by decide +kernel
  have load : SegmentAccess clampLoadImage clampLoadCode s loaded :=
    segmentFromLoadedText base (image.take 32) clampLoadImage (image.drop 37) clampLoadCode
      entry.origin entry.even (by rw [split]; exact entry.text.loaded) 138 entry.text.ram entry.text.exec
      (by decide +kernel) (by unfold ChunkPacked; decide +kernel)
      (fun a h => (reads a h).1) (fun a h => (reads a h).2)
  have known := entry.text.segment load (by decide +kernel) rfl
  have moved : loaded.pc = s.pc + 20#64 := by
    change s.pc + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 = _
    simp only [BitVec.add_assoc]
    rfl
  have loadedPC : loaded.pc = base + 98#64 := by rw [moved, entry.origin, BitVec.add_assoc]; rfl
  have loadedEven : loaded.pc.toNat % 2 = 0 := by rw [moved]; exact forwardEven s.pc 20 entry.even (by decide)
  have fetch : FetchPlacement loaded.mem loaded.pc := by
    refine ⟨loadedEven, ?_, ?_⟩
    · rw [loadedPC]
      exact known.ram.offset (k := 98) (size := 4) (by decide) (by decide)
    · rw [loadedPC]
      apply (allPerm_true_iff _ _ _ _).mpr
      intro i fit
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact (allPerm_true_iff _ _ _ _).mp known.exec _ (by omega)
  have opcode (i : Nat) (fit : i < clampOrImage.size) :
      loaded.mem.read8 (loaded.pc + BitVec.ofNat 64 i) = clampOrImage[i]!.toBitVec := by
    have small : i < 4 := fit
    have bound : 98 + i < byteLength image := by
      have len : 102 ≤ byteLength image := by decide +kernel
      omega
    have value := known.loaded (98 + i) bound
    rw [loadedPC, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact (congrArg UInt8.toBitVec value).trans (congrArg UInt8.toBitVec (byteAtClamp ⟨i, small⟩))
  have maskPC : masked.pc = base + 102#64 := by
    change loaded.pc + 4#64 = _
    rw [loadedPC, BitVec.add_assoc]
    rfl
  have maskEven : masked.pc.toNat % 2 = 0 := forwardEven loaded.pc 4 loadedEven (by decide)
  have sameMem : masked.mem = loaded.mem := rfl
  have maskText : CallerText image base 138 masked := by
    refine ⟨?_, known.ram, ?_, known.length⟩
    · intro i fit
      change UInt8.ofBitVec (masked.mem.read8 (base + BitVec.ofNat 64 i)) = _
      rw [sameMem]
      exact known.loaded i fit
    · rw [sameMem]
      exact known.exec
  have preservedR8 : masked.reg 8#5 = s.reg 8#5 := by
    have after : loaded.reg 8#5 = s.reg 8#5 := execute_keeps_register clampLoadCode s 8#5 rfl
    change ((loaded.advance 4).put 5#5 _).reg 8#5 = _
    rw [Crypto.RISCV64.reg_put, if_neg (by decide : (8#5 : Crypto.RISCV64.Reg) ≠ 0),
      if_neg (by decide : (8#5 : Crypto.RISCV64.Reg) ≠ 5#5), Crypto.RISCV64.reg_advance]
    exact after
  have storeGrant (a : Access) (m : a ∈ dataEvents clampStoreCode masked) :
      a.permitted masked.mem = true ∧ RAMWindow a.span.1 a.span.2 := by
    change a ∈ [.write (masked.reg 8#5 + 31#64) .byte] at m
    rw [List.mem_singleton] at m
    subst a
    rw [sameMem, preservedR8]
    refine ⟨?_, highRAM⟩
    simp only [Access.permitted, Width.bytes, Nat.mod_one, beq_self_eq_true, Bool.true_and]
    change (execute clampLoadCode s).mem.canWrite (s.reg 8#5 + 31#64) 1 = true
    rw [(execute_grants clampLoadCode s _ 1).1]
    exact entry.highWrite
  have storeSplit : image.take 38 ++ clampStoreImage ++ image.drop 39 = image := by decide +kernel
  have store : SegmentAccess clampStoreImage clampStoreCode masked (execute clampStoreCode masked) :=
    segmentFromLoadedText base (image.take 38) clampStoreImage (image.drop 39) clampStoreCode maskPC maskEven
      (by rw [storeSplit]; exact maskText.loaded) 138 maskText.ram maskText.exec
      (by decide +kernel) (by unfold ChunkPacked; decide +kernel)
      (fun a h => (storeGrant a h).1) (fun a h => (storeGrant a h).2)
  have outText : CallerText image base 138 output := by
    change CallerText image base 138 (runPrune s)
    rw [runPrune_split]
    exact maskText.segment store (by decide +kernel) rfl
  have out := runPrune_effect s
  have outPC : output.pc = base + 106#64 := by
    rw [show output.pc = _ from out.pc, entry.origin, BitVec.add_assoc]
    rfl
  have outEven : output.pc.toNat % 2 = 0 := by
    rw [show output.pc = _ from out.pc]
    exact forwardEven s.pc 28 entry.even (by decide)
  have leaveSplit : image.take 39 ++ expandReturnImage = image := List.take_append_drop 39 _
  have leaveGrant (a : Access) (h : a ∈ dataEvents (callerLeave 64) output) :
      a.permitted output.mem = true ∧ RAMWindow a.span.1 a.span.2 := by
    rw [caller_return_events] at h
    obtain ⟨slot, member, rfl⟩ := List.mem_map.mp h
    have checked : List.all frameSlots (fun slot : FrameSlot => decide (slot.index < 13)) = true := by decide +kernel
    have fit := of_decide_eq_true (List.all_eq_true.mp checked slot member)
    have pos : frameSlotAddress 64 output slot = s.reg 2#5 + 64#64 + wordOffset slot.index := by
      unfold frameSlotAddress savedOffset wordOffset
      rw [show output.reg 2#5 = _ from out.stack, BitVec.ofNat_add, BitVec.add_assoc]
    simp only [Access.permitted, Width.bytes, Access.span, Bool.and_eq_true, beq_iff_eq, pos]
    have even : (wordOffset slot.index).toNat % 8 = 0 := by rw [wordOffset, BitVec.toNat_ofNat]; omega
    refine ⟨⟨aligned_add _ _ entry.aligned even, ?_⟩,
      entry.stack.offset (k := 8 * slot.index) (size := 8) (by omega) (by decide)⟩
    apply Crypto.ARM64.Imported.caller_read_of_bytes
    intro j small
    rw [show output.mem = _ from congrArg CPU.mem (runPrune_split s)]
    apply (execute_grants clampStoreCode masked _ 1).2
    rw [sameMem]
    apply (execute_grants clampLoadCode s _ 1).2
    rw [wordOffset, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact entry.savedRead _ (by omega)
  have leave : SegmentAccess expandReturnImage (callerLeave 64) output (expandAfterPrune s) :=
    segmentFromLoadedText base (image.take 39) expandReturnImage [] (callerLeave 64)
      outPC outEven (by rw [List.append_nil, leaveSplit]; exact outText.loaded) 138 outText.ram outText.exec
      (by decide +kernel) (by unfold ChunkPacked; decide +kernel)
      (fun a h => (leaveGrant a h).1) (fun a h => (leaveGrant a h).2)
  exact ⟨load, fetch, opcode, store, leave⟩

end Crypto.Ed25519.Expand.RISCV64
