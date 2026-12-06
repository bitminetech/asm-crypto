import Proofs.Ed25519PublicKey.ARM64SnapshotSequence
import Proofs.Ed25519PublicKey.ARM64PointLocalResult

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.Poly1305.ARM64 (leave_caller releaseLocals)
open Crypto.HMACSHA256.ARM64 (frameMem savedRegister writeWords_word read64_eq_of_cells restored_register)
open Crypto.Ed25519.PublicKey.RISCV64 (PointOperation callSlots)

set_option maxRecDepth 8192 in
theorem pointFieldPrefix_outside {op base s} (place : PointCorePlacement op base s)
    (p : BitVec 64) (n : Nat) (valid : n ≤ (pointCallList op).length)
    (destinations : ∀ slot ∈ op.slots, 32 ≤ (p - fieldArgument slot (pointOperands op s)).toNat)
    (scratch : 64 ≤ (p - ((pointOperands op s).sp - 64#64)).toNat) :
    (pointFieldPrefix op s n).mem.cells p = (pointOperands op s).mem.cells p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let i : Fin (pointCallList op).length := ⟨n, by omega⟩
    let mid := pointFieldPrefix op s n
    have ran := pointField_result op i mid (place.calls i).callee
    have offset := (argument_stable place n (by omega) (callAt op i).destination)
    have stack := (prefix_keeps place n (by omega)).1
    have slot : (callAt op i).destination ∈ op.slots := by
      rw [callAt_eq op i]
      let j : Fin op.callCount := ⟨n, by have := i.isLt; simpa only [pointCallCount op] using this⟩
      exact (callSlots op j).1
    have apart : 32 ≤ (p - fieldArgument (callAt op i).destination mid).toNat := by
      rw [offset]
      exact destinations _ slot
    have frame : (callAt op i).operation = .mul → 64 ≤ (p - (mid.sp - 64#64)).toNat := by
      rw [stack]
      exact fun _ => scratch
    rw [pointFieldPrefix, dif_pos i.isLt]
    exact (ran.outside p apart frame).trans (ih (by omega))

private def saveOffset (op : PointOperation) (j : Fin 96) : BitVec 64 :=
  (coreLocals op).zeroExtend 64 + BitVec.ofNat 64 j.val

private theorem slotGap (op : PointOperation) :
    ∀ (i : Fin op.slots.length) (j : Fin 96),
      32 ≤ (saveOffset op j - slotOffset op op.slots[i.val]).toNat := by
  cases op <;> decide +kernel

private theorem scratchGap (op : PointOperation) :
    ∀ j : Fin 96, 64 ≤ (saveOffset op j - (-64#64)).toNat := by
  cases op <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem pointWorked_savedByte {op base s} (place : PointCorePlacement op base s)
    (frame : SnapshotFrameGrant s) (left : SnapshotSequenceGrant (pointTarget op s) .x1 0)
    (right : op = .addition → SnapshotSequenceGrant (pointLeft op s) .x2 128)
    (dest : s.readReg64 .x0 = s.sp + parentResultOffset op) (j : Fin 96) :
    let p := s.sp - 96#64 + BitVec.ofNat 64 j.val
    (pointWorked op s).mem.cells p = (frameMem s 96#64).cells p := by
  let p := s.sp - 96#64 + BitVec.ofNat 64 j.val
  let initial := pointOperands op s
  have stack : initial.sp = s.sp - 96#64 - (coreLocals op).zeroExtend 64 :=
    (pointOperands_geometry op s frame left right).1
  have target := pointOperands_destinationOffset op s frame left right dest
  have position : p = initial.sp + saveOffset op j := by
    unfold saveOffset
    rw [stack, ← BitVec.add_assoc, BitVec.sub_add_cancel]
  have gap (slot) (held : slot ∈ op.slots) :
      32 ≤ (p - fieldArgument slot initial).toNat := by
    obtain ⟨i, fits, entry⟩ := List.mem_iff_getElem.mp held
    have check := slotGap op ⟨i, fits⟩ j
    dsimp only at check
    rw [entry] at check
    rw [position, slot_address op initial target, shifted_delta]
    exact check
  have scratch : 64 ≤ (p - (initial.sp - 64#64)).toNat := by
    rw [position, BitVec.sub_eq_add_neg initial.sp, shifted_delta]
    exact scratchGap op j
  exact (pointFieldPrefix_outside place p (pointCallList op).length (by omega) gap scratch).trans
    (pointOperands_savedByte op s frame left right j)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem pointWorked_savedWords {op base s} (place : PointCorePlacement op base s)
    (frame : SnapshotFrameGrant s) (left : SnapshotSequenceGrant (pointTarget op s) .x1 0)
    (right : op = .addition → SnapshotSequenceGrant (pointLeft op s) .x2 128)
    (dest : s.readReg64 .x0 = s.sp + parentResultOffset op) (i : Fin 12) :
    (pointWorked op s).mem.read64 (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) =
      s.readReg64 (savedRegister i.val) := by
  have bytes : (pointWorked op s).mem.read64 (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) =
      (frameMem s 96#64).read64 (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) := by
    apply read64_eq_of_cells
    intro j
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact pointWorked_savedByte place frame left right dest ⟨8 * i.val + j.val, by have := i.isLt; have := j.isLt; omega⟩
  exact bytes.trans (writeWords_word _ _ _ 12 i.val i.isLt (by decide))

set_option maxRecDepth 8192 in
theorem pointReturned_registers {op base s} (place : PointCorePlacement op base s)
    (frame : SnapshotFrameGrant s) (left : SnapshotSequenceGrant (pointTarget op s) .x1 0)
    (right : op = .addition → SnapshotSequenceGrant (pointLeft op s) .x2 128)
    (dest : s.readReg64 .x0 = s.sp + parentResultOffset op)
    (ready : PointReturnRead op s) :
    ∀ i : Fin 12, (pointReturned op s).readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val) := by
  have sp : (pointWorked op s).sp = s.sp - 96#64 - (coreLocals op).zeroExtend 64 :=
    (prefix_keeps place (pointCallList op).length (by omega)).1.trans
      (pointOperands_geometry op s frame left right).1
  have base : (pointWorked op s).sp + (coreLocals op).zeroExtend 64 = s.sp - 96#64 := by
    rw [sp, BitVec.sub_add_cancel]
  intro i
  unfold pointReturned pointRestoreCode
  rw [leave_caller _ _ ready.aligned ready.readable, restored_register]
  change (pointWorked op s).mem.read64 ((pointWorked op s).sp + (coreLocals op).zeroExtend 64 +
    BitVec.ofNat 64 (8 * i.val)) = _
  rw [base]
  exact pointWorked_savedWords place frame left right dest i

end Crypto.Ed25519.PublicKey.ARM64
