import Proofs.Ed25519PublicKey.ARM64PointCallerFrame

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.Ed25519.PublicKey.RISCV64 (PointOperation DataArg)
open Crypto.Reference.SHA512Block (Word)
open Crypto.ARM64.Imported (address_delta)

def pointFrameBytes (op : PointOperation) : Nat := 96 + (coreLocals op).toNat

theorem callerAbove_local (op : PointOperation) (sp : Word) (off : Nat) :
    sp + BitVec.ofNat 64 off =
      (sp - 96#64 - (coreLocals op).zeroExtend 64) + BitVec.ofNat 64 (pointFrameBytes op + off) := by
  cases op
  · change _ = sp - 96#64 - 576#64 + BitVec.ofNat 64 (672 + off)
    rw [BitVec.sub_sub, show 96#64 + 576#64 = BitVec.ofNat 64 672 from rfl,
      BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]
  · change _ = sp - 96#64 - 384#64 + BitVec.ofNat 64 (480 + off)
    rw [BitVec.sub_sub, show 96#64 + 384#64 = BitVec.ofNat 64 480 from rfl,
      BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]

theorem gapNat (upper : Nat) (lower : Word) (size : Nat)
    (fits : upper < 2 ^ 64) (apart : lower.toNat + size ≤ upper) :
    size ≤ (BitVec.ofNat 64 upper - lower).toNat := by
  have ordered : lower ≤ BitVec.ofNat 64 upper := by
    rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
    omega
  rw [BitVec.toNat_sub_of_le ordered, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
  omega

private theorem operandExtent (op : PointOperation) :
    ∀ i : Fin op.slots.length,
      (slotOffset op (op.slots[i.val])).toNat + 32 ≤
        pointFrameBytes op + (parentResultOffset op).toNat + 128 := by
  cases op <;> decide +kernel

private theorem slotLowerUpper (op : PointOperation) :
    ∀ i : Fin op.slots.length, let slot := op.slots[i.val]
      (slot.base = 2#5 → (slotOffset op slot).toNat + 32 ≤ pointFrameBytes op) ∧
        (slot.base = 8#5 → pointFrameBytes op + (parentResultOffset op).toNat ≤ (slotOffset op slot).toNat) := by
  cases op <;> decide +kernel

private theorem wrappedGap (upper : Nat) (lower : Word)
    (fits : upper < 2^64) (lowerLimit : lower.toNat ≤ 1024) (before : upper < lower.toNat) :
    32 ≤ (BitVec.ofNat 64 upper - lower).toNat := by
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem slotBoundTable (op : PointOperation) :
    ∀ i : Fin op.slots.length, (slotOffset op (op.slots[i.val])).toNat ≤ 1024 := by
  cases op <;> decide +kernel

private theorem boundedSlot (op : PointOperation) (slot : DataArg) (member : slot ∈ op.slots) :
    (slotOffset op slot).toNat ≤ 1024 := by
  obtain ⟨i, fits, equal⟩ := List.mem_iff_getElem.mp member
  have actual := slotBoundTable op ⟨i, fits⟩
  dsimp only at actual
  rwa [equal] at actual

theorem frameBounds (op : PointOperation) : 480 ≤ pointFrameBytes op ∧ pointFrameBytes op ≤ 672 := by
  cases op <;> decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem pointReturned_keepsOutside {op base s} (place : PointCorePlacement op base s)
    (frame : SnapshotFrameGrant s) (left : SnapshotSequenceGrant (pointTarget op s) .x1 0)
    (right : op = .addition → SnapshotSequenceGrant (pointLeft op s) .x2 128)
    (dest : s.readReg64 .x0 = s.sp + parentResultOffset op)
    (ready : PointReturnRead op s) (off : Nat)
    (apart : off < (parentResultOffset op).toNat ∨ (parentResultOffset op).toNat + 128 ≤ off)
    (bounded : off ≤ 1024) :
    let p := s.sp + BitVec.ofNat 64 off
    (pointReturned op s).mem.cells p = s.mem.cells p := by
  let p := s.sp + BitVec.ofNat 64 off
  let localBase := s.sp - 96#64 - (coreLocals op).zeroExtend 64
  let upper := pointFrameBytes op + off
  let entry := pointOperands op s
  have frameLimits := frameBounds op
  have pos : p = localBase + BitVec.ofNat 64 upper := callerAbove_local op s.sp off
  have small : upper < 2^64 := by unfold upper; omega
  have stack : entry.sp = localBase := (pointOperands_geometry op s frame left right).1
  have target := pointOperands_destinationOffset op s frame left right dest
  have savedGap : 96 ≤ (p - (s.sp - 96#64)).toNat := by
    have saved : p = s.sp - 96#64 + BitVec.ofNat 64 (96 + off) := by
      dsimp only [p]
      rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]
    rw [saved, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  have copyGap (t : Arm64.State) (ptr : t.readReg64 .x15 = localBase)
      (destOff : Nat) (fit : destOff ≤ 224) : 32 ≤ (p - snapshotDst t destOff).toNat := by
    rw [snapshotDst, ptr, pos, shifted_delta]
    apply gapNat upper _ 32 small
    have exactOff : ((BitVec.ofNat 12 destOff).zeroExtend 64).toNat = destOff := by
      rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth_of_le (by decide : 12 ≤ 64),
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : destOff < 2^12)]
    rw [exactOff]
    unfold upper
    omega
  have snapshot := pointOperands_outside op s frame left right p savedGap
    (fun i hi => copyGap _ (pointTarget_stack op s frame) (32 * i) (by omega))
    (fun i hi => copyGap _ (pointLeft_localBase op s frame left) (128 + 32 * i) (by omega))
  have fields (slot) (member : slot ∈ op.slots) : 32 ≤ (p - fieldArgument slot entry).toNat := by
    obtain ⟨i, fits, equal⟩ := List.mem_iff_getElem.mp member
    have range := operandExtent op ⟨i, fits⟩
    have slots := slotLowerUpper op ⟨i, fits⟩
    dsimp only at range slots
    rw [equal] at range slots
    rw [slot_address op entry target, stack, pos, shifted_delta]
    rcases apart with before | after
    · cases slot with
      | stack off' =>
        have stored := slots.1 rfl
        exact gapNat upper _ 32 small (by unfold upper; omega)
      | result off' =>
        have upperSlot := slots.2 rfl
        exact wrappedGap upper _ small (boundedSlot op _ member) (by unfold upper; omega)
    · exact gapNat upper _ 32 small (by unfold upper; omega)
  have scratch : 64 ≤ (p - (entry.sp - 64#64)).toNat := by
    have below : p = entry.sp - 64#64 + BitVec.ofNat 64 (64 + upper) := by
      have addend : BitVec.ofNat 64 (64 + upper) = 64#64 + BitVec.ofNat 64 upper :=
        BitVec.ofNat_add _ _
      rw [stack, pos, addend, ← BitVec.add_assoc, BitVec.sub_add_cancel]
    rw [below, address_delta, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by unfold upper; omega : 64 + upper < 2^64)]
    omega
  rw [pointReturned_mem ready]
  exact (pointFieldPrefix_outside place p (pointCallList op).length (by omega) fields scratch).trans snapshot

theorem pointReturned_keepsAbove {op base s} (place : PointCorePlacement op base s)
    (frame : SnapshotFrameGrant s) (left : SnapshotSequenceGrant (pointTarget op s) .x1 0)
    (right : op = .addition → SnapshotSequenceGrant (pointLeft op s) .x2 128)
    (dest : s.readReg64 .x0 = s.sp + parentResultOffset op)
    (ready : PointReturnRead op s) (off : Nat) (above : (parentResultOffset op).toNat + 128 ≤ off)
    (bounded : off ≤ 1024) :
    let p := s.sp + BitVec.ofNat 64 off
    (pointReturned op s).mem.cells p = s.mem.cells p :=
  pointReturned_keepsOutside place frame left right dest ready off (.inr above) bounded

end Crypto.Ed25519.PublicKey.ARM64
