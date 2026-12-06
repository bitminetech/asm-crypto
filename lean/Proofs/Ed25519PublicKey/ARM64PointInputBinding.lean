import Proofs.Ed25519PublicKey.ARM64SnapshotRead
import Proofs.Ed25519PublicKey.ARM64PointFootprint

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.Ed25519.PublicKey.RISCV64 (PointOperation)
open Crypto.Reference.SHA512Block (Word)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_outside)
open Crypto.ARM64.Imported (address_delta)

private theorem copiedAbove (op : PointOperation) (s t : Arm64.State)
    (ptr : t.readReg64 .x15 = s.sp - 96#64 - (coreLocals op).zeroExtend 64)
    (sourceOff destOff : Nat) (sourceFit : sourceOff ≤ 256) (destFit : destOff ≤ 256)
    (i : Fin 4) (j : Fin 128) :
    32 ≤ (s.sp + BitVec.ofNat 64 sourceOff + BitVec.ofNat 64 j.val - snapshotTarget t destOff i.val).toNat := by
  have limits := frameBounds op
  have upper : pointFrameBytes op + (sourceOff + j.val) < 2^64 := by have := j.isLt; omega
  have lower : destOff + 32 * i.val < 2^64 := by have := i.isLt; omega
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, callerAbove_local op s.sp (sourceOff + j.val), snapshotTarget, ptr,
    shifted_delta]
  apply gapNat _ _ 32 upper
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt lower]
  have := i.isLt
  omega

private theorem sourceAboveSeparate (op : PointOperation) (s t : Arm64.State) (source : Arm64.Reg)
    (ptr : t.readReg64 .x15 = s.sp - 96#64 - (coreLocals op).zeroExtend 64)
    (sourceOff destOff : Nat) (sourceFit : sourceOff ≤ 256) (destFit : destOff ≤ 256)
    (bound : t.readReg64 source = s.sp + BitVec.ofNat 64 sourceOff) :
    SnapshotSourceSeparate t source destOff :=
  ⟨fun i j => by
    rw [bound]
    exact copiedAbove op s t ptr sourceOff destOff sourceFit destFit i j⟩

set_option maxRecDepth 8192 in
private theorem pointTarget_readsAbove (op : PointOperation) (s : Arm64.State) (frame : SnapshotFrameGrant s)
    (off : Nat) (small : off ≤ 256) :
    pointAt (pointTarget op s) (s.sp + BitVec.ofNat 64 off) = pointAt s (s.sp + BitVec.ofNat 64 off) := by
  apply pointAt_of_cells
  intro j
  rw [pointTarget_memory op s frame]
  apply writeWords_outside _ _ _ 12
  have first : s.sp + BitVec.ofNat 64 off = s.sp - 96#64 + BitVec.ofNat 64 (96 + off) := by
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]
  have pos :
      s.sp + BitVec.ofNat 64 off + BitVec.ofNat 64 j.val =
        s.sp - 96#64 + BitVec.ofNat 64 (96 + off + j.val) := by
    rw [first]
    simp only [BitVec.ofNat_add, BitVec.add_assoc]
  rw [pos, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := j.isLt; omega)]
  omega

private theorem stackPoint_zero (s : Arm64.State) : stackPoint s 0 = pointAt s s.sp := by
  unfold stackPoint pointAt fieldArgument
  simp

private theorem stackPoint_alternate (s : Arm64.State) :
    stackPoint s 128 = pointAt s (s.sp + 128#64) := by
  unfold stackPoint pointAt fieldArgument
  simp only [BitVec.add_assoc]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem pointLeft_reads (op : PointOperation) (s : Arm64.State) (frame : SnapshotFrameGrant s)
    (left : SnapshotSequenceGrant (pointTarget op s) .x1 0)
    (sourceOff : Nat) (small : sourceOff ≤ 256) (source : s.readReg64 .x1 = s.sp + BitVec.ofNat 64 sourceOff) :
    stackPoint (pointLeft op s) 0 = pointAt s (s.sp + BitVec.ofNat 64 sourceOff) := by
  let before := pointTarget op s
  have ptr : before.readReg64 .x15 = s.sp - 96#64 - (coreLocals op).zeroExtend 64 :=
    pointTarget_stack op s frame
  have sourceAddr : before.readReg64 .x1 = s.sp + BitVec.ofNat 64 sourceOff :=
    (pointTarget_argument op s frame .x1 (.inl rfl)).trans source
  have separate := sourceAboveSeparate op s before .x1 ptr sourceOff 0 small (by decide) sourceAddr
  have point := snapshotPrefix_point before .x1 0 (.inl rfl) left separate (by decide)
  have shape : snapshotPrefix before .x1 0 4 = pointLeft op s := snapshotPrefix_code _ _ _ _
  have asStack : (pointLeft op s).sp = before.readReg64 .x15 := by
    have geometry := snapshotPrefix_geometry before .x1 0 (.inl rfl) left 4 (by decide)
    rw [← shape, geometry.1]
    unfold before pointTarget
    exact capture_sp (pointSaved op s)
  have read : pointAt (pointLeft op s) (before.readReg64 .x15) = pointAt before (before.readReg64 .x1) := by
    rw [← shape]
    simpa using point
  rw [stackPoint_zero, asStack, read, sourceAddr]
  exact pointTarget_readsAbove op s frame sourceOff small

private theorem leftCopy_shape (s : Arm64.State) :
    snapshotPrefix (pointTarget .addition s) .x1 0 4 = pointLeft .addition s := snapshotPrefix_code _ _ _ _

private theorem rightCopy_shape (s : Arm64.State) :
    snapshotPrefix (pointLeft .addition s) .x2 128 4 = pointOperands .addition s := snapshotPrefix_code _ _ _ _

set_option maxRecDepth 8192 in
private theorem pointLeft_readsAbove (s : Arm64.State) (frame : SnapshotFrameGrant s)
    (left : SnapshotSequenceGrant (pointTarget .addition s) .x1 0)
    (off : Nat) (small : off ≤ 256) :
    pointAt (pointLeft .addition s) (s.sp + BitVec.ofNat 64 off) = pointAt s (s.sp + BitVec.ofNat 64 off) := by
  let before := pointTarget .addition s
  let addr := s.sp + BitVec.ofNat 64 off
  have kept : pointAt (pointLeft .addition s) addr = pointAt before addr := by
    apply pointAt_of_cells
    intro j
    have outside (i : Nat) (hi : i < 4) :
        32 ≤ (addr + BitVec.ofNat 64 j.val - snapshotDst before (0 + 32 * i)).toNat := by
      rw [Nat.zero_add, snapshotDst, snapshotOffset_normalized _ (by omega)]
      simpa only [snapshotTarget, Nat.zero_add, addr] using
        copiedAbove .addition s before (pointTarget_stack .addition s frame) off 0 small (by decide) ⟨i, hi⟩ j
    have bytes := snapshotPrefix_outside before .x1 0 (.inl rfl) left (addr + BitVec.ofNat 64 j.val) 4
      (by decide) outside
    rw [← leftCopy_shape]
    exact bytes
  exact kept.trans (pointTarget_readsAbove .addition s frame off small)

private theorem pointLeft_sp (s : Arm64.State)
    (left : SnapshotSequenceGrant (pointTarget .addition s) .x1 0) :
    (pointLeft .addition s).sp = (pointLeft .addition s).readReg64 .x15 := by
  have geometry := snapshotPrefix_geometry (pointTarget .addition s) .x1 0 (.inl rfl) left 4 (by decide)
  rw [← leftCopy_shape]
  exact geometry.1.trans ((capture_sp (pointSaved .addition s)).trans geometry.2.1.symm)

private theorem rightOfLeftGap (i : Fin 4) (j : Fin 128) :
    32 ≤ (BitVec.ofNat 64 j.val - BitVec.ofNat 64 (128 + 32 * i.val)).toNat :=
  (show ∀ (a : Fin 4) (b : Fin 128),
    32 ≤ (BitVec.ofNat 64 b.val - BitVec.ofNat 64 (128 + 32 * a.val)).toNat by decide +kernel) i j

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2100000 in
theorem pointOperands_leftAddition (s : Arm64.State) (frame : SnapshotFrameGrant s)
    (left : SnapshotSequenceGrant (pointTarget .addition s) .x1 0)
    (right : SnapshotSequenceGrant (pointLeft .addition s) .x2 128)
    (sourceOff : Nat) (small : sourceOff ≤ 256) (source : s.readReg64 .x1 = s.sp + BitVec.ofNat 64 sourceOff) :
    stackPoint (pointOperands .addition s) 0 = pointAt s (s.sp + BitVec.ofNat 64 sourceOff) := by
  let before := pointLeft .addition s
  have geometry := snapshotPrefix_geometry before .x2 128 (.inr rfl) right 4 (by decide)
  have stack : (pointOperands .addition s).sp = before.sp := by
    rw [← rightCopy_shape]
    exact geometry.1
  have kept : pointAt (pointOperands .addition s) before.sp = pointAt before before.sp := by
    apply pointAt_of_cells
    intro j
    have outside (i : Nat) (hi : i < 4) :
        32 ≤ (before.sp + BitVec.ofNat 64 j.val - snapshotDst before (128 + 32 * i)).toNat := by
      rw [snapshotDst, snapshotOffset_normalized _ (by omega), ← pointLeft_sp s left, shifted_delta]
      exact rightOfLeftGap ⟨i, hi⟩ j
    rw [← rightCopy_shape]
    exact snapshotPrefix_outside before .x2 128 (.inr rfl) right
      (before.sp + BitVec.ofNat 64 j.val) 4 (by decide) outside
  rw [stackPoint_zero, stack, kept, ← stackPoint_zero]
  exact pointLeft_reads .addition s frame left sourceOff small source

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2200000 in
theorem pointOperands_rightAddition (s : Arm64.State) (frame : SnapshotFrameGrant s)
    (left : SnapshotSequenceGrant (pointTarget .addition s) .x1 0)
    (right : SnapshotSequenceGrant (pointLeft .addition s) .x2 128)
    (sourceOff : Nat) (small : sourceOff ≤ 256) (source : s.readReg64 .x2 = s.sp + BitVec.ofNat 64 sourceOff) :
    stackPoint (pointOperands .addition s) 128 = pointAt s (s.sp + BitVec.ofNat 64 sourceOff) := by
  let before := pointLeft .addition s
  have ptr : before.readReg64 .x15 = s.sp - 96#64 - (coreLocals .addition).zeroExtend 64 :=
    pointLeft_localBase .addition s frame left
  have sourceAddr : before.readReg64 .x2 = s.sp + BitVec.ofNat 64 sourceOff := by
    change (pointLeft .addition s).readReg64 .x2 = _
    rw [← leftCopy_shape]
    exact (snapshotPrefix_argument (.inl rfl) left .x2 (.inr rfl) 4 (by decide)).trans
      ((pointTarget_argument .addition s frame .x2 (.inr rfl)).trans source)
  have separate := sourceAboveSeparate .addition s before .x2 ptr sourceOff 128 small (by decide) sourceAddr
  have point := snapshotPrefix_point before .x2 128 (.inr rfl) right separate (by decide)
  have geometry := snapshotPrefix_geometry before .x2 128 (.inr rfl) right 4 (by decide)
  have stack : (pointOperands .addition s).sp = before.readReg64 .x15 := by
    rw [← rightCopy_shape]
    exact geometry.1.trans (pointLeft_sp s left)
  rw [stackPoint_alternate, stack, ← rightCopy_shape]
  have read : pointAt (snapshotPrefix before .x2 128 4) (before.readReg64 .x15 + 128#64) =
      pointAt before (before.readReg64 .x2) := point
  rw [read, sourceAddr]
  exact pointLeft_readsAbove s frame left sourceOff small

end Crypto.Ed25519.PublicKey.ARM64
