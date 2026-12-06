import Proofs.Ed25519PublicKey.ARM64CallerPointFieldSequence
import Proofs.Ed25519PublicKey.ARM64SnapshotTrace

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.Ed25519.PublicKey.RISCV64 (PointOperation)
open Crypto.Poly1305.ARM64 (enter_caller leave_caller)
open Crypto.Reference.SHA512Block (Word)

structure PointCoreCaller (op : PointOperation) (root base : Word) (s : Arm64.State) : Prop where
  pc : s.pc = base
  live : s.status = .Running
  sp : s.sp = root - 768#64
  destination : s.readReg64 .x0 = pointStackAddress root (pointOutputStart op)
  left : s.readReg64 .x1 = s.sp
  right : op = .addition → s.readReg64 .x2 = s.sp + 256#64
  rights : PointStackGrants root s
  images : LinkedPointFieldImages op base s
  coefficient : op = .addition → ∀ i : Fin 4, s.mem.canRead (base + 3080#64 + BitVec.ofNat 64 (i.val * 8)) 8 = true
  stackFits : 1504 ≤ root.toNat
  stackAligned : root &&& 15#64 = 0#64

private theorem pointSavedCursor (op : PointOperation) (s : Arm64.State) (frame : SnapshotFrameGrant s) :
    (pointSaved op s).pc = s.pc + 32#64 ∧ (pointSaved op s).status = s.status := by
  unfold pointSaved pointSaveCode
  rw [enter_caller s (coreLocals op) frame.aligned frame.frameAligned frame.write]
  refine ⟨?_, rfl⟩
  change s.pc + 28#64 + 4#64 = s.pc + 32#64
  rw [BitVec.add_assoc]
  rfl

private theorem captureCursor (s : Arm64.State) :
    (runDecoded captureSetup s).pc = s.pc + 8#64 ∧ (runDecoded captureSetup s).status = s.status := by
  refine ⟨?_, rfl⟩
  change s.pc + 4#64 + 4#64 = s.pc + 8#64
  rw [BitVec.add_assoc]
  rfl

private theorem pointTargetCursor (op : PointOperation) (s : Arm64.State) :
    (pointTarget op s).pc = (pointSaved op s).pc + 8#64 ∧ (pointTarget op s).status = (pointSaved op s).status :=
  captureCursor (pointSaved op s)

private theorem snapshotStatus (s : Arm64.State) (source : Arm64.Reg) (offset : Nat)
    (side : source = .x1 ∨ source = .x2) (grant : SnapshotSequenceGrant s source offset) :
    ∀ n ≤ 4, (snapshotPrefix s source offset n).status = s.status := by
  intro n bound
  induction n with
  | zero => rfl
  | succ n ih =>
    let i : Fin 4 := ⟨n, by omega⟩
    exact (snapshotCoordinate_effect _ source (32 * n) (offset + 32 * n) side (grant.each i)).status.trans (ih (by omega))

private theorem pointLeftCursor (op : PointOperation) (s : Arm64.State)
    (left : SnapshotSequenceGrant (pointTarget op s) .x1 0) :
    (pointLeft op s).pc = (pointTarget op s).pc + 96#64 ∧ (pointLeft op s).status = (pointTarget op s).status := by
  have shape : snapshotPrefix (pointTarget op s) .x1 0 4 = pointLeft op s := snapshotPrefix_code _ _ _ _
  rw [← shape]
  exact ⟨snapshotPrefix_pc _ .x1 0 (.inl rfl) left 4 (by decide),
    snapshotStatus _ .x1 0 (.inl rfl) left 4 (by decide)⟩

private theorem pointRightCursor (s : Arm64.State)
    (right : SnapshotSequenceGrant (pointLeft .addition s) .x2 128) :
    (pointOperands .addition s).pc = (pointLeft .addition s).pc + 96#64 ∧
      (pointOperands .addition s).status = (pointLeft .addition s).status := by
  have shape : snapshotPrefix (pointLeft .addition s) .x2 128 4 = pointOperands .addition s := snapshotPrefix_code _ _ _ _
  rw [← shape]
  exact ⟨snapshotPrefix_pc _ .x2 128 (.inr rfl) right 4 (by decide),
    snapshotStatus _ .x2 128 (.inr rfl) right 4 (by decide)⟩

private theorem addCursor (pc base off width next : Word) (h : pc = base + off) (offset : off + width = next) :
    pc + width = base + next := by rw [h, BitVec.add_assoc, offset]

private theorem snapshotOperandCursor (op : PointOperation) (base : Word) (s : Arm64.State)
    (leftPC : (pointLeft op s).pc = base + 136#64) (leftLive : (pointLeft op s).status = .Running)
    (right : op = .addition → SnapshotSequenceGrant (pointLeft op s) .x2 128) :
    (pointOperands op s).pc = base + BitVec.ofNat 64 (callSite op 0 - 12) ∧
      (pointOperands op s).status = .Running := by
  cases op with
  | addition =>
    have copied := pointRightCursor s (right rfl)
    exact ⟨copied.1.trans (addCursor _ _ 136#64 96#64 232#64 leftPC rfl), copied.2.trans leftLive⟩
  | doubling => exact ⟨leftPC, leftLive⟩

set_option maxRecDepth 8192 in
theorem pointEntryPlacement_fromSnapshots {op base s}
    (pc : s.pc = base) (live : s.status = .Running) (frame : SnapshotFrameGrant s)
    (left : SnapshotSequenceGrant (pointTarget op s) .x1 0)
    (right : op = .addition → SnapshotSequenceGrant (pointLeft op s) .x2 128) :
    PointEntryPlacement op base s ∧ (pointOperands op s).pc = base + BitVec.ofNat 64 (callSite op 0 - 12) := by
  have saved := pointSavedCursor op s frame
  have capture := pointTargetCursor op s
  have copy := pointLeftCursor op s left
  have p0 := saved.1.trans (congrArg (· + 32#64) pc)
  have p1 := capture.1.trans (addCursor _ _ 32#64 8#64 40#64 p0 rfl)
  have p2 := copy.1.trans (addCursor _ _ 40#64 96#64 136#64 p1 rfl)
  have l0 := saved.2.trans live
  have l1 := capture.2.trans l0
  have l2 := copy.2.trans l1
  have p3 := snapshotOperandCursor op base s p2 l2 right
  exact ⟨⟨p0, l0, p1, l1, p2, l2, p3.2⟩, p3.1⟩

theorem pointLocalBase (root : Word) (op : PointOperation) :
    root - 768#64 - 96#64 - (coreLocals op).zeroExtend 64 = pointStackAddress root (pointLocalsStart op) := by
  unfold pointStackAddress
  rw [BitVec.sub_sub, BitVec.sub_sub]
  have split : 1504#64 = 768#64 + (96#64 + (coreLocals op).zeroExtend 64) + BitVec.ofNat 64 (pointLocalsStart op) := by
    cases op <;> rfl
  rw [split, ← BitVec.sub_sub root (768#64 + (96#64 + (coreLocals op).zeroExtend 64)), BitVec.sub_add_cancel]

theorem pointLocalAligned {s : Arm64.State} (root : Word) (op : PointOperation)
    (stack : s.sp = pointStackAddress root (pointLocalsStart op))
    (fits : 1504 ≤ root.toNat) (aligned : root &&& 15#64 = 0#64) : s.spAligned = true := by
  have align : ((root - 768#64 - 96#64 - (coreLocals op).zeroExtend 64) &&& 15#64) = 0#64 := by
    cases op
    · rw [BitVec.sub_sub, BitVec.sub_sub]
      exact subAligned root 1440 (by omega) (by decide) aligned
    · rw [BitVec.sub_sub, BitVec.sub_sub]
      exact subAligned root 1248 (by omega) (by decide) aligned
  unfold Arm64.State.spAligned
  rw [stack, ← pointLocalBase]
  exact beq_iff_eq.mpr align

end Crypto.Ed25519.PublicKey.ARM64
