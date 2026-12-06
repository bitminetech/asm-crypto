import Proofs.Ed25519PublicKey.ARM64CallerPointCore
import Proofs.Ed25519PublicKey.ARM64PointCallerFrame

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.Ed25519.PublicKey.RISCV64 (PointOperation)
open Crypto.Poly1305.ARM64 (callerLeave leave_caller releaseLocals)
open Crypto.HMACSHA256.ARM64 (restoreState)
open Crypto.Reference.SHA512Block (Word)

structure PointCoreSnapshot (op : PointOperation) (root base : Word) (s : Arm64.State) : Prop where
  frame : SnapshotFrameGrant s
  left : SnapshotSequenceGrant (pointTarget op s) .x1 0
  right : op = .addition → SnapshotSequenceGrant (pointLeft op s) .x2 128
  first : PointEntryPlacement op base s
  operandsPC : (pointOperands op s).pc = base + BitVec.ofNat 64 (callSite op 0 - 12)
  context : LinkedPointFieldContext op root base (pointOperands op s)
  images : LinkedPointFieldImages op base (pointOperands op s)
  path : LinkedPath s (pointOperands op s)

set_option maxRecDepth 8192 in
theorem pointCore_snapshotFromCaller {op root base s} (call : PointCoreCaller op root base s) :
    PointCoreSnapshot op root base s := by
  obtain ⟨frame, left, right⟩ := pointSnapshots_fromStack call.stackFits call.stackAligned call.sp call.left call.right call.rights
  obtain ⟨first, pc⟩ := pointEntryPlacement_fromSnapshots call.pc call.live frame left right
  have path := (pointEntry_replays op base s first call.pc call.images.point).linked
  obtain ⟨events, ran⟩ := path
  have path : LinkedPath s (pointOperands op s) := ⟨events, ran⟩
  have args := pointOperands_geometry op s frame left right
  have stack : (pointOperands op s).sp = pointStackAddress root (pointLocalsStart op) := by
    rw [args.1, call.sp, pointLocalBase]
  have aligned := pointLocalAligned root op stack call.stackFits call.stackAligned
  have ctx : LinkedPointFieldContext op root base (pointOperands op s) :=
    ⟨stack, args.2.trans call.destination, aligned, call.rights.transport path,
      fun which i => ran.keepsReadable _ _ (call.coefficient which i)⟩
  exact ⟨frame, left, right, first, pc, ctx, call.images.transport path, path⟩

private theorem pointEndCursor (op : PointOperation) :
    callSite op (pointCallList op).length - 12 = pointRestoreOffset op := by cases op <;> decide +kernel

private theorem restoredStatus (s : Arm64.State) (locals : BitVec 12)
    (aligned : ((s.sp + locals.zeroExtend 64) &&& 15#64 == 0#64) = true)
    (read : ∀ i : Fin 12, s.mem.canRead (s.sp + locals.zeroExtend 64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    (runDecoded (callerLeave locals) s).status = s.status := by
  rw [leave_caller s locals aligned read]
  rfl

private theorem pointEpilogueStatus (op : PointOperation) (s : Arm64.State) (grants : PointReturnRead op s) :
    (pointReturned op s).status = (pointWorked op s).status :=
  restoredStatus (pointWorked op s) (coreLocals op) grants.aligned grants.readable

private theorem pointCore_returnReads {op root base s} (call : PointCoreCaller op root base s)
    (start : PointCoreSnapshot op root base s)
    (done : PointPrefixAdmission op root base s (pointCallList op).length) : PointReturnRead op s := by
  have original := (snapshotFrame_fromStack 768 call.stackFits call.stackAligned (by decide) (by decide) call.sp call.rights).2
  have stepped : LinkedPath s (pointWorked op s) := start.path.trans done.path
  obtain ⟨_, ran⟩ := stepped
  have stack : (pointWorked op s).sp = (pointOperands op s).sp := done.context.stack.trans start.context.stack.symm
  have slot : (pointWorked op s).sp + (coreLocals op).zeroExtend 64 = s.sp - 96#64 := by
    rw [stack, (pointOperands_geometry op s start.frame start.left start.right).1, BitVec.sub_add_cancel]
  refine ⟨?_, ?_⟩
  · rw [slot, start.frame.frameAligned]
    rfl
  · intro i
    rw [slot]
    exact ran.keepsReadable _ _ (original i)

set_option maxRecDepth 8192 in
theorem pointCore_placementFromCaller {op root base s} (call : PointCoreCaller op root base s) :
    PointCorePlacement op base s ∧ PointReturnRead op s := by
  have start := pointCore_snapshotFromCaller call
  have calls := pointCallPlacements_fromContext start.context start.images start.operandsPC start.first.snapshotsLive
  have done := pointFieldPrefix_fromContext start.context start.images start.operandsPC start.first.snapshotsLive
    (pointCallList op).length (Nat.le_refl _)
  have bytes := pointCore_returnReads call start done
  have retPC : (pointWorked op s).pc = base + BitVec.ofNat 64 (pointRestoreOffset op) := by
    rw [show (pointWorked op s).pc = _ from done.pc, pointEndCursor]
  have live := (pointEpilogueStatus op s bytes).trans done.live
  exact ⟨⟨start.first, calls, retPC, done.images.point, live⟩, bytes⟩

private theorem pointRestorePC (s : Arm64.State) (locals : BitVec 12)
    (aligned : ((s.sp + locals.zeroExtend 64) &&& 15#64 == 0#64) = true)
    (read : ∀ i : Fin 12, s.mem.canRead (s.sp + locals.zeroExtend 64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    (runDecoded (callerLeave locals) s).pc = s.mem.read64 (s.sp + locals.zeroExtend 64 + 8#64) := by
  rw [leave_caller s locals aligned read]
  rfl

structure PointCoreCallerResult (op : PointOperation) (base : Word) (s : Arm64.State) : Prop where
  placement : PointCorePlacement op base s
  frame : SnapshotFrameGrant s
  left : SnapshotSequenceGrant (pointTarget op s) .x1 0
  right : op = .addition → SnapshotSequenceGrant (pointLeft op s) .x2 128
  readable : PointReturnRead op s
  path : LinkedPath s (pointReturned op s)
  stack : (pointReturned op s).sp = s.sp
  returns : (pointReturned op s).pc = s.readReg64 .lr
  registers : ∀ i : Fin 12, (pointReturned op s).readReg64 (Crypto.HMACSHA256.ARM64.savedRegister i.val) =
    s.readReg64 (Crypto.HMACSHA256.ARM64.savedRegister i.val)

private theorem pointCallerDestination {op root base s} (call : PointCoreCaller op root base s) :
    s.readReg64 .x0 = s.sp + parentResultOffset op := by
  rw [call.destination, call.sp]
  cases op <;> unfold pointStackAddress pointOutputStart parentResultOffset
  · rw [show 1504#64 = 768#64 + 736#64 from rfl, ← BitVec.sub_sub, show BitVec.ofNat 64 864 = 736#64 + 128#64 from rfl,
        ← BitVec.add_assoc, BitVec.sub_add_cancel]
  · rw [show 1504#64 = 768#64 + 736#64 from rfl, ← BitVec.sub_sub, show BitVec.ofNat 64 736 = 736#64 from rfl,
        BitVec.sub_add_cancel, BitVec.add_zero]

private theorem pointCoreReturnAddress {op root base s} (call : PointCoreCaller op root base s)
    (place : PointCorePlacement op base s) (start : PointCoreSnapshot op root base s) (ready : PointReturnRead op s) :
    (pointReturned op s).pc = s.readReg64 .lr := by
  have snapshot := pointOperands_geometry op s start.frame start.left start.right
  have workSP : (pointWorked op s).sp = (pointOperands op s).sp :=
    (prefix_keeps place (pointCallList op).length (Nat.le_refl _)).1
  have pc : (pointReturned op s).pc = (pointWorked op s).mem.read64
      ((pointWorked op s).sp + (coreLocals op).zeroExtend 64 + 8#64) :=
    pointRestorePC _ _ ready.aligned ready.readable
  rw [pc, workSP, snapshot.1, BitVec.sub_add_cancel]
  exact pointWorked_savedWords place start.frame start.left start.right (pointCallerDestination call) ⟨1, by decide⟩

set_option maxRecDepth 8192 in
theorem pointCore_fromCaller {op root base s} (call : PointCoreCaller op root base s) :
    PointCoreCallerResult op base s := by
  have start := pointCore_snapshotFromCaller call
  obtain ⟨placement, readable⟩ := pointCore_placementFromCaller call
  have run := pointCore_replays op base s placement call.pc call.images.point
  have geometry := pointOperands_geometry op s start.frame start.left start.right
  have regs := pointReturned_registers placement start.frame start.left start.right (pointCallerDestination call) readable
  exact ⟨placement, start.frame, start.left, start.right, readable, run.linked,
    pointReturned_stack placement readable geometry.1, pointCoreReturnAddress call placement start readable, regs⟩

end Crypto.Ed25519.PublicKey.ARM64
