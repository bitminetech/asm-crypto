import Proofs.Ed25519PublicKey.ARM64SnapshotSequence
import Proofs.Ed25519PublicKey.ARM64PointMulReference

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.Ed25519.PublicKey (ExtendedPoint)
open Crypto.Ed25519.PublicKey.RISCV64 (PointOperation)
open Crypto.Poly1305.ARM64 (leave_caller releaseLocals)

set_option maxRecDepth 8192 in
theorem pointReturned_stack {op base s} (place : PointCorePlacement op base s)
    (ready : PointReturnRead op s)
    (operands : (pointOperands op s).sp = s.sp - 96#64 - (coreLocals op).zeroExtend 64) :
    (pointReturned op s).sp = s.sp := by
  have worked : (pointWorked op s).sp = (pointOperands op s).sp :=
    (prefix_keeps place (pointCallList op).length (by omega)).1
  unfold pointReturned pointRestoreCode
  rw [leave_caller _ _ ready.aligned ready.readable]
  change (pointWorked op s).sp + (coreLocals op).zeroExtend 64 + 96#64 = s.sp
  rw [worked, operands, BitVec.sub_add_cancel, BitVec.sub_add_cancel]

private theorem doubleArgs (s : Arm64.State) :
    (mulDoubleSite s).readReg64 .x0 = s.sp ∧ (mulDoubleSite s).sp = s.sp := by
  simp (config := {decide := true}) [mulDoubleSite, mulDoubleArgs, runDecoded, Arm64.execInstWithSvc,
    Arm64.execAddSubImm, Arm64.evalAddSub, addWithCarry64_add, Arm64.State.readReg64,
    Arm64.State.readReg, Arm64.State.writeReg64, Arm64.State.writeReg, Arm64.State.advancePC,
    Arm64.RegFile.read, Arm64.RegFile.write]

private theorem addArgs (s : Arm64.State) :
    let ready := runDecoded mulAddArgs s
    ready.readReg64 .x0 = s.sp + 128#64 ∧ ready.sp = s.sp := by
  simp (config := {decide := true}) [mulAddArgs, runDecoded, Arm64.execInstWithSvc,
    Arm64.execAddSubImm, Arm64.evalAddSub, addWithCarry64_add, Arm64.State.readReg64,
    Arm64.State.readReg, Arm64.State.writeReg64, Arm64.State.writeReg, Arm64.State.advancePC,
    Arm64.RegFile.read, Arm64.RegFile.write]

private theorem branch_operands (s : Arm64.State) (disp : BitVec 64) :
    (linkedBranch s disp).readReg64 .x0 = s.readReg64 .x0 ∧ (linkedBranch s disp).sp = s.sp := by
  simp (config := {decide := true}) [linkedBranch, runDecoded, Arm64.execInstWithSvc, Arm64.State.readReg64, Arm64.State.readReg,
    Arm64.State.writeReg64, Arm64.State.writeReg, Arm64.State.setPC, Arm64.RegFile.read, Arm64.RegFile.write]

theorem mulDoubleEntry_geometry (s : Arm64.State) :
    (mulDoubleEntry s).readReg64 .x0 = s.sp ∧ (mulDoubleEntry s).sp = s.sp := by
  have branch := branch_operands (mulDoubleSite s) (1008#64 - 216#64)
  have args := doubleArgs s
  exact ⟨branch.1.trans args.1, branch.2.trans args.2⟩

attribute [local irreducible] mulDoubled

theorem mulAddEntry_geometry (s : Arm64.State) :
    (mulAddEntry s).readReg64 .x0 = (mulDoubled s).sp + 128#64 ∧
      (mulAddEntry s).sp = (mulDoubled s).sp := by
  have branch := branch_operands (mulAddSite s) (448#64 - 232#64)
  have args := addArgs (mulDoubled s)
  exact ⟨branch.1.trans args.1, branch.2.trans args.2⟩


structure MulRoundResources (s : Arm64.State) : Prop where
  doubleFrame : SnapshotFrameGrant (mulDoubleEntry s)
  doubleCopy : SnapshotSequenceGrant (pointTarget .doubling (mulDoubleEntry s)) .x1 0
  doubleReturn : PointReturnRead .doubling (mulDoubleEntry s)
  addFrame : SnapshotFrameGrant (mulAddEntry s)
  addCopyLeft : SnapshotSequenceGrant (pointTarget .addition (mulAddEntry s)) .x1 0
  addCopyRight : SnapshotSequenceGrant (pointLeft .addition (mulAddEntry s)) .x2 128
  addReturn : PointReturnRead .addition (mulAddEntry s)

structure MulRoundOperandData (s : Arm64.State) (q : ExtendedPoint) : Prop extends MulRoundResources s where
  doubleLiteral : CoefficientReads .doubling (mulDoubleEntry s)
  doubleInput : (stackPoint (pointOperands .doubling (mulDoubleEntry s)) 0).point = accumulator s
  addLiteral : CoefficientReads .addition (mulAddEntry s)
  addInput : (stackPoint (pointOperands .addition (mulAddEntry s)) 0).point =
    (pointAt (mulDoubled s) (mulAdded s).sp).point
  baseInput : (stackPoint (pointOperands .addition (mulAddEntry s)) 128).point = q
  unselected : (pointAt (mulAdded s) (mulAdded s).sp).point = (pointAt (mulDoubled s) (mulAdded s).sp).point

private theorem mulDoubled_eq (s : Arm64.State) : mulDoubled s = pointReturned .doubling (mulDoubleEntry s) := by
  unfold mulDoubled
  rfl

private theorem mulAdded_eq (s : Arm64.State) : mulAdded s = pointReturned .addition (mulAddEntry s) := rfl

attribute [local irreducible] mulAdded pointOperands mulDoubleEntry mulAddEntry

set_option maxRecDepth 8192 in
theorem mulCallee_stacks {base s} (place : MulRoundPlacement base s) (data : MulRoundResources s) :
    (mulDoubled s).sp = s.sp ∧ (mulAdded s).sp = (mulDoubled s).sp := by
  have left := pointOperands_geometry .doubling (mulDoubleEntry s) data.doubleFrame data.doubleCopy
    (by intro impossible; cases impossible)
  have right := pointOperands_geometry .addition (mulAddEntry s) data.addFrame data.addCopyLeft (fun _ => data.addCopyRight)
  have doubleSP : (mulDoubled s).sp = s.sp := by
    rw [mulDoubled_eq]
    exact (pointReturned_stack place.double data.doubleReturn left.1).trans (mulDoubleEntry_geometry s).2
  have addSP : (mulAdded s).sp = (mulDoubled s).sp := by
    rw [mulAdded_eq]
    exact (pointReturned_stack place.add data.addReturn right.1).trans (mulAddEntry_geometry s).2
  exact ⟨doubleSP, addSP⟩

private theorem latchKeepsStack (s : Arm64.State) : (afterMulLatch s).sp = s.sp := by
  unfold afterMulLatch mulLatch
  simp only [Crypto.ARM64.Imported.runDecoded, Arm64.execInstWithSvc, Arm64.execAddSubImm]
  repeat' split
  all_goals rfl

set_option maxRecDepth 8192 in
theorem mulRound_keepsStack {base s} (place : MulRoundPlacement base s) (data : MulRoundResources s) :
    (mulRound s).sp = s.sp := by
  obtain ⟨doubled, added⟩ := mulCallee_stacks place data
  have mask := mulMask_effect (mulAdded s) place.scalar
  have selected := selectPrefix_effect (mulMasked s) (scalarSelected (mulAdded s)) place.select 16 (by decide)
  change (afterMulLatch (mulSelected s)).sp = s.sp
  exact (latchKeepsStack _).trans (selected.stack.trans (mask.stack.trans (added.trans doubled)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem mulRoundBoundOperands {base s q} (place : MulRoundPlacement base s)
    (data : MulRoundOperandData s q) :
    MulRoundData s q ∧ (mulAdded s).sp = s.sp := by
  have double := mulDoubleEntry_geometry s
  have add := mulAddEntry_geometry s
  have left := pointOperands_geometry .doubling (mulDoubleEntry s) data.doubleFrame data.doubleCopy
    (by intro impossible; cases impossible)
  have right := pointOperands_geometry .addition (mulAddEntry s) data.addFrame data.addCopyLeft (fun _ => data.addCopyRight)
  obtain ⟨doubleSP, addSP⟩ := mulCallee_stacks place data.toMulRoundResources
  have totalSP := addSP.trans doubleSP
  have doubleTarget : (mulDoubleEntry s).readReg64 .x0 =
      (mulDoubleEntry s).sp + parentResultOffset .doubling := by
    rw [double.1, double.2, parentResultOffset, BitVec.add_zero]
  have addTarget : (mulAddEntry s).readReg64 .x0 =
      (mulAddEntry s).sp + parentResultOffset .addition := by
    rw [add.1, add.2]
    rfl
  have doubleSlots := pointOperands_slotGeometry .doubling (mulDoubleEntry s) data.doubleFrame data.doubleCopy
    (by intro impossible; cases impossible) doubleTarget
  have addSlots := pointOperands_slotGeometry .addition (mulAddEntry s) data.addFrame data.addCopyLeft
    (fun _ => data.addCopyRight) addTarget
  have doubleOutput := left.2.trans (double.1.trans totalSP.symm)
  have addOutput := right.2.trans (add.1.trans (congrArg (· + 128#64) addSP.symm))
  exact ⟨⟨doubleSlots, data.doubleLiteral, data.doubleReturn, data.doubleInput, doubleOutput,
    addSlots, data.addLiteral, data.addReturn, data.addInput, data.baseInput, addOutput, data.unselected⟩, totalSP⟩

end Crypto.Ed25519.PublicKey.ARM64
