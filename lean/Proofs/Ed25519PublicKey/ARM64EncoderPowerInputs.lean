import Proofs.Ed25519PublicKey.ARM64EncoderPowerStack
import Proofs.Ed25519PublicKey.ARM64PointDataFlow

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.Poly1305.ARM64 (enter_caller reserveLocals)
open Crypto.HMACSHA256.ARM64 (enteredState frameMem writeWords_outside)
open Crypto.Reference.SHA512Block (Word)

private theorem encoderSave_arguments (s : Arm64.State) (frame : SnapshotFrameGrant s) :
    let ready := encSaved s
    ready.readReg64 .x0 = s.readReg64 .x0 ∧ ready.readReg64 .x1 = s.readReg64 .x1 ∧
      ready.pc = s.pc + 32#64 ∧ ready.mem = frameMem s 96#64 := by
  unfold encSaved encodeSave
  rw [enter_caller s 96#12 frame.aligned frame.frameAligned frame.write]
  simp (config := {decide := true}) [enteredState, reserveLocals, Arm64.State.readReg64,
    Arm64.State.readReg, Arm64.State.writeReg64, Arm64.State.writeReg, Arm64.State.advancePC,
    Arm64.State.setPC, Arm64.State.setMem, Arm64.RegFile.read, Arm64.RegFile.write, BitVec.add_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
private theorem powerArgs_effect (s : Arm64.State) :
    let out := encodeCallEntry 52 976#64 encodePowerArgs s
    out.readReg64 .x2 = s.sp ∧ out.readReg64 .x0 = s.readReg64 .x1 + 64#64 ∧
      out.readReg64 .x1 = s.pc + 2040#64 ∧ out.readReg64 .x19 = s.readReg64 .x0 ∧
      out.readReg64 .x20 = s.readReg64 .x1 ∧ out.mem = s.mem ∧ out.sp = s.sp := by
  have code : encodePowerArgs = [
      .logicalShift .W64 .ORR .x19 .xzr .x0 .LSL 0, .logicalShift .W64 .ORR .x20 .xzr .x1 .LSL 0,
      .addSubImm .W64 .ADD .x0 .x20 64#12 false, .adr false .x1 2028#64,
      .addSubImm .W64 .ADD .x2 .sp 0#12 false] := rfl
  simp (config := {decide := true}) [encodeCallEntry, code, linkedBranch, runDecoded, Arm64.execInstWithSvc,
    Arm64.execLogicalShift, Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64, Arm64.evalAddSub, addWithCarry64_add,
    Arm64.State.readReg64, Arm64.State.readReg, Arm64.State.writeReg64, Arm64.State.writeReg,
    Arm64.State.advancePC, Arm64.State.setPC, Arm64.RegFile.read, Arm64.RegFile.write, BitVec.add_assoc]

set_option maxRecDepth 8192 in
theorem encPowerEntry_arguments (s : Arm64.State) (frame : SnapshotFrameGrant s) :
    let p := encPowerEntry s
    p.readReg64 .x2 = p.sp ∧ p.readReg64 .x0 = s.readReg64 .x1 + 64#64 ∧
      p.readReg64 .x1 = s.pc + 2072#64 ∧ p.readReg64 .x19 = s.readReg64 .x0 ∧
      p.readReg64 .x20 = s.readReg64 .x1 ∧ p.mem = frameMem s 96#64 := by
  have save := encoderSave_arguments s frame
  have entry := powerArgs_effect (encSaved s)
  change (encPowerEntry s).readReg64 .x2 = (encPowerEntry s).sp ∧ _
  refine ⟨entry.1.trans entry.2.2.2.2.2.2.symm, ?_, ?_, entry.2.2.2.1.trans save.1,
    entry.2.2.2.2.1.trans save.2.1, entry.2.2.2.2.2.1.trans save.2.2.2⟩
  · exact entry.2.1.trans (congrArg (· + 64#64) save.2.1)
  · have current : (encPowerEntry s).readReg64 .x1 = (encSaved s).pc + 2040#64 := entry.2.2.1
    rw [current, save.2.2.1, BitVec.add_assoc]
    rfl

set_option maxRecDepth 8192 in
theorem encPowerEntry_z (s : Arm64.State) (frame : SnapshotFrameGrant s)
    (outside : ∀ j : Fin 32, 96 ≤ (s.readReg64 .x1 + 64#64 + BitVec.ofNat 64 j.val - (s.sp - 96#64)).toNat) :
    fieldAt (encPowerEntry s) ((encPowerEntry s).readReg64 .x0) = fieldAt s (s.readReg64 .x1 + 64#64) := by
  have args := encPowerEntry_arguments s frame
  rw [args.2.1]
  change fieldAt (encPowerEntry s) (s.readReg64 .x1 + 64#64) = fieldAt s (s.readReg64 .x1 + 64#64)
  apply fieldAt_agrees
  intro j
  rw [args.2.2.2.2.2]
  exact writeWords_outside _ _ _ 12 _ (outside j)

end Crypto.Ed25519.PublicKey.ARM64
