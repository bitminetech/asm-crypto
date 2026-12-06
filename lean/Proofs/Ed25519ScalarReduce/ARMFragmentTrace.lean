import Proofs.Ed25519ScalarReduce.ARMStart
import Proofs.Ed25519ScalarReduce.ARMFinalize
import Proofs.Ed25519PublicKey.ARM64SnapshotTrace

namespace Crypto.Ed25519.ScalarReduce.ARM64

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

open Crypto.ARM64.Imported
open Crypto.Ed25519.PublicKey.ARM64
  (CoordinateSnapshotGrant snapshotEvents snapshotCoordinate snapshotSrc snapshotDst)
open Crypto.Poly1305.ARM64 (nextEvent emptyEvents addImm subImm callerEnter)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append frameEnterEvents save_code_events enteredState enter_code)

theorem argument_events (s : Arm64.State) :
    decodedEvents mulLowerArgs s = emptyEvents s.pc s.sp 4 ∧
    decodedEvents mulUpperArgs s = emptyEvents s.pc s.sp 4 ∧
    decodedEvents addArgs s = emptyEvents s.pc s.sp 4 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp (config := {decide := true}) [mulLowerArgs, mulUpperArgs, addArgs, emptyEvents, nextEvent,
      decodedEvents, instructionObservation, dataAccesses, addImm, Crypto.BlsFp12Conjugate.ARM64.move,
      Arm64.execInstWithSvc, Arm64.evalLogical, Arm64.evalAddSub, Arm64.State.readReg,
      Arm64.State.writeReg, Arm64.shiftVal, Arm64.shift64,
      addWithCarry64_add, BitVec.add_assoc, List.range_succ, BitVec.ofNat_add]

theorem capture_events (s : Arm64.State) :
    decodedEvents capturePointers s = emptyEvents s.pc s.sp 3 := by
  simp (config := {decide := true}) [capturePointers, emptyEvents, nextEvent,
    decodedEvents, instructionObservation, dataAccesses, addImm, Crypto.BlsFp12Conjugate.ARM64.move,
    Arm64.execInstWithSvc, Arm64.evalLogical, Arm64.evalAddSub, Arm64.State.readReg,
    Arm64.State.writeReg, Arm64.shiftVal, Arm64.shift64, addWithCarry64_add, BitVec.add_assoc,
    List.range_succ, BitVec.ofNat_add]

theorem caller_enter_events (s : Arm64.State)
    (aligned : s.spAligned = true) (frameAligned : (s.sp - 96#64) &&& 15#64 = 0#64)
    (write : ∀ i : Fin 12, s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    decodedEvents (callerEnter 128) s =
      frameEnterEvents s.pc s.sp 96#64 ++
        [⟨s.pc + 28#64, s.pc + 32#64, s.sp - 96#64, s.sp - 224#64, []⟩] := by
  rw [callerEnter, decodedEvents_append, save_code_events _ _ aligned frameAligned write,
    enter_code _ _ aligned frameAligned write]
  simp [decodedEvents, enteredState, instructionObservation, dataAccesses, subImm, Arm64.execInstWithSvc,
    Arm64.evalAddSub, Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.writeReg64,
    Arm64.State.setPC, Arm64.State.advancePC, Arm64.State.setMem, BitVec.add_assoc]
  change (Arm64.AddWithCarry64 (s.sp - 96#64) (~~~128#64) true).1 = _
  rw [addWithCarry64_sub, BitVec.sub_sub]
  rfl

theorem copy_events (s : Arm64.State) (off : Nat) (ready : CoordinateSnapshotGrant s .x0 off off) :
    decodedEvents (copyBlock (BitVec.ofNat 12 off)) s =
      snapshotEvents s.pc s.sp (copySource s off) (copyTarget s off) := by
  change decodedEvents (snapshotCoordinate .x0 off off) s = _
  have r0 := ready.read ⟨0, by decide⟩
  have r1 := ready.read ⟨1, by decide⟩
  have r2 := ready.read ⟨2, by decide⟩
  have r3 := ready.read ⟨3, by decide⟩
  have w0 := ready.write ⟨0, by decide⟩
  have w1 := ready.write ⟨1, by decide⟩
  have w2 := ready.write ⟨2, by decide⟩
  have w3 := ready.write ⟨3, by decide⟩
  simp (config := {decide := true}) [snapshotSrc, snapshotDst, Arm64.State.readReg64,
    Arm64.RegFile.read, BitVec.add_assoc] at r0 r1 r2 r3 w0 w1 w2 w3
  simp (config := {decide := true}) [decodedEvents, snapshotEvents, instructionObservation, dataAccesses,
    snapshotCoordinate, copySource, copyTarget, snapshotSrc, snapshotDst, Arm64.execInstWithSvc,
    Arm64.execLdp, Arm64.execStp, Arm64.execAddSubImm, Arm64.evalAddSub, addWithCarry64_add,
    Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.evalAddrMode,
    Arm64.State.readReg64, Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.readReg,
    Arm64.RegFile.read, Arm64.RegFile.write, Arm64.State.advancePC, Arm64.State.setMem, Arm64.Memory.readSized,
    Arm64.Memory.writeSized, r0, r1, r2, r3, w0, w1, w2, w3, BitVec.add_assoc]

end Crypto.Ed25519.ScalarReduce.ARM64
