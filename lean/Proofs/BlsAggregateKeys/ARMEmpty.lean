import Proofs.BlsAggregateKeys.ARMEntry
import Proofs.BlsAggregateKeys.ARMTransferPath

namespace Crypto.BlsAggregateKeys.ARM64

set_option maxRecDepth 18000
set_option maxHeartbeats 3600000

open Arm64
open Crypto.ARM64.Imported (runDecoded InstructionObservation instructionObservation dataAccesses)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

theorem empty_bytes : emptyList = [.moveWide .W64 .MOVZ .x0 9 0, .b (-36#64)] := by decide +kernel

theorem empty_effect (s : State) :
    let t := runDecoded emptyList s
    t.readReg64 .x0 = 9#64 ∧ t.sp = s.sp ∧ t.mem = s.mem ∧ t.status = s.status ∧
    t.pc = s.pc - 32#64 := by
  simp (config := {decide := true}) [empty_bytes,runDecoded,execInstWithSvc,execMoveWide,State.readReg64,
    State.writeReg,State.writeReg64,State.advancePC,State.setPC,RegFile.read,RegFile.write,BitVec.add_assoc]
  bv_omega

def emptyTrace (pc sp : BitVec 64) : List InstructionObservation :=
  [⟨pc,pc+4#64,sp,sp,[]⟩,⟨pc+4#64,pc-32#64,sp,sp,[]⟩]

theorem empty_events (s : State) : decodedEvents emptyList s = emptyTrace s.pc s.sp := by
  simp (config := {decide := true}) [emptyTrace,empty_bytes,decodedEvents,instructionObservation,dataAccesses,
    execInstWithSvc,execMoveWide,State.readReg64,State.writeReg,State.writeReg64,State.advancePC,State.setPC,BitVec.add_assoc]
  bv_omega

end Crypto.BlsAggregateKeys.ARM64
