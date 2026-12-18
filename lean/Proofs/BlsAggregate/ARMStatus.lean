import Proofs.BlsAggregate.ARMCapture
import Proofs.BlsAggregate.ARMFragments

namespace Crypto.BlsAggregate.ARM64

set_option maxRecDepth 18000
set_option maxHeartbeats 3600000

open Arm64
open Crypto.ARM64.Imported (runDecoded InstructionObservation instructionObservation dataAccesses)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

theorem empty_bytes : emptyList = [.moveWide .W64 .MOVZ .x0 9 0, .b 8#64] := by decide +kernel

theorem empty_effect (s : State) :
    let t := runDecoded emptyList s
    t.readReg64 .x0 = 9#64 ∧ t.sp = s.sp ∧ t.mem = s.mem ∧ t.status = s.status ∧
    t.pc = s.pc + 12#64 := by
  simp (config := {decide := true}) [empty_bytes,runDecoded,execInstWithSvc,execMoveWide,State.readReg64,
    State.writeReg,State.writeReg64,State.advancePC,State.setPC,RegFile.read,RegFile.write,BitVec.add_assoc]

def emptyTrace (pc sp : BitVec 64) : List InstructionObservation :=
  [⟨pc,pc+4#64,sp,sp,[]⟩,⟨pc+4#64,pc+12#64,sp,sp,[]⟩]

theorem empty_events (s : State) : decodedEvents emptyList s = emptyTrace s.pc s.sp := by
  simp (config := {decide := true}) [emptyTrace,empty_bytes,decodedEvents,instructionObservation,dataAccesses,
    execInstWithSvc,execMoveWide,State.writeReg,State.writeReg64,State.advancePC,State.setPC,BitVec.add_assoc]

theorem success_bytes : success = [.moveWide .W64 .MOVZ .x0 0 0, .b 16#64] := by decide +kernel

theorem success_effect (s : State) :
    let t := runDecoded success s
    t.readReg64 .x0 = 0#64 ∧ t.sp = s.sp ∧ t.mem = s.mem ∧ t.status = s.status ∧
    t.pc = s.pc + 20#64 := by
  simp (config := {decide := true}) [success_bytes,runDecoded,execInstWithSvc,execMoveWide,State.readReg64,
    State.writeReg,State.writeReg64,State.advancePC,State.setPC,RegFile.read,RegFile.write,BitVec.add_assoc]

def successTrace (pc sp : BitVec 64) : List InstructionObservation :=
  [⟨pc,pc+4#64,sp,sp,[]⟩,⟨pc+4#64,pc+20#64,sp,sp,[]⟩]

theorem success_events (s : State) : decodedEvents success s = successTrace s.pc s.sp := by
  simp (config := {decide := true}) [successTrace,success_bytes,decodedEvents,instructionObservation,dataAccesses,
    execInstWithSvc,execMoveWide,State.writeReg,State.writeReg64,State.advancePC,State.setPC,BitVec.add_assoc]

theorem invalid_bytes : invalidSignature = [.moveWide .W64 .MOVZ .x0 8 0] := by decide +kernel

theorem invalid_effect (s : State) :
    let t := runDecoded invalidSignature s
    t.readReg64 .x0 = 8#64 ∧ t.sp = s.sp ∧ t.mem = s.mem ∧ t.status = s.status ∧
    t.pc = s.pc + 4#64 := by
  simp (config := {decide := true}) [invalid_bytes,runDecoded,execInstWithSvc,execMoveWide,State.readReg64,
    State.writeReg,State.writeReg64,State.advancePC,RegFile.read,RegFile.write]

def invalidTrace (pc sp : BitVec 64) : List InstructionObservation :=
  [⟨pc,pc+4#64,sp,sp,[]⟩]

theorem invalid_events (s : State) : decodedEvents invalidSignature s = invalidTrace s.pc s.sp := by
  simp (config := {decide := true}) [invalidTrace,invalid_bytes,decodedEvents,instructionObservation,dataAccesses,
    execInstWithSvc,execMoveWide,State.writeReg,State.writeReg64,State.advancePC]

#print axioms empty_bytes
#print axioms empty_effect
#print axioms empty_events
#print axioms success_bytes
#print axioms success_effect
#print axioms success_events
#print axioms invalid_bytes
#print axioms invalid_effect
#print axioms invalid_events

end Crypto.BlsAggregate.ARM64
