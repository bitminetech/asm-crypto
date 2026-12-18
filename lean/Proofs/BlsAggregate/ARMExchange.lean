import Proofs.BlsAggregate.ARMStatus

namespace Crypto.BlsAggregate.ARM64

set_option maxRecDepth 18000
set_option maxHeartbeats 3000000

open Arm64
open Crypto.ARM64.Imported (runDecoded InstructionObservation instructionObservation dataAccesses)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.X25519.Mul.ARM64 (mov)

theorem exchange_bytes : exchange = [mov .x9 .x23, mov .x23 .x24, mov .x24 .x9] := by decide +kernel

theorem exchange_effect (s : State) :
    let t := runDecoded exchange s
    t.readReg64 .x20 = s.readReg64 .x20 ∧ t.readReg64 .x21 = s.readReg64 .x21 ∧
    t.readReg64 .x22 = s.readReg64 .x22 ∧ t.readReg64 .x23 = s.readReg64 .x24 ∧
    t.readReg64 .x24 = s.readReg64 .x23 ∧ t.sp = s.sp ∧ t.mem = s.mem ∧
    t.status = s.status ∧ t.pc = s.pc + 12#64 := by
  simp (config := {decide := true}) [exchange_bytes,runDecoded,mov,execInstWithSvc,execLogicalShift,
    evalLogical,shiftVal,shift64,State.readReg,State.readReg64,State.writeReg,State.writeReg64,
    State.advancePC,RegFile.read,RegFile.write,BitVec.add_assoc]

def exchangeTrace (pc sp : BitVec 64) : List InstructionObservation :=
  [⟨pc,pc+4#64,sp,sp,[]⟩,⟨pc+4#64,pc+8#64,sp,sp,[]⟩,⟨pc+8#64,pc+12#64,sp,sp,[]⟩]

theorem exchange_events (s : State) : decodedEvents exchange s = exchangeTrace s.pc s.sp := by
  simp (config := {decide := true}) [exchangeTrace,exchange_bytes,decodedEvents,instructionObservation,
    dataAccesses,mov,execInstWithSvc,execLogicalShift,evalLogical,shiftVal,shift64,State.readReg,State.readReg64,RegFile.read,RegFile.write,State.writeReg,State.writeReg64,State.advancePC,
    BitVec.add_assoc]

#print axioms exchange_bytes
#print axioms exchange_effect
#print axioms exchange_events

end Crypto.BlsAggregate.ARM64
