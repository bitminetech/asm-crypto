import Proofs.KzgRecoverCellsAndKzgProofs.ARMOuterReverse

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Factors
open Crypto.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

theorem select_effect (s : State) :
    let t := run .select s
    (main t = main s ∧ t.status = s.status ∧ t.readReg64 .x28 = s.readReg64 .x28 ∧
    t.readReg64 .x26 = s.readReg64 .x26) ∧ t.mem = s.mem ∧
    t.pc = s.pc + 24#64 ∧
    t.readReg64 .x21 = s.readReg64 .x22 + 1582080#64 ∧
    t.readReg64 .x11 = s.readReg64 .x22 + 1572864#64 + (s.readReg64 .x9 <<< 5) ∧
    t.readReg64 .x12 = s.readReg64 .x22 + 1582080#64 := by
  simp (config := {decide := true}) [run,code,main,bank,runDecoded,execInstWithSvc,
    execAddSubImm,execAddSubShift,evalAddSub,addWithCarry64_add,shiftVal,shift64,State.readReg,
    State.writeReg,State.writeReg64,State.readReg64,RegFile.read,RegFile.write,State.advancePC,BitVec.add_assoc]

theorem select_trace (s t : State)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    events .select s = events .select t := by
  simp (config := {decide := true}) [events,code,decodedEvents,instructionObservation,dataAccesses,
    execInstWithSvc,execAddSubImm,execAddSubShift,evalAddSub,State.writeReg,State.writeReg64,
    State.advancePC,pc,sp]

#print axioms select_effect
#print axioms select_trace
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Factors
