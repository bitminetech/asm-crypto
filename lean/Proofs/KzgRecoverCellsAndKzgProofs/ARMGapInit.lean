import Proofs.KzgRecoverCellsAndKzgProofs.ARMGapSearch

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Scan
open Crypto.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

theorem init (s : State) :
    let t := move .init s
    bank t = bank s ∧ t.mem = s.mem ∧ t.readReg64 .x25 = s.readReg64 .x25 ∧ t.status = s.status ∧
    t.readReg64 .x26 = 0 ∧ t.readReg64 .x15 = 0 ∧ t.pc = s.pc + 8#64 := by
  simp (config := {decide := true}) [bank,move,code,runDecoded,execInstWithSvc,execMoveWide,State.readReg64,State.writeReg64,
    State.writeReg,State.advancePC,RegFile.read,RegFile.write,BitVec.add_assoc]

theorem reset (s : State) :
    let t := move .reset s
    Keep s t ∧ t.readReg64 .x9 = 0 ∧ t.pc = s.pc + 4#64 := by
  simp (config := {decide := true}) [Keep,Stable,bank,move,code,runDecoded,execInstWithSvc,execMoveWide,State.readReg64,State.writeReg64,
    State.writeReg,State.advancePC,RegFile.read,RegFile.write]

theorem start_trace (s t : State)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    blockLog .init s = blockLog .init t ∧ blockLog .reset s = blockLog .reset t := by
  simp (config := {decide := true}) [blockLog,code,pc,sp,decodedEvents,instructionObservation,dataAccesses,
    execInstWithSvc,execMoveWide,State.writeReg64,
    State.writeReg,State.advancePC,RegFile.write]

#print axioms init
#print axioms reset
#print axioms start_trace
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Scan
