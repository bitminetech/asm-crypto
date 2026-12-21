import Proofs.KzgRecoverCellsAndKzgProofs.ARMGapInit

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Scan
open Crypto.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

theorem advance_effect (s : State) :
    let t := move .next s
    Stable s t ∧ t.mem = s.mem ∧ t.readReg64 .x15 = s.readReg64 .x15 ∧
    t.readReg64 .x26 = s.readReg64 .x26 + 1 ∧
    t.pc = s.pc + (if (s.readReg64 .x26 + 1).toNat < 128 then (-44#64) else 12#64) := by
  have carry (x : BitVec 64) : (AddWithCarry64 x 18446744073709551487#64 true).2.c =
      decide (128 ≤ x.toNat) := carry64_sub_ge x 128#64
  simp (config := {decide := true}) [move,Stable,bank,code,runDecoded,execInstWithSvc,execAddSubImm,
    evalAddSub,addWithCarry64_add,carry,ConditionHolds,State.setPState,State.setPC,State.readReg,State.writeReg,
    State.readReg64,State.writeReg64,State.advancePC,RegFile.write,RegFile.read,BitVec.add_assoc]
  split <;> simp_all

theorem advance_trace (s t : State) (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (same : s.readReg64 .x26 = t.readReg64 .x26) :
    decodedEvents (code .next) s = decodedEvents (code .next) t := by
  simp [State.readReg64,RegFile.read] at same
  simp (config := {decide := true}) [code,decodedEvents,instructionObservation,dataAccesses,
    execInstWithSvc,execAddSubImm,evalAddSub,State.readReg,State.setPState,State.writeReg,State.writeReg64,State.advancePC,pc,sp,State.readReg64,RegFile.read,RegFile.write,same]
  split <;> simp [State.setPC]

#print axioms advance_effect
#print axioms advance_trace
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Scan
