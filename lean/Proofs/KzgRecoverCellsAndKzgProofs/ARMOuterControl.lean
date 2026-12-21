import Proofs.KzgRecoverCellsAndKzgProofs.ARMOuterState

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Factors.Control
open Crypto.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

def place (s : State) := s.readReg64 .x22 + 1581056#64

def count (s : State) := s.mem.read64 (place s + 1016#64)

theorem branch (s : State) (grant : s.mem.canRead (place s + 1016#64) 8 = true) :
    let t := run .test s
    FactorCall.Keep s t ∧ t.mem = s.mem ∧ t.readReg64 .x10 = place s ∧
    t.pc = s.pc + (if (index s).toNat < (count s).toNat then 16#64 else 196#64) := by
  simp [place,State.readReg64,RegFile.read,BitVec.add_assoc] at grant
  simp (config := {decide := true}) [run,FactorCall.Keep,code,place,count,index,runDecoded,execInstWithSvc,
    execAddSubShift,execAddSubImm,addWithCarry64_add,execLdr,evalAddSub,shiftVal,shift64,evalAddrMode,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,MemWidth.bytes,Memory.readSized,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,State.advancePC,State.setPC,
    State.setPState,RegFile.read,RegFile.write,BitVec.add_assoc,grant,ConditionHolds,carry64_sub_ge]
  all_goals split <;> simp_all

theorem advance (s : State) :
    run .advance s = (s.writeReg64 .x26 (index s + 1)).setPC (s.pc + (-188#64)) := by
  change (s.writeReg64 .x26 (AddWithCarry64 (index s) 1 false).1).setPC
    (s.pc + 4#64 + (-192#64)) = _
  rw [addWithCarry64_add,BitVec.add_assoc];rfl

#print axioms branch
#print axioms advance
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Factors.Control
