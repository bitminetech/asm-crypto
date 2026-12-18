import Proofs.BlsAggregate.ARMStoreOne
import Proofs.BlsAggregate.ARMZero

set_option maxRecDepth 24000
set_option maxHeartbeats 4000000
namespace Crypto.BlsAggregate.ARM64

open Arm64
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.Poly1305.ARM64 (addImm)

def initCode := OneSite.infinityX.code ++ zeroCode .infinityX ++
  OneSite.infinityY.code ++ zeroCode .infinityYZ
def selectBuffers := [addImm .x23 .sp 0, addImm .x24 .sp 576]

def firstSignature : Instr := .addSubShift .W64 .ADD .x21 .x19 .x21 .LSL 0

theorem setup_bytes : setup = firstSignature :: (initCode ++ selectBuffers) := by decide +kernel

theorem first_effect (s : State) :
    let t := runDecoded [firstSignature] s
    t.readReg64 .x21 = s.readReg64 .x19 + s.readReg64 .x21 ∧
    t.readReg64 .x22 = s.readReg64 .x22 ∧ t.readReg64 .x20 = s.readReg64 .x20 ∧
    t.mem = s.mem ∧ t.sp = s.sp ∧ t.pc = s.pc + 4#64 ∧ t.status = s.status := by
  simp (config := {decide := true}) [firstSignature,runDecoded,execInstWithSvc,execAddSubShift,evalAddSub,
    State.readReg,State.readReg64,State.writeReg,State.writeReg64,State.advancePC,RegFile.read,
    RegFile.write,shiftVal,shift64,Crypto.ARM64.Imported.addWithCarry64_add]

theorem select_effect (s : State) :
    let t := runDecoded selectBuffers s
    t.readReg64 .x23 = s.sp ∧ t.readReg64 .x24 = s.sp + 576#64 ∧
    t.readReg64 .x22 = s.readReg64 .x22 ∧ t.readReg64 .x21 = s.readReg64 .x21 ∧
    t.readReg64 .x20 = s.readReg64 .x20 ∧ t.mem = s.mem ∧ t.sp = s.sp ∧
    t.pc = s.pc + 8#64 ∧ t.status = s.status := by
  simp (config := {decide := true}) [selectBuffers,addImm,runDecoded,execInstWithSvc,execAddSubImm,evalAddSub,
    State.readReg,State.readReg64,State.writeReg,State.writeReg64,State.advancePC,RegFile.read,
    RegFile.write,addWithCarry64_add,BitVec.add_assoc]

#print axioms setup_bytes
#print axioms first_effect
#print axioms select_effect

end Crypto.BlsAggregate.ARM64
