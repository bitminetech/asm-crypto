import Proofs.KzgRecoverCellsAndKzgProofs.ARMFactorOps

set_option autoImplicit false
set_option maxRecDepth 44000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.FactorCall
open Crypto.Baseline (Address)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.ARM64
open Blocks (Context Installed Path)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.BlsFp12Conjugate.ARM64 (move)

def Keep (s t : State) :=
  t.sp = s.sp ∧
  t.readReg64 .x19 = s.readReg64 .x19 ∧
  t.readReg64 .x20 = s.readReg64 .x20 ∧
  t.readReg64 .x21 = s.readReg64 .x21 ∧
  t.readReg64 .x22 = s.readReg64 .x22 ∧
  t.readReg64 .x23 = s.readReg64 .x23 ∧
  t.readReg64 .x24 = s.readReg64 .x24 ∧
  t.readReg64 .x25 = s.readReg64 .x25 ∧
  t.readReg64 .x26 = s.readReg64 .x26 ∧
  t.readReg64 .x27 = s.readReg64 .x27 ∧
  t.readReg64 .x28 = s.readReg64 .x28 ∧
  t.status = s.status

def args (_c : Context) (b : Step) (s : State) := runDecoded (code b) s

theorem setup (c : Context) (b : Step) (s : State)
    (pc : s.pc = c.base + BitVec.ofNat 64 (offset b)) :
    let t := args c b s
    Keep s t ∧ t.mem = s.mem ∧ t.pc = c.base + BitVec.ofNat 64 (call b).1 ∧
    t.readReg64 .x0 = (match b with
      | .mul => s.readReg64 .x28 + (s.readReg64 .x27 <<< 5) | .sub => s.readReg64 .x28 + (s.readReg64 .x27 <<< 5) - 32#64
      | .last => s.readReg64 .x28 | .neg => s.readReg64 .x22 + 1582112#64) ∧
    t.readReg64 .x1 = (match b with
      | .mul => s.readReg64 .x21 | .sub => s.readReg64 .x22 + 1582112#64
      | .last => s.readReg64 .x21 | .neg => s.readReg64 .x28) ∧
    (b ≠ .neg → t.readReg64 .x2 = (match b with | .sub => s.readReg64 .x28 + (s.readReg64 .x27 <<< 5) | _ => s.readReg64 .x22 + 1582112#64)) := by
  have sub (x : BitVec 64) : (AddWithCarry64 x 18446744073709551583#64 true).1 = x - 32#64 :=
    addWithCarry64_sub x 32#64
  cases b <;> simp (config := {decide := true}) [args,code,sub,Keep,move,runDecoded,execInstWithSvc,
    execAddSubShift,execAddSubImm,evalAddSub,addWithCarry64_add,execLogicalShift,evalLogical,shiftVal,shift64,State.writeReg,State.readReg,State.readReg64,
    State.writeReg64,State.advancePC,RegFile.read,RegFile.write,pc,offset,call,BitVec.add_assoc]

theorem same_log (_c : Context) (b : Step) (s t : State)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents (code b) s = decodedEvents (code b) t := by
  cases b <;> simp (config := {decide := true}) [decodedEvents,instructionObservation,dataAccesses,
    code,move,execInstWithSvc,execAddSubShift,execAddSubImm,evalAddSub,addWithCarry64_add,execLogicalShift,evalLogical,shiftVal,shift64,State.readReg,State.writeReg,
    State.readReg64,State.writeReg64,RegFile.read,RegFile.write,State.advancePC,pc,sp]

#print axioms setup
#print axioms same_log
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.FactorCall
