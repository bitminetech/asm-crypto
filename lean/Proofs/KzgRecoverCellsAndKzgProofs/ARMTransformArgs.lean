import Proofs.KzgRecoverCellsAndKzgProofs.ARMTransformOps

set_option autoImplicit false
set_option maxRecDepth 44000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Transform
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
  t.status = s.status

def order (c : Context) : Step → Address
  | .roots => c.base + 1288#64
  | .reverse => c.base + 12208#64
  | .reduced => c.base + 1272#64

def args (_c : Context) (b : Step) (s : State) := runDecoded (code b) s

theorem setup (c : Context) (b : Step) (s : State)
    (pc : s.pc = c.base + BitVec.ofNat 64 (offset b)) :
    let t := args c b s
    Keep s t ∧ t.mem = s.mem ∧ t.pc = c.base + BitVec.ofNat 64 (call b).1 ∧
    t.readReg64 .x0 = (match b with | .roots | .reduced => order c b | .reverse => s.readReg64 .x28) ∧
    t.readReg64 .x1 = (match b with | .roots => s.readReg64 .x22 + 524288#64 | .reduced => s.readReg64 .x22 + 1572864#64 | .reverse => order c b) ∧
    (b = .reverse → t.readReg64 .x2 = order c b + 8#64) := by
  cases b <;> simp (config := {decide := true}) [args,code,Keep,move,runDecoded,execInstWithSvc,
    execAddSubImm,evalAddSub,addWithCarry64_add,execLogicalShift,evalLogical,shiftVal,shift64,State.writeReg,State.readReg,State.readReg64,
    State.writeReg64,State.advancePC,RegFile.read,RegFile.write,pc,offset,order,call,BitVec.add_assoc]

theorem same_log (_c : Context) (b : Step) (s t : State)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents (code b) s = decodedEvents (code b) t := by
  cases b <;> simp (config := {decide := true}) [decodedEvents,instructionObservation,dataAccesses,
    code,move,execInstWithSvc,execAddSubImm,evalAddSub,addWithCarry64_add,execLogicalShift,evalLogical,shiftVal,shift64,State.readReg,State.writeReg,
    State.readReg64,State.writeReg64,RegFile.read,RegFile.write,State.advancePC,pc,sp]

#print axioms setup
#print axioms same_log
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Transform
