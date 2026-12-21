import Proofs.KzgVerifyCellKzgProofBatch.ARMExpansionOps

set_option autoImplicit false
set_option maxRecDepth 44000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Expansion
open Crypto.Baseline (Address)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.ARM64
open Blocks (Context Installed Path)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.BlsFp12Conjugate.ARM64 (move)

def order (c : Context) : Step → Address
  | .roots => c.base + 3544#64
  | .reverse => c.base + 14464#64

def args (_c : Context) (b : Step) (s : State) := runDecoded (code b) s

theorem setup (c : Context) (b : Step) (s : State)
    (pc : s.pc = c.base + BitVec.ofNat 64 (offset b)) :
    let t := args c b s
    Arrays.Keep s t ∧ t.mem = s.mem ∧ t.pc = c.base + BitVec.ofNat 64 (call b).1 ∧
    t.readReg64 .x0 = (match b with | .roots => order c b | .reverse => s.readReg64 .x24) ∧
    t.readReg64 .x1 = (match b with | .roots => s.readReg64 .x24 | .reverse => order c b) ∧
    (b = .reverse → t.readReg64 .x2 = order c b + 8#64) := by
  cases b <;> simp (config := {decide := true}) [args,code,Arrays.Keep,move,runDecoded,execInstWithSvc,
    execLogicalShift,evalLogical,shiftVal,shift64,State.writeReg,State.readReg,State.readReg64,
    State.writeReg64,State.advancePC,RegFile.read,RegFile.write,pc,offset,order,call,BitVec.add_assoc]

theorem same_log (_c : Context) (b : Step) (s t : State)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents (code b) s = decodedEvents (code b) t := by
  cases b <;> simp (config := {decide := true}) [decodedEvents,instructionObservation,dataAccesses,
    code,move,execInstWithSvc,execLogicalShift,evalLogical,shiftVal,shift64,State.readReg,State.writeReg,
    State.readReg64,State.writeReg64,RegFile.read,RegFile.write,State.advancePC,pc,sp]

#print axioms setup
#print axioms same_log
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Expansion
