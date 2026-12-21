import Proofs.KzgRecoverCellsAndKzgProofs.ARMProductOps

set_option autoImplicit false
set_option maxRecDepth 44000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Products
open Crypto.Baseline (Address)
open Pointwise (Stage)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.ARM64
open Blocks (Context Installed Path)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.BlsFp12Conjugate.ARM64 (move)

open FactorCall (Keep)

def index (s : State) := s.readReg64 .x25

def left (b : Stage) (s : State) := match b with
  | .times => s.readReg64 .x28 + (index s <<< 5)
  | .quotient => s.readReg64 .x26 + (index s <<< 5)

def right (b : Stage) (s : State) := match b with
  | .times => s.readReg64 .x26 + (index s <<< 5)
  | .quotient => s.readReg64 .x27 + (index s <<< 5)

def dest (s : State) := s.readReg64 .x22 + 1582112#64

def args (_c : Context) (b : Stage) (s : State) := runDecoded (code b) s

theorem setup (c : Context) (b : Stage) (s : State)
    (pc : s.pc = c.base + BitVec.ofNat 64 (offset b)) :
    let t := args c b s
    Keep s t ∧ t.mem = s.mem ∧ t.pc = c.base + BitVec.ofNat 64 (call b).1 ∧
    t.readReg64 .x0 = left b s ∧
    t.readReg64 .x1 = right b s ∧
    t.readReg64 .x2 = dest s := by
  cases b <;> simp (config := {decide := true}) [args,code,Keep,left,right,dest,index,runDecoded,execInstWithSvc,
    execAddSubShift,execAddSubImm,evalAddSub,addWithCarry64_add,shiftVal,shift64,State.writeReg,State.readReg,State.readReg64,
    State.writeReg64,State.advancePC,RegFile.read,RegFile.write,pc,offset,call,BitVec.add_assoc]

theorem same_log (_c : Context) (b : Stage) (s t : State)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents (code b) s = decodedEvents (code b) t := by
  cases b <;> simp (config := {decide := true}) [decodedEvents,instructionObservation,dataAccesses,
    code,execInstWithSvc,execAddSubShift,execAddSubImm,evalAddSub,addWithCarry64_add,shiftVal,shift64,State.readReg,State.writeReg,
    State.readReg64,State.writeReg64,RegFile.read,RegFile.write,State.advancePC,pc,sp]

#print axioms setup
#print axioms same_log
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Products
