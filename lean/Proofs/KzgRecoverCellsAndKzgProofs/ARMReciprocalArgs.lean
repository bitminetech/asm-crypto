import Proofs.KzgRecoverCellsAndKzgProofs.ARMReciprocalOps

set_option autoImplicit false
set_option maxRecDepth 44000
set_option maxHeartbeats 17000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Inverting
open Crypto.Baseline (Address)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.ARM64
open Blocks (Context Installed Path)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.BlsFp12Conjugate.ARM64 (move)

def values (s : State) := s.readReg64 .x28

def order (c : Context) := c.base + 1288#64

def table (s : State) := s.readReg64 .x22 + 1310720#64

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

def args (_c : Context) (s : State) := runDecoded (code) s

theorem setup (c : Context) (s : State)
    (pc : s.pc = c.base + BitVec.ofNat 64 (offset)) :
    let t := args c s
    Keep s t ∧ t.mem = s.mem ∧ t.pc = c.base + BitVec.ofNat 64 (call).1 ∧
    t.readReg64 .x0 = values s ∧
    t.readReg64 .x1 = order c ∧
    t.readReg64 .x2 = table s := by
  simp (config := {decide := true}) [args,code,Keep,move,runDecoded,execInstWithSvc,
    execAddSubImm,evalAddSub,addWithCarry64_add,execLogicalShift,evalLogical,shiftVal,shift64,
    State.writeReg,State.readReg,State.readReg64,State.writeReg64,State.advancePC,RegFile.read,
    RegFile.write,BitVec.add_assoc,pc,values,table,order,offset,call]

theorem same_log (_c : Context) (s t : State)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents (code) s = decodedEvents (code) t := by
  simp (config := {decide := true}) [decodedEvents,instructionObservation,dataAccesses,
    code,move,execInstWithSvc,execAddSubImm,evalAddSub,addWithCarry64_add,execLogicalShift,evalLogical,shiftVal,shift64,State.readReg,State.writeReg,
    State.readReg64,State.writeReg64,RegFile.read,RegFile.write,State.advancePC,pc,sp]

#print axioms setup
#print axioms same_log
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Inverting
