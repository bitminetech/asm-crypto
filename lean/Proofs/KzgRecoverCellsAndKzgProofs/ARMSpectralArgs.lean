import Proofs.KzgRecoverCellsAndKzgProofs.ARMSpectralOps

set_option autoImplicit false
set_option maxRecDepth 44000
set_option maxHeartbeats 17000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Spectral
open Transforms (Step)
open Crypto.Baseline (Address)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.ARM64
open Blocks (Context Installed Path)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.BlsFp12Conjugate.ARM64 (move)

def values (b : Step) (s : State) := match b with
  | .forward | .denominator => s.readReg64 .x28
  | _ => s.readReg64 .x26

def order (c : Context) := c.base + 12208#64

def table (_b : Step) (s : State) := s.readReg64 .x22 + 524288#64

def direction (c : Context) (b : Step) :=
  c.base + (if b.inv then -12872#64 else -12880#64)

def Keep (_b : Step) (s t : State) :=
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

private def program (high : Bool) (p q : Address) : List Instr :=
  [move .x0 (if high then .x28 else .x26),.adr false .x1 p,
   .addSubImm .W64 .ADD .x2 .x22 128 true,.adr false .x3 q]

private theorem effect (b : Step) (s : State) (high : Bool) (p q : Address) :
    let t := runDecoded (program high p q) s
    Keep b s t ∧ t.mem = s.mem ∧ t.pc = s.pc + 16#64 ∧
    t.readReg64 .x0 = (if high then s.readReg64 .x28 else s.readReg64 .x26) ∧
    t.readReg64 .x1 = s.pc + (4#64 + p) ∧
    t.readReg64 .x2 = s.readReg64 .x22 + 524288#64 ∧
    t.readReg64 .x3 = s.pc + (12#64 + q) := by
  cases high <;> simp (config := {decide := true}) [program,Keep,move,runDecoded,execInstWithSvc,
    execAddSubImm,evalAddSub,addWithCarry64_add,execLogicalShift,evalLogical,shiftVal,shift64,State.writeReg,State.readReg,State.readReg64,
    State.writeReg64,State.advancePC,RegFile.read,RegFile.write,BitVec.add_assoc]

theorem setup (c : Context) (b : Step) (s : State)
    (pc : s.pc = c.base + BitVec.ofNat 64 (offset b)) :
    let t := args c b s
    Keep b s t ∧ t.mem = s.mem ∧ t.pc = c.base + BitVec.ofNat 64 (call b).1 ∧
    t.readReg64 .x0 = values b s ∧
    t.readReg64 .x1 = order c ∧
    t.readReg64 .x2 = table b s ∧
    t.readReg64 .x3 = direction c b := by
  cases b
  · have h := effect .forward s true 11452 (-13644#64)
    rw [pc] at h
    simpa only [offset,BitVec.add_assoc] using h
  · have h := effect .numerator s false 11356 (-13732#64)
    rw [pc] at h
    simpa only [offset,BitVec.add_assoc] using h
  · have h := effect .shift s false 11336 (-13760#64)
    rw [pc] at h
    simpa only [offset,BitVec.add_assoc] using h
  · have h := effect .denominator s true 11288 (-13808#64)
    rw [pc] at h
    simpa only [offset,BitVec.add_assoc] using h
  · have h := effect .restore s false 11176 (-13912#64)
    rw [pc] at h
    simpa only [offset,BitVec.add_assoc] using h

theorem same_log (_c : Context) (b : Step) (s t : State)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents (code b) s = decodedEvents (code b) t := by
  cases b <;> simp (config := {decide := true}) [decodedEvents,instructionObservation,dataAccesses,
    code,move,execInstWithSvc,execAddSubImm,evalAddSub,addWithCarry64_add,execLogicalShift,evalLogical,shiftVal,shift64,State.readReg,State.writeReg,
    State.readReg64,State.writeReg64,RegFile.read,RegFile.write,State.advancePC,pc,sp]

#print axioms setup
#print axioms same_log
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Spectral
