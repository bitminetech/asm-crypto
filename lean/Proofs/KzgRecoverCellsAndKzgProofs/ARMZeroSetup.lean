import Proofs.KzgRecoverCellsAndKzgProofs.ARMZeroInit

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 3800000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Clear
open Blocks (Context Installed Path)
open Crypto.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

variable {c : Context} {s t : State} {q : Address} {n : Nat}

def Site.delta (a : Site) : Address := BitVec.ofNat 64 (Arena.offset a.area)

def baseReg : Site → State → Address
  | .extended, s => s.readReg64 .x28
  | .coefficients, s => s.readReg64 .x27

def setup (a : Site) (s : State) := runDecoded (code a) s

theorem setup_effect (a : Site) (s : State) :
    Transform.Keep s (setup a s) ∧ (setup a s).mem = s.mem ∧
    ptr (setup a s) = s.readReg64 .x22 + a.delta ∧ left (setup a s) = 16384#64 ∧
    baseReg a (setup a s) = s.readReg64 .x22 + a.delta ∧ (setup a s).pc = s.pc + 12#64 := by
  cases a <;> simp (config := {decide := true}) [setup,code,baseReg,Site.delta,Site.area,Arena.offset,runDecoded,execInstWithSvc,execAddSubImm,
    evalAddSub,addWithCarry64_add,execLogicalShift,evalLogical,shiftVal,shift64,execMoveWide,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,State.advancePC,
    RegFile.write,RegFile.read,Transform.Keep,ptr,left,BitVec.add_assoc]

theorem setup_trace (a : Site) (s t : State) (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents (code a) s = decodedEvents (code a) t := by
  cases a <;> simp (config := {decide := true}) [decodedEvents,instructionObservation,dataAccesses,code,
    execInstWithSvc,execAddSubImm,evalAddSub,addWithCarry64_add,execLogicalShift,evalLogical,
    shiftVal,shift64,State.readReg,State.writeReg,State.readReg64,State.writeReg64,State.advancePC,
    RegFile.write,RegFile.read,BitVec.add_assoc,pc,sp]

#print axioms setup_effect
#print axioms setup_trace
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Clear
