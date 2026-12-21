import Proofs.KzgRecoverCellsAndKzgProofs.ARMPointOps

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.PointLoop
open Crypto.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open Blocks (Context Installed Path)
open Transform (Log)
open EthLib.Cryptography.Kzg (CosetEvals)
open Crypto.Kzg.BatchInverse (residue)
open Crypto.Kzg.FrInverse (encodeValue)
open Crypto.BlsMillerLoop (Stack Unchanged)
open EthLib.Cryptography.Bls (Fr)
open Arena (area Impact)
open Short (Domain Holds polynomial digit value)
open Pipeline (absent)

variable {l : Layout} {v : Input} {c : Context} {s t u r w z : State} {xs log tr : Log}
  {ys : List CosetEvals} {i j : Nat} {x : Fr} {p : Pointwise.Stage}

open Pointwise (Stage Buffers)
open Products (index)
open Duplicate (Core)
open FactorCall (Keep)
open Short (temp)


def move (p : Stage) (b : Block) (s : State) := runDecoded (code p b) s
def events (p : Stage) (b : Block) (s : State) := decodedEvents (code p b) s

theorem prepared (p : Stage) (s : State) :
    let t := move p .prepare s
    Keep s t ∧ t.mem = s.mem ∧ t.pc = s.pc + 20#64 ∧
    t.readReg64 .x11 = s.readReg64 .x22 + 1582112#64 ∧
    t.readReg64 .x12 = (s.readReg64 .x26) + (index s <<< 5) := by
  simp (config := {decide := true}) [move,code,Keep,index,runDecoded,execInstWithSvc,execAddSubShift,execAddSubImm,
    evalAddSub,addWithCarry64_add,shiftVal,shift64,State.writeReg,State.readReg,State.readReg64,
    State.writeReg64,State.advancePC,RegFile.read,RegFile.write,BitVec.add_assoc]

theorem prepare_trace (p : Stage) (s t : State) (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    events p .prepare s = events p .prepare t := by
  simp (config := {decide := true}) [events,code,decodedEvents,instructionObservation,dataAccesses,pc,sp,
    execInstWithSvc,execAddSubShift,execAddSubImm,evalAddSub,addWithCarry64_add,shiftVal,shift64,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,RegFile.read,RegFile.write,State.advancePC]

#print axioms prepared
#print axioms prepare_trace
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.PointLoop
