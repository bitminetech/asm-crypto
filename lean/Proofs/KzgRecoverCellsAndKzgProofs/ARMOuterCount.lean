import Proofs.KzgRecoverCellsAndKzgProofs.ARMOuterReady

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Factors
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
  {ys : List CosetEvals} {i j : Nat} {x : Fr} {p : Array Fr}

open Crypto.BlsFp12Conjugate.ARM64 (move)

theorem count (s : State) :
    let t := run .count s
    Same s t ∧ t.mem = s.mem ∧ t.readReg64 .x21 = s.readReg64 .x21 ∧
    t.readReg64 .x27 = index s ∧ t.pc = s.pc + 4#64 := by
  simp (config := {decide := true}) [run,code,runDecoded,move,execInstWithSvc,execLogicalShift,
    evalLogical,shiftVal,shift64,State.readReg,State.writeReg,State.readReg64,State.writeReg64,
    State.advancePC,RegFile.read,RegFile.write,index]
  constructor <;> simp (config := {decide := true}) [main,bank,State.readReg64,RegFile.read]

theorem count_trace (s t : State) (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    events .count s = events .count t := by
  simp (config := {decide := true}) [events,code,move,decodedEvents,instructionObservation,
    dataAccesses,execInstWithSvc,execLogicalShift,evalLogical,shiftVal,shift64,State.readReg,State.writeReg,State.writeReg64,State.advancePC,pc,sp]

#print axioms count
#print axioms count_trace
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Factors
