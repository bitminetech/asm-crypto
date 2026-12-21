import Proofs.KzgRecoverCellsAndKzgProofs.ARMStrideControl
import Proofs.KzgRecoverCellsAndKzgProofs.ARMStrideArgs

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Stride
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

open Short (full sparse target)
open Arena (VectorAt)



theorem trace (b : Block) (s t : State)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (test : b = .test → index s = index t ∧ bound s = bound t) :
    events b s = events b t := by
  cases b
  · simp (config := {decide := true}) [events,code,decodedEvents,instructionObservation,dataAccesses,
      execInstWithSvc,execMoveWide,State.writeReg,State.writeReg64,State.advancePC,pc,sp]
  · obtain ⟨ix,lim⟩ := test rfl
    simp [index,bound,State.readReg64,RegFile.read] at ix lim
    simp (config := {decide := true}) [events,code,decodedEvents,instructionObservation,dataAccesses,
      execInstWithSvc,execAddSubShift,evalAddSub,shiftVal,shift64,State.readReg,State.writeReg,
      State.readReg64,State.writeReg64,State.setPState,State.advancePC,State.setPC,
      RegFile.read,ix,lim,pc,sp]
    split <;> simp
  · simp (config := {decide := true}) [events,code,decodedEvents,instructionObservation,dataAccesses,
      execInstWithSvc,execAddSubShift,evalAddSub,State.writeReg,State.writeReg64,State.advancePC,pc,sp]
  · simp (config := {decide := true}) [events,code,decodedEvents,instructionObservation,dataAccesses,
      execInstWithSvc,execAddSubImm,evalAddSub,State.writeReg,State.writeReg64,State.advancePC,State.setPC,pc,sp]

#print axioms trace
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Stride
