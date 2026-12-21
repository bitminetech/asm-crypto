import Proofs.KzgRecoverCellsAndKzgProofs.ARMOuterLoop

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


theorem zero (s : State) :
    let t := run .zero s
    main t = main s ∧ t.status = s.status ∧ t.mem = s.mem ∧
    t.readReg64 .x28 = s.readReg64 .x28 ∧ index t = 0 ∧ t.pc = s.pc + 4#64 := by
  simp (config := {decide := true}) [main,index,bank,run,code,runDecoded,execInstWithSvc,execMoveWide,
    State.readReg64,State.writeReg64,State.writeReg,State.advancePC,RegFile.read,RegFile.write]

theorem zero_trace (s t : State) (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    events .zero s = events .zero t := by
  simp (config := {decide := true}) [events,decodedEvents,instructionObservation,dataAccesses,code,
    execInstWithSvc,execMoveWide,State.writeReg,State.writeReg64,State.advancePC,pc,sp]

#print axioms zero
#print axioms zero_trace
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Factors
