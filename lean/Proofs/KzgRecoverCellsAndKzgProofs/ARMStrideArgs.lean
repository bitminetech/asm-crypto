import Proofs.KzgRecoverCellsAndKzgProofs.ARMStrideState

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



theorem init (s : State) :
    let t := move .init s
    FactorCall.Keep s t ∧ t.mem = s.mem ∧ index t = 0 ∧ t.pc = s.pc + 4#64 := by
  simp (config := {decide := true}) [move,code,FactorCall.Keep,index,runDecoded,execInstWithSvc,
    execMoveWide,State.readReg64,State.writeReg64,State.writeReg,State.advancePC,RegFile.read,RegFile.write]

theorem args (s : State) :
    let t := move .args s
    FactorCall.Keep s t ∧ t.mem = s.mem ∧ index t = index s ∧ t.pc = s.pc + 8#64 ∧
    t.readReg64 .x10 = s.readReg64 .x28 + (index s <<< 5) ∧
    t.readReg64 .x11 = s.readReg64 .x27 + (index s <<< 11) := by
  simp (config := {decide := true}) [move,code,FactorCall.Keep,index,runDecoded,execInstWithSvc,
    execAddSubShift,evalAddSub,addWithCarry64_add,shiftVal,shift64,State.readReg,State.writeReg,
    State.readReg64,State.writeReg64,State.advancePC,RegFile.read,RegFile.write,BitVec.add_assoc]

#print axioms init
#print axioms args
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Stride
