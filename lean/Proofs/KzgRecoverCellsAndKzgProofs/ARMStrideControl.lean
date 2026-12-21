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

private theorem zf (a b : Address) :
    (AddWithCarry64 a (~~~b) true).2.z = decide (a.toNat = b.toNat) := by
  change ((AddWithCarry64 a (~~~b) true).1 == 0#64) = _
  rw [addWithCarry64_sub]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq,decide_eq_true_eq,BitVec.sub_eq_iff_eq_add,BitVec.zero_add,BitVec.toNat_inj]

theorem branch (s : State) :
    let t := move .test s
    FactorCall.Keep s t ∧ t.mem = s.mem ∧ index t = index s ∧
    t.pc = s.pc + (if (bound s).toNat < (index s).toNat then 40#64 else 8#64) := by
  simp (config := {decide := true}) [move,FactorCall.Keep,index,bound,code,runDecoded,execInstWithSvc,
    execAddSubShift,evalAddSub,shiftVal,shift64,State.readReg,State.writeReg,State.readReg64,
    State.writeReg64,State.advancePC,State.setPC,State.setPState,RegFile.read,
    BitVec.add_assoc,ConditionHolds,carry64_sub_ge,zf]
  split <;> simp_all <;> omega

theorem advance (s : State) :
    let t := move .back s
    FactorCall.Keep s t ∧ t.mem = s.mem ∧ index t = index s + 1 ∧
    t.pc = s.pc + (-32#64) := by
  simp (config := {decide := true}) [move,FactorCall.Keep,index,code,runDecoded,execInstWithSvc,
    execAddSubImm,evalAddSub,addWithCarry64_add,State.readReg,State.writeReg,State.readReg64,
    State.writeReg64,State.advancePC,State.setPC,RegFile.read,RegFile.write,BitVec.add_assoc]

#print axioms branch
#print axioms advance
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Stride
