import Proofs.KzgRecoverCellsAndKzgProofs.ARMPointPrepare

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


def Stable (s t : State) :=
  Factors.main t = Factors.main s ∧
  t.readReg64 .x26 = s.readReg64 .x26 ∧ t.readReg64 .x27 = s.readReg64 .x27 ∧
  t.readReg64 .x28 = s.readReg64 .x28 ∧ t.status = s.status

theorem advance_effect (p : Stage) (s : State) :
    let t := move p .next s
    Stable s t ∧ t.mem = s.mem ∧
    t.readReg64 .x25 = s.readReg64 .x25 + 1 ∧
    t.pc = s.pc + (if (s.readReg64 .x25 + 1).toNat < 8192 then (-56#64) else 12#64) := by
  have carry (x : BitVec 64) : (AddWithCarry64 x 18446744073709543423#64 true).2.c =
      decide (8192 ≤ x.toNat) := carry64_sub_ge x 8192#64
  simp (config := {decide := true}) [move,Stable,Factors.main,bank,code,runDecoded,execInstWithSvc,execAddSubImm,
    evalAddSub,addWithCarry64_add,carry,ConditionHolds,State.setPState,State.setPC,State.readReg,State.writeReg,
    State.readReg64,State.writeReg64,State.advancePC,RegFile.write,RegFile.read,BitVec.add_assoc]
  split <;> simp_all

theorem advance_trace (p : Stage) (s t : State) (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (same : s.readReg64 .x25 = t.readReg64 .x25) :
    decodedEvents (code p .next) s = decodedEvents (code p .next) t := by
  simp [State.readReg64,RegFile.read] at same
  simp (config := {decide := true}) [code,decodedEvents,instructionObservation,dataAccesses,
    execInstWithSvc,execAddSubImm,evalAddSub,State.readReg,State.setPState,State.writeReg,State.writeReg64,State.advancePC,pc,sp,State.readReg64,RegFile.read,RegFile.write,same]
  split <;> simp [State.setPC]

#print axioms advance_effect
#print axioms advance_trace
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.PointLoop
