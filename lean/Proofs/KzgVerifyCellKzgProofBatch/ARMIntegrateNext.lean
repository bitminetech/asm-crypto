import Proofs.KzgVerifyCellKzgProofBatch.ARMIntegrateStore

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Integrate

open Arm64 Crypto.ARM64.Imported
open Crypto.Keccak256.ARM64 (decodeChunk)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.BlsExpandMessageXmd.ARM64 (observations)

def advance (s : State) := runDecoded (code .next) s

theorem advance_effect (s : State) :
    let t := advance s
    Arrays.Keep s t ∧ t.mem = s.mem ∧
    t.readReg64 .x27 = s.readReg64 .x27 ∧ t.readReg64 .x28 = s.readReg64 .x28 ∧
    t.readReg64 .x13 = s.readReg64 .x13 + 1 ∧
    t.pc = s.pc + (if (s.readReg64 .x13 + 1).toNat < 64 then (-72#64) else 12#64) := by
  have carry (x : BitVec 64) : (AddWithCarry64 x 18446744073709551551#64 true).2.c =
      decide (64 ≤ x.toNat) := carry64_sub_ge x 64#64
  simp (config := {decide := true}) [advance,Arrays.Keep,code,runDecoded,execInstWithSvc,execAddSubImm,
    evalAddSub,addWithCarry64_add,carry,ConditionHolds,State.setPState,State.setPC,State.readReg,State.writeReg,
    State.readReg64,State.writeReg64,State.advancePC,RegFile.write,RegFile.read,BitVec.add_assoc]
  split <;> simp_all

theorem advance_trace (s t : State) (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (same : s.readReg64 .x13 = t.readReg64 .x13) :
    decodedEvents (code .next) s = decodedEvents (code .next) t := by
  simp [State.readReg64,RegFile.read] at same
  simp (config := {decide := true}) [code,decodedEvents,instructionObservation,dataAccesses,
    execInstWithSvc,execAddSubImm,evalAddSub,State.readReg,State.setPState,State.writeReg,State.writeReg64,State.advancePC,pc,sp,State.readReg64,RegFile.read,RegFile.write,same]
  split <;> simp [State.setPC]

#print axioms advance_effect
#print axioms advance_trace
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Integrate
