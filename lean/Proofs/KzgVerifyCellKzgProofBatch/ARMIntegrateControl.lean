import Proofs.KzgVerifyCellKzgProofBatch.ARMIntegrateOps

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Integrate.Control

open Arm64 Crypto.ARM64.Imported
open Crypto.Keccak256.ARM64 (decodeChunk)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.BlsExpandMessageXmd.ARM64 (observations)

def cmp : Instr := .addSubShift .W64 .SUBS .xzr .x27 .x26 .LSL 0

theorem branch (s : State) :
    runDecoded (code .test) s =
      (s.setPState (AddWithCarry64 (s.readReg64 .x27) (~~~s.readReg64 .x26) true).2).setPC
        (s.pc + if (s.readReg64 .x27).toNat < (s.readReg64 .x26).toNat
          then 8#64 else 132#64) := by
  let flags := (AddWithCarry64 (s.readReg64 .x27) (~~~s.readReg64 .x26) true).2
  have carry : flags.c = decide ((s.readReg64 .x26).toNat ≤ (s.readReg64 .x27).toNat) := carry64_sub_ge _ _
  have compare : execute cmp s = (s.setPState flags).advancePC := by
    change ((s.writeReg64 .xzr
      (AddWithCarry64 (s.readReg64 .x27) (~~~shiftVal .W64 (s.readReg64 .x26) .LSL 0) true).1).setPState
      (AddWithCarry64 (s.readReg64 .x27) (~~~shiftVal .W64 (s.readReg64 .x26) .LSL 0) true).2).advancePC = _
    rw [show shiftVal .W64 (s.readReg64 .x26) .LSL 0 = s.readReg64 .x26 by simp [shiftVal, shift64]]
    rfl
  change execute (.bCond .CS (132#64 - 4#64)) (execute cmp s) = _
  rw [compare]
  change (if flags.c then (s.setPState flags).setPC (s.pc + 4#64 + (132#64 - 4#64)) else
    (s.setPState flags).setPC (s.pc + 4#64 + 4#64)) = _
  rw [carry,BitVec.add_assoc,BitVec.add_comm 4#64 (_ - _),BitVec.sub_add_cancel]
  by_cases h : (s.readReg64 .x27).toNat < (s.readReg64 .x26).toNat
  · rw [if_pos h, decide_eq_false (Nat.not_le.mpr h)]
    rw [BitVec.add_assoc s.pc 4#64 4#64]
    rfl
  · rw [if_neg h, decide_eq_true (Nat.le_of_not_lt h)]
    rfl

theorem advance (s : State) :
    runDecoded (code .back) s =
      (s.writeReg64 .x27 (s.readReg64 .x27 + 1)).setPC (s.pc + (-124#64)) := by
  have plus (x : BitVec 64) : (AddWithCarry64 x 1 false).1 = x + 1 := by
    simp [AddWithCarry64,BitVec.truncate_eq_setWidth,BitVec.setWidth_add,BitVec.add_comm]
  change (s.writeReg64 .x27 (AddWithCarry64 (s.readReg64 .x27) 1 false).1).setPC
    (s.pc + 4#64 + ((-124#64) - 4#64)) = _
  rw [plus,BitVec.add_assoc,BitVec.add_comm 4#64 (_ - _),BitVec.sub_add_cancel]

theorem events (s : State) :
    decodedEvents (code .test) s = observations s.pc s.sp (runDecoded (code .test) s).pc [[]] ∧
    decodedEvents (code .back) s = observations s.pc s.sp (runDecoded (code .back) s).pc [[]] := by
  simp (config := {decide := true}) [code,observations,runDecoded,decodedEvents,
    instructionObservation,dataAccesses,execInstWithSvc,execAddSubShift,execAddSubImm,
    evalAddSub,State.writeReg,State.writeReg64,State.advancePC,State.setPState,State.setPC]
  all_goals split <;> rfl

theorem same_trace (s t : State) (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (i : s.readReg64 .x27 = t.readReg64 .x27) (n : s.readReg64 .x26 = t.readReg64 .x26) :
    decodedEvents (code .test) s = decodedEvents (code .test) t ∧
    decodedEvents (code .back) s = decodedEvents (code .back) t := by
  rw [(events s).1,(events t).1,(events s).2,(events t).2,branch,branch,advance,advance]
  simp only [State.setPC,pc,sp,i,n,and_self]

#print axioms branch
#print axioms advance
#print axioms same_trace
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Integrate.Control
