import Proofs.KzgVerifyCellKzgProofBatch.ARMArrayPath
import Proofs.KzgVerifyCellKzgProofBatch.Iterate
import Proofs.ARM64.ImportedRound
import Proofs.ARM64.ImportedArithmetic
import Proofs.BlsExpandMessageXmd.ARMEvents

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Rows

open Arm64 Crypto.ARM64.Imported
open Crypto.Keccak256.ARM64 (decodeChunk)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.BlsExpandMessageXmd.ARM64 (observations)

def site : Rows → RowSite
  | .commitments => ⟨292,500,508⟩
  | .cells => ⟨512,544,552⟩
  | .proofs => ⟨556,592,600⟩

def cmp : Instr := .addSubShift .W64 .SUBS .xzr .x27 .x26 .LSL 0
def test (l : Rows) : List Instr := [cmp, .bCond .CS ((site l).exitDelta - 4#64)]
def back (l : Rows) : List Instr :=
  [.addSubImm .W64 .ADD .x27 .x27 1 false, .b ((site l).backDelta - 4#64)]

theorem branch (l : Rows) (s : State) :
    runDecoded (test l) s =
      (s.setPState (AddWithCarry64 (s.readReg64 .x27) (~~~s.readReg64 .x26) true).2).setPC
        (s.pc + if (s.readReg64 .x27).toNat < (s.readReg64 .x26).toNat
          then 8#64 else (site l).exitDelta) := by
  let flags := (AddWithCarry64 (s.readReg64 .x27) (~~~s.readReg64 .x26) true).2
  have carry : flags.c = decide ((s.readReg64 .x26).toNat ≤ (s.readReg64 .x27).toNat) := carry64_sub_ge _ _
  have compare : execute cmp s = (s.setPState flags).advancePC := by
    change ((s.writeReg64 .xzr
      (AddWithCarry64 (s.readReg64 .x27) (~~~shiftVal .W64 (s.readReg64 .x26) .LSL 0) true).1).setPState
      (AddWithCarry64 (s.readReg64 .x27) (~~~shiftVal .W64 (s.readReg64 .x26) .LSL 0) true).2).advancePC = _
    rw [show shiftVal .W64 (s.readReg64 .x26) .LSL 0 = s.readReg64 .x26 by simp [shiftVal, shift64]]
    rfl
  change execute (.bCond .CS ((site l).exitDelta - 4#64)) (execute cmp s) = _
  rw [compare]
  change (if flags.c then (s.setPState flags).setPC (s.pc + 4#64 + ((site l).exitDelta - 4#64)) else
    (s.setPState flags).setPC (s.pc + 4#64 + 4#64)) = _
  rw [carry,BitVec.add_assoc,BitVec.add_comm 4#64 (_ - _),BitVec.sub_add_cancel]
  by_cases h : (s.readReg64 .x27).toNat < (s.readReg64 .x26).toNat
  · rw [if_pos h, decide_eq_false (Nat.not_le.mpr h)]
    rw [BitVec.add_assoc s.pc 4#64 4#64]
    rfl
  · rw [if_neg h, decide_eq_true (Nat.le_of_not_lt h)]
    rfl

theorem advance (l : Rows) (s : State) :
    runDecoded (back l) s =
      (s.writeReg64 .x27 (s.readReg64 .x27 + 1)).setPC (s.pc + (site l).backDelta) := by
  have plus (x : BitVec 64) : (AddWithCarry64 x 1 false).1 = x + 1 := by
    simp [AddWithCarry64,BitVec.truncate_eq_setWidth,BitVec.setWidth_add,BitVec.add_comm]
  change (s.writeReg64 .x27 (AddWithCarry64 (s.readReg64 .x27) 1 false).1).setPC
    (s.pc + 4#64 + ((site l).backDelta - 4#64)) = _
  rw [plus,BitVec.add_assoc,BitVec.add_comm 4#64 (_ - _),BitVec.sub_add_cancel]

theorem events (l : Rows) (s : State) :
    decodedEvents (test l) s = observations s.pc s.sp (runDecoded (test l) s).pc [[]] ∧
    decodedEvents (back l) s = observations s.pc s.sp (runDecoded (back l) s).pc [[]] := by
  simp (config := {decide := true}) [test,back,cmp,observations,runDecoded,decodedEvents,
    instructionObservation,dataAccesses,execInstWithSvc,execAddSubShift,execAddSubImm,
    evalAddSub,State.writeReg,State.writeReg64,State.advancePC,State.setPState,State.setPC]
  all_goals split <;> rfl

theorem same_trace (l : Rows) (s t : State) (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (i : s.readReg64 .x27 = t.readReg64 .x27) (n : s.readReg64 .x26 = t.readReg64 .x26) :
    decodedEvents (test l) s = decodedEvents (test l) t ∧
    decodedEvents (back l) s = decodedEvents (back l) t := by
  rw [(events l s).1,(events l t).1,(events l s).2,(events l t).2,branch,branch,advance,advance]
  simp only [State.setPC,pc,sp,i,n,and_self]

#print axioms branch
#print axioms advance
#print axioms same_trace
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Rows
