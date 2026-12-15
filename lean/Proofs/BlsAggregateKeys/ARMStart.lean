import Proofs.BlsAggregateKeys.ARMSetup
import Proofs.BlsFp12Conjugate.CopyMemory
import Proofs.BlsG1Neg.ARM64CopyTrace

namespace Crypto.BlsAggregateKeys.ARM64

open Arm64
open Crypto.ARM64.Imported (runDecoded)
open Crypto.BlsG1Neg.ARM64
open Crypto.BlsFp12Conjugate (copyWords)

theorem block_frame (n : Nat) (s : State) :
    let t := copiedPairs n s
    t.sp = s.sp ∧ t.status = s.status ∧ t.pc = s.pc + BitVec.ofNat 64 (8*n) ∧
    t.readReg64 .x20 = s.readReg64 .x20 := by
  induction n generalizing s with
  | zero => simp [copiedPairs]
  | succ n ih =>
    obtain ⟨sp, status, pc, out⟩ := ih (copyPairState s)
    have a : (copyPairState s).readReg64 .x20 = s.readReg64 .x20 := by
      simp (config := {decide := true}) [copyPairState,State.readReg64,State.setPC,State.setMem,
        State.writeReg64,RegFile.read,RegFile.write]
    refine ⟨sp,status,?_,out.trans a⟩
    change (copiedPairs n (copyPairState s)).pc = _
    rw [pc,(pair_frame s).2.2,BitVec.add_assoc,← BitVec.ofNat_add]
    rw [show 8 + 8 * n = 8 * (n+1) by omega]

theorem block_effect (n : Nat) (s : State)
    (sv : (copyRegion (s.readReg64 .x11) n).Valid)
    (dv : (copyRegion (s.readReg64 .x12) n).Valid)
    (sep : (copyRegion (s.readReg64 .x11) n).Disjoint (copyRegion (s.readReg64 .x12) n))
    (rights : WordGrants s.mem (s.readReg64 .x11) (s.readReg64 .x12) (2 * n)) :
    let t := runDecoded (pairCode n) s
    t.mem = copyWords s.mem (s.readReg64 .x12) (s.readReg64 .x11) (2 * n) ∧
    t.sp = s.sp ∧ t.status = s.status ∧ t.pc = s.pc + BitVec.ofNat 64 (8*n) ∧
    t.readReg64 .x20 = s.readReg64 .x20 := by
  rw [copy_pairs n s rights]
  exact ⟨copy_pairs_memory n s sv dv sep,block_frame n s⟩

end Crypto.BlsAggregateKeys.ARM64
