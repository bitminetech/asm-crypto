import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMLengthRoute
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMReturnPath
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMMetadata
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Kzg.ExtendedCells.ARM64 (FixedCPU)

open Crypto.HMACSHA256.ARM64 (enteredState)
open Crypto.Kzg.FrPow.ARM64 (SaveGrants)

def afterGuard (s : State) := runDecoded (enter ++ capacity) s

variable {s u : State} {b : Buffers} {q : Request}

theorem entry_decision (a : Arguments (enteredState s 96) b q) (v : b.Valid q) (save : SaveGrants s) :
    Captured (enteredState s 96) (runDecoded capture (enteredState s 96)) ∧
    GuardKept (runDecoded capture (enteredState s 96)) (afterGuard s) ∧
    BlockInputs (afterGuard s) b q ∧
    (afterGuard s).pc = s.pc + if b.scratch.bytes < required q then 464#64 else 88#64 := by
  have pc : (enteredState s 96).pc = s.pc + 28#64 := rfl
  obtain ⟨c,k,p,done⟩ := a.test v
  rw [afterGuard,entry_run s save]
  refine ⟨c,k,p,?_⟩
  rw [pc,BitVec.add_assoc] at done
  unfold tested at done
  rw [done]
  split <;> rfl

inductive Screen (b : Buffers) (q : Request) (s : State) : State → Prop
  | small (low : b.scratch.bytes < required q)
      (branch : (afterGuard s).pc = s.pc + 464#64)
      (result : reference b.scratch.bytes q = (1,none)) :
      Screen b q s (afterGuard s)
  | mismatch {u : State} (space : required q ≤ b.scratch.bytes) (different : ¬Lengths q)
      (start : (afterGuard s).pc = s.pc + 88#64)
      (route : LengthRoute s.pc (afterGuard s) u)
      (kept : Unchanged (afterGuard s) u)
      (branch : u.pc = s.pc + 496#64)
      (result : reference b.scratch.bytes q = (15,none)) : Screen b q s u
  | ready {u : State} (ok : b.Ready q)
      (start : (afterGuard s).pc = s.pc + 88#64)
      (route : LengthRoute s.pc (afterGuard s) u)
      (kept : Unchanged (afterGuard s) u)
      (branch : u.pc = s.pc + 128#64)
      (inputs : LengthInputs u b q) : Screen b q s u

theorem screen (v : b.Valid q) (p : BlockInputs (afterGuard s) b q)
    (pc : (afterGuard s).pc = s.pc + if b.scratch.bytes < required q then 464#64 else 88#64)
    (readA : (afterGuard s).mem.canRead (b.cellIndices.region.base + 16#64) 8 = true)
    (readB : (afterGuard s).mem.canRead (b.cells.region.base + 16#64) 8 = true)
    (readC : (afterGuard s).mem.canRead (b.proofs.region.base + 16#64) 8 = true) :
    ∃ u, Screen b q s u := by
  by_cases small : b.scratch.bytes < required q
  · rw [if_pos small] at pc
    exact ⟨_,.small small pc (by rw [reference,if_pos small])⟩
  · rw [if_neg small] at pc
    obtain ⟨u,path,inputs,kept,dest⟩ := p.route v pc readA readB readC
    have space := Nat.le_of_not_lt small
    by_cases good : Lengths q
    · rw [if_pos good] at dest
      exact ⟨u,.ready ⟨v,space,good⟩ pc path kept dest inputs⟩
    · rw [if_neg good] at dest
      exact ⟨u,.mismatch space good pc path kept dest (by rw [reference,if_neg small,if_pos good])⟩

#print axioms entry_decision
#print axioms screen
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64
