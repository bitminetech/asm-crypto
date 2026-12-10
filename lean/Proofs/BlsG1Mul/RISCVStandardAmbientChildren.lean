import Proofs.BlsG1Mul.RISCVStandardAmbientOutput

namespace Crypto.BlsG1Mul.Standard.RISCV64
open Crypto.Baseline (BorrowScope)
open Crypto.RISCV64 (CPU Memory)
open Crypto.BlsFp6Mul.RISCV64 (view view_mem view_pc view_register restrictMem restricted_read64)
open Crypto.BlsFpNeg.ARM64 (readWords)
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

theorem read_words_clipped (scope : BorrowScope) (m : Memory) (p : BitVec 64) :
    readWords (restrictMem scope m) p = readWords m p := by
  simp only [readWords, restricted_read64]

theorem clipped_double_code (scope : BorrowScope) (old new : CPU)
    (h : DoubleCode old)
    (mem : new.mem = restrictMem scope old.mem)
    (stack : activeStack new = activeStack old)
    (pool : ∀ op, Crypto.BlsG1Double.Standard.RISCV64.poolRegion new op = Crypto.BlsG1Double.Standard.RISCV64.poolRegion old op)
    (code : ∀ r, Crypto.BlsG1Double.Standard.RISCV64.extent new r = Crypto.BlsG1Double.Standard.RISCV64.extent old r)
    (placed : Crypto.BlsG1Double.Standard.RISCV64.Placed new new)
    (held : ∀ op p, (Crypto.BlsG1Double.Standard.RISCV64.poolRegion old op).Contains p → scope.protected p) :
    DoubleCode new := by
  refine ⟨placed,?_,?_,?_,?_,?_,?_,?_⟩
  · intro op; rw [pool]; exact h.poolValid op
  · intro r; rw [code]; exact h.codeValid r
  · intro op; rw [stack,pool]; exact h.stackPool op
  · intro r; rw [stack,code]; exact h.stackCode r
  · intro op; rw [mem,pool]
    exact clipped_read_window scope old.mem _ (h.poolValid op) (h.readPool op) (held op)
  · intro op; rw [mem,pool,read_words_clipped]; exact h.modulusMatches op
  · rw [mem,pool,restricted_read64]; exact h.inverseMatches

theorem clipped_add_code (scope : BorrowScope) (old new : CPU)
    (h : AddCode old)
    (mem : new.mem = restrictMem scope old.mem)
    (stack : activeStack new = activeStack old)
    (pool : ∀ op, Crypto.BlsG1Add.Standard.RISCV64.poolRegion new op = Crypto.BlsG1Add.Standard.RISCV64.poolRegion old op)
    (one : Crypto.BlsG1Add.Standard.RISCV64.oneRegion new = Crypto.BlsG1Add.Standard.RISCV64.oneRegion old)
    (code : ∀ r, Crypto.BlsG1Add.Standard.RISCV64.extent new r = Crypto.BlsG1Add.Standard.RISCV64.extent old r)
    (placed : Crypto.BlsG1Add.Standard.RISCV64.Placed new new)
    (held : ∀ op p, (Crypto.BlsG1Add.Standard.RISCV64.poolRegion old op).Contains p → scope.protected p)
    (heldOne : ∀ p, (Crypto.BlsG1Add.Standard.RISCV64.oneRegion old).Contains p → scope.protected p) :
    AddCode new := by
  refine ⟨placed,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro op; rw [pool]; exact h.poolValid op
  · rw [one]; exact h.oneValid
  · intro r; rw [code]; exact h.codeValid r
  · intro op; rw [stack,pool]; exact h.stackPool op
  · rw [stack,one]; exact h.stackOne
  · intro r; rw [stack,code]; exact h.stackCode r
  · intro op; rw [mem,pool]
    exact clipped_read_window scope old.mem _ (h.poolValid op) (h.readPool op) (held op)
  · rw [mem,one]
    exact clipped_read_window scope old.mem _ h.oneValid h.readOne heldOne
  · rw [mem,one,read_words_clipped]; exact h.oneMatches
  · intro op; rw [mem,pool,read_words_clipped]; exact h.modulusMatches op
  · rw [mem,pool,restricted_read64]; exact h.inverseMatches

#print axioms clipped_double_code
#print axioms clipped_add_code
end Crypto.BlsG1Mul.Standard.RISCV64
