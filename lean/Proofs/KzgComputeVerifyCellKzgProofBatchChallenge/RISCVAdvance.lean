import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVChecks
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVLoop
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 5000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64

open Crypto.RISCV64 (CPU Reg Addr Instruction reg_advance reg_put pc_advance reg_zero)
open Crypto.X25519.Invert.RISCV64 (Op scalar)
open Crypto.Kzg.FrInverse.RISCV64 (run)


variable {s u : CPU} {b : Buffers} {q : Request} {p : Phase} {i k : Nat}

theorem Working.put_counter (a : Working s b q k) (value addr : Addr) (r : Reg)
    (which : r = 6#5 ∨ r = 26#5) :
    let u := {s.put r value with pc := addr}
    Working u b q k ∧ u.reg r = value := by
  dsimp only
  rcases which with rfl|rfl
  all_goals
    refine ⟨⟨a.ready,a.payload,a.table,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
    all_goals simp (config := {decide := true}) [CPU.reg,CPU.put]
    · exact a.commitments
    · exact a.commitmentIndices
    · exact a.cellIndices
    · exact a.cells
    · exact a.proofs
    · exact a.dest
    · exact a.result
    · exact a.m
    · exact a.n

def backBytes : Phase → BitVec 64
  | .commit => -44#64
  | .index => -18#64
  | .proof => -26#64
  | .cell => -28#64

def advanceLoop (s : CPU) : Phase → CPU
  | .commit => run (commitNext ++ commitBack) s
  | .index => run (indexNext ++ indexBack) s
  | .proof => run (proofNext ++ proofBack) s
  | .cell => run (cellNext ++ cellBack) s

theorem Working.advance (a : Working s b q (p.filled q (i+1)))
    (pos : cursor s p = BitVec.ofNat 64 i) (bound : i < p.count q) :
    AtHead (advanceLoop s p) b q p (i+1) ∧
    (advanceLoop s p).pc = s.pc + backBytes p := by
  have step : cursor s p + 1#64 = BitVec.ofNat 64 (i+1) := by
    rw [pos,BitVec.ofNat_add]
  cases p
  · rw [advanceLoop,commit_advance]
    obtain ⟨d,cur⟩ := a.put_counter (s.reg 26#5 + 1#64) (s.pc + (-44#64)) 26#5 (by decide)
    exact ⟨⟨d,cur.trans step,bound⟩,rfl⟩
  · rw [advanceLoop,index_advance]
    obtain ⟨d,cur⟩ := a.put_counter (s.reg 6#5 + 1#64) (s.pc + (-18#64)) 6#5 (by decide)
    exact ⟨⟨d,cur.trans step,bound⟩,rfl⟩
  · rw [advanceLoop,proof_advance]
    obtain ⟨d,cur⟩ := a.put_counter (s.reg 26#5 + 1#64) (s.pc + (-26#64)) 26#5 (by decide)
    exact ⟨⟨d,cur.trans step,bound⟩,rfl⟩
  · rw [advanceLoop,cell_advance]
    obtain ⟨d,cur⟩ := a.put_counter (s.reg 26#5 + 1#64) (s.pc + (-28#64)) 26#5 (by decide)
    exact ⟨⟨d,cur.trans step,bound⟩,rfl⟩

#print axioms Working.advance
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64
