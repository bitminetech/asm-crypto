import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMChecks
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMLoop
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 5000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Kzg.ExtendedCells.ARM64 (FixedCPU)


variable {s u : State} {b : Buffers} {q : Request} {p : Phase} {i k : Nat}

theorem Working.put_counter (a : Working s b q k) (value addr : BitVec 64) :
    let u := (s.writeReg64 .x28 value).setPC addr
    Working u b q k ∧ u.readReg64 .x28 = value :=
  ⟨⟨a.ready,a.payload,a.table,a.commitments,a.commitmentIndices,a.cellIndices,
    a.cells,a.proofs,a.dest,a.result,a.m,a.n⟩,rfl⟩

def backBytes : Phase → BitVec 64
  | .commit => -36#64
  | .index => -20#64
  | .proof => -28#64
  | .cell => -28#64

def advanceLoop (s : State) : Phase → State
  | .commit => runDecoded (commitNext ++ commitBack) s
  | .index => runDecoded (indexNext ++ indexBack) s
  | .proof => runDecoded (proofNext ++ proofBack) s
  | .cell => runDecoded (cellNext ++ cellBack) s

theorem Working.advance (a : Working s b q (p.filled q (i+1)))
    (pos : cursor s p = BitVec.ofNat 64 i) (bound : i < p.count q) :
    AtHead (advanceLoop s p) b q p (i+1) ∧
    (advanceLoop s p).pc = s.pc + backBytes p := by
  have step : cursor s p + 1#64 = BitVec.ofNat 64 (i+1) := by
    rw [pos,BitVec.ofNat_add]
  obtain ⟨d,cur⟩ := a.put_counter (s.readReg64 .x28 + 1#64) (s.pc + backBytes p)
  cases p <;> simp only [advanceLoop,commit_advance,index_advance,proof_advance,cell_advance]
  all_goals exact ⟨⟨d,cur.trans step,bound⟩,rfl⟩

#print axioms Working.advance
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64
