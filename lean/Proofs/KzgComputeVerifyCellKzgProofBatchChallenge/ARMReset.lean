import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMAdvance
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Kzg.ExtendedCells.ARM64 (FixedCPU)

variable {s u : State} {b : Buffers} {q : Request} {p : Phase}

theorem AtHead.done (a : AtHead s b q p (p.count q)) :
    Working s b q q.m ∧ b.Prepared q s.mem := by
  have table := a.data
  rw [Phase.end_filled] at table
  exact ⟨table,table.table.complete⟩

theorem Compared.done (a : Compared s u b q p (p.count q)) :
    Working u b q q.m ∧ u.pc = s.pc + exitBytes p := by
  refine ⟨a.head.done.1,?_⟩
  rw [a.pc,if_neg (Nat.lt_irrefl _)]

theorem Compared.more {i : Nat} (a : Compared s u b q p i) (lt : i < p.count q) :
    u.pc = s.pc + passBytes p := by rw [a.pc,if_pos lt]

theorem Working.startIndex (a : Working s b q q.m) :
    let u := runDecoded startIndex s
    AtHead u b q .index 0 ∧ u.pc = s.pc + 4#64 := by
  rw [startIndex_effect]
  obtain ⟨d,cur⟩ := a.put_counter 0 (s.pc + 4#64)
  exact ⟨⟨d,cur,Nat.zero_le _⟩,rfl⟩

theorem Working.startProof (a : Working s b q q.m) :
    let u := runDecoded startProof s
    AtHead u b q .proof 0 ∧ u.pc = s.pc + 4#64 := by
  rw [startProof_effect]
  obtain ⟨d,cur⟩ := a.put_counter 0 (s.pc + 4#64)
  exact ⟨⟨d,cur,Nat.zero_le _⟩,rfl⟩

theorem Working.startCell (a : Working s b q q.m) :
    let u := runDecoded startCell s
    AtHead u b q .cell 0 ∧ u.pc = s.pc + 4#64 := by
  rw [startCell_effect]
  obtain ⟨d,cur⟩ := a.put_counter 0 (s.pc + 4#64)
  exact ⟨⟨d,cur,Nat.zero_le _⟩,rfl⟩

#print axioms AtHead.done
#print axioms Working.startIndex
#print axioms Working.startProof
#print axioms Working.startCell
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64
