import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86Advance
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.X86_64 (byteView byteView_read64)

variable {s u : Cpu} {b : Buffers} {q : Request} {p : Phase}

theorem AtHead.done (a : AtHead s b q p (p.count q)) :
    Working s b q q.m ∧ b.Prepared q (byteView s.mem) := by
  have table := a.data
  rw [Phase.end_filled] at table
  exact ⟨table,table.table.complete⟩

theorem Compared.done (a : Compared s u b q p (p.count q)) :
    Working u b q q.m ∧ u.rip = s.rip + exitBytes p := by
  refine ⟨a.head.done.1,?_⟩
  rw [a.pc,if_neg (Nat.lt_irrefl _)]

theorem Compared.more {i : Nat} (a : Compared s u b q p i) (lt : i < p.count q) :
    u.rip = s.rip + passBytes p := by rw [a.pc,if_pos lt]

theorem Working.startIndex (a : Working s b q q.m) :
    let u := execute startIndex s
    AtHead u b q .index 0 ∧ u.rip = s.rip + 2#64 := by
  obtain ⟨pc,regs,mem,live,_⟩ := startIndex_effect s a.live
  obtain ⟨d,cur⟩ := a.set_index 0 regs live mem
  exact ⟨⟨d,cur,Nat.zero_le _⟩,pc⟩

theorem Working.startProof (a : Working s b q q.m) :
    let u := execute startProof s
    AtHead u b q .proof 0 ∧ u.rip = s.rip + 9#64 := by
  rw [startProof_effect s a.live]
  obtain ⟨d,cur⟩ := a.set_counter (u := {s with mem := s.mem.writeSize .q (counter s) 0, rip := s.rip + 9#64})
    0 (Eq.refl s.regs) a.live rfl
  exact ⟨⟨d,cur,Nat.zero_le _⟩,rfl⟩

theorem Working.startCell (a : Working s b q q.m) :
    let u := execute startCell s
    AtHead u b q .cell 0 ∧ u.rip = s.rip + 9#64 := by
  rw [startCell_effect s a.live]
  obtain ⟨d,cur⟩ := a.set_counter (u := {s with mem := s.mem.writeSize .q (counter s) 0, rip := s.rip + 9#64})
    0 (Eq.refl s.regs) a.live rfl
  exact ⟨⟨d,cur,Nat.zero_le _⟩,rfl⟩

#print axioms AtHead.done
#print axioms Working.startIndex
#print axioms Working.startProof
#print axioms Working.startCell
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
