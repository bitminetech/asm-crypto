import Proofs.KzgVerifyCellKzgProofBatch.SearchSlots
import Proofs.KzgVerifyCellKzgProofBatch.RISCVSearchVisit

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 3600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Search

open Blocks (Context Installed Path)
open EthLib.Cryptography.Kzg (KZGCommitment)
open Crypto.RISCV64 (CPU)
open Block (out cursor row slot)

def advanced (s : CPU) := out .advance (visited s)

structure Miss (c : Context) (keys : Array KZGCommitment) (key : KZGCommitment)
    (j : Nat) (s : CPU) : Prop extends Visit c keys key j s where
  ne : j ≠ Lookup.position keys key
  grant : Block.Grants c .advance (visited s)

variable {c : Context} {s t : CPU} {keys : Array KZGCommitment} {key : KZGCommitment} {j : Nat}

theorem Miss.start (h : Miss c keys key j s) : Block.At c .advance (visited s) := by
  obtain ⟨pc,k,m,_⟩ := h.toVisit.effect
  rw [if_neg h.ne] at pc
  exact ⟨pc,Blocks.sameImage h.image m,h.grant⟩

theorem Miss.effect (h : Miss c keys key j s) :
    let u := advanced s
    u.pc = c.base + BitVec.ofNat 64 (Block.offset .test) ∧ Arrays.Keep s u ∧
    u.mem = SearchSlots.step s.mem (s.reg 2) (j+1) ∧
    second u = second s ∧ row u = row s := by
  obtain ⟨_,k,m,q,r⟩ := h.toVisit.effect
  obtain ⟨pc,keep,mem,key,idx⟩ := Block.advance_effect (visited s)
  have stored : (advanced s).mem = SearchSlots.step s.mem (s.reg 2) (j+1) := by
    have val : Block.index (visited s) = BitVec.ofNat 64 j := by
      rw [← h.current,BitVec.ofNat_toNat]
      simp only [Block.index,Block.addr,m,k.1,BitVec.setWidth_eq]
    rw [advanced,mem,Block.addr,val,k.1,m,SearchSlots.step,BitVec.ofNat_add]
    rfl
  refine ⟨?_,k.trans keep,stored,key.trans q,idx.trans r⟩
  · rw [advanced,pc,h.start.pc,BitVec.add_assoc]
    rfl

theorem Miss.paired (h : Miss c keys key j s) (g : Miss c keys key j t)
    (stack : s.reg 2 = t.reg 2) (same : entry s j = entry t j)
    (lhs : pointer s j = pointer t j) (rhs : second s = second t) :
    ∃ log, Path c s log (advanced s) ∧ Path c t log (advanced t) ∧ log.length = 64 := by
  obtain ⟨log,l,r,n⟩ := h.toVisit.paired g.toVisit stack same lhs rhs
  have sp := h.toVisit.effect.2.1.1.trans (stack.trans g.toVisit.effect.2.1.1.symm)
  obtain ⟨suffix,u,v,m⟩ := h.start.paired g.start sp trivial
  exact ⟨_,l.append u,r.append v,by rw [List.length_append,n,m]; rfl⟩

#print axioms Miss.start
#print axioms Miss.effect
#print axioms Miss.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Search
