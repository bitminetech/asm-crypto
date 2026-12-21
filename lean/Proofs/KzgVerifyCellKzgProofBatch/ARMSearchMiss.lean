import Proofs.KzgVerifyCellKzgProofBatch.SearchSlots
import Proofs.KzgVerifyCellKzgProofBatch.ARMSearchVisit

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 3600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Search

open Blocks (Context Installed Path)
open EthLib.Cryptography.Kzg (KZGCommitment)
open Arm64 Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (run_append)
open Block (out cursor row slot)

def advanced (s : State) := out .advance (visited s)

structure Miss (c : Context) (keys : Array KZGCommitment) (key : KZGCommitment)
    (j : Nat) (s : State) : Prop extends Visit c keys key j s where
  ne : j ≠ Lookup.position keys key
  write : s.mem.canWrite (Block.addr s) 8 = true

variable {c : Context} {s t : State} {keys : Array KZGCommitment} {key : KZGCommitment} {j : Nat}

theorem Miss.start (h : Miss c keys key j s) : Block.At c .advance (visited s) := by
  obtain ⟨pc,k,m,_⟩ := h.toVisit.effect
  rw [if_neg h.ne] at pc
  refine ⟨pc,Blocks.sameImage h.image m,k.2.2.2.2.2.2.2.2.2.trans h.live,?_,?_⟩
  · simpa only [State.spAligned,k.1] using h.aligned
  · rw [Block.Permitted,Block.addr,k.1,m]
    exact ⟨h.rights.1,h.write⟩

theorem Miss.effect (h : Miss c keys key j s) :
    let u := advanced s
    u.pc = c.base + BitVec.ofNat 64 (Block.offset .test) ∧ Arrays.Keep s u ∧
    u.mem = SearchSlots.step s.mem (s.sp) (j+1) ∧
    second u = second s ∧ row u = row s := by
  obtain ⟨_,k,m,q,r⟩ := h.toVisit.effect
  obtain ⟨pc,keep,mem,key,idx⟩ := Block.advance_effect (visited s) h.start.aligned h.start.rights.1 h.start.rights.2
  have stored : (advanced s).mem = SearchSlots.step s.mem (s.sp) (j+1) := by
    have val : Block.index (visited s) = BitVec.ofNat 64 j := by
      rw [← h.current,BitVec.ofNat_toNat]
      simp only [Block.index,Block.addr,m,k.1,BitVec.setWidth_eq]
    rw [advanced,mem,Block.addr,val,k.1,m,SearchSlots.step,BitVec.ofNat_add]
    rfl
  refine ⟨?_,k.trans keep,stored,key.trans q,idx.trans r⟩
  · rw [advanced,pc,h.start.pc,BitVec.add_assoc]
    rfl

theorem Miss.paired (h : Miss c keys key j s) (g : Miss c keys key j t)
    (stack : s.sp = t.sp) (same : entry s j = entry t j)
    (lhs : pointer s j = pointer t j) (rhs : second s = second t) :
    ∃ log, Path c s log (advanced s) ∧ Path c t log (advanced t) ∧ log.length = 33 := by
  obtain ⟨log,l,r,n⟩ := h.toVisit.paired g.toVisit stack same lhs rhs
  have sp := h.toVisit.effect.2.1.1.trans (stack.trans g.toVisit.effect.2.1.1.symm)
  obtain ⟨suffix,u,v,m⟩ := h.start.paired g.start sp trivial (h.effect.1.trans g.effect.1.symm)
  exact ⟨_,l.append u,r.append v,by rw [List.length_append,n,m]; rfl⟩

#print axioms Miss.start
#print axioms Miss.effect
#print axioms Miss.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Search
