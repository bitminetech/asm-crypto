import Proofs.KzgVerifyCellKzgProofBatch.SearchSlots
import Proofs.KzgVerifyCellKzgProofBatch.X86SearchVisit

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 3600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Search

open Blocks (Context Installed)
open EthLib.Cryptography.Kzg (KZGCommitment)
open X86
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.X86_64 (byteView)
open Block (out cursor row slot)

open Crypto.X86_64 (byteView_write64 byteView_read64)

def advanced (s : Cpu) := out .advance (visited s)

structure Miss (c : Context) (keys : Array KZGCommitment) (key : KZGCommitment)
    (j : Nat) (s : Cpu) : Prop extends Visit c keys key j s where
  ne : j ≠ Lookup.position keys key
  grant : Block.Grants c .advance (visited s)
  back : canonical (c.base + 368#64) = true

variable {c : Context} {s t : Cpu} {keys : Array KZGCommitment} {key : KZGCommitment} {j : Nat}

theorem Miss.start (h : Miss c keys key j s) : Block.At c .advance (visited s) := by
  obtain ⟨pc,k,m,_⟩ := h.toVisit.effect
  rw [if_neg h.ne] at pc
  exact ⟨pc,Blocks.sameImage h.image m,k.2.2.2.2.2.2.2.trans h.live,h.grant⟩

theorem Miss.effect (h : Miss c keys key j s) :
    let u := advanced s
    u.rip = c.base + BitVec.ofNat 64 (Block.offset .test) ∧ Arrays.Keep s u ∧
    (byteView u.mem) = SearchSlots.step (byteView s.mem) (s.regs.get .rsp) (j+1) ∧
    second u = second s ∧ row u = row s := by
  obtain ⟨_,k,m,q,r⟩ := h.toVisit.effect
  have dest : canonical ((visited s).rip + (-139#64)) = true := by
    rw [h.start.pc,BitVec.add_assoc]
    exact h.back
  obtain ⟨pc,keep,mem,key⟩ := Block.advance_effect (visited s) h.start.live dest
  have stored : (byteView (advanced s).mem) = SearchSlots.step (byteView s.mem) (s.regs.get .rsp) (j+1) := by
    have val : Block.index (visited s) = BitVec.ofNat 64 j := by
      rw [← h.current,BitVec.ofNat_toNat]
      simp only [Block.index,Block.addr,m,k.1,BitVec.setWidth_eq]
    rw [advanced,mem,byteView_write64,Block.addr,val,k.1,m,SearchSlots.step,BitVec.ofNat_add]
    rfl
  refine ⟨?_,k.trans keep,stored,key.trans q,?_⟩
  · rw [advanced,pc,h.start.pc,BitVec.add_assoc]
    rfl
  · have sp : (advanced s).regs.get .rsp = s.regs.get .rsp := keep.1.trans k.1
    rw [row,row,byteView_read64,byteView_read64,stored,sp]
    exact SearchSlots.preserved _ _ _ 104#64 (by decide)

theorem Miss.paired (h : Miss c keys key j s) (g : Miss c keys key j t)
    (stack : s.regs.get .rsp = t.regs.get .rsp) (same : entry s j = entry t j)
    (lhs : pointer s j = pointer t j) (rhs : second s = second t) :
    ∃ log, Path c s log (advanced s) ∧ Path c t log (advanced t) ∧ log.length = 42 := by
  obtain ⟨log,l,r,n⟩ := h.toVisit.paired g.toVisit stack same lhs rhs
  have sp := h.toVisit.effect.2.1.1.trans (stack.trans g.toVisit.effect.2.1.1.symm)
  obtain ⟨suffix,u,v,m⟩ := h.start.paired g.start sp trivial
  exact ⟨_,l.append u,r.append v,by rw [List.length_append,n,m]; rfl⟩

#print axioms Miss.start
#print axioms Miss.effect
#print axioms Miss.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Search
