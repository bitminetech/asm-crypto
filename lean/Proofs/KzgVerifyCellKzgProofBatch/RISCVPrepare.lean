import Proofs.KzgVerifyCellKzgProofBatch.RISCVCompare
import Proofs.KzgVerifyCellKzgProofBatch.RISCVPayload
import Proofs.KzgBatchImages.RISCVIndexFlow

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance

open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.Kzg.BatchImages.RISCV64
open BatchImages.IndexCheck (data count)
open CountChecks (Frame)
open Crypto.Kzg.BatchResult (required)

structure Prepared (l : Layout) (v : Input) (s t : CPU) : Prop where
  accepted : (BatchImages.IndexCheck.Request.cell v).Accepted
  pc : t.pc = s.pc + 118#64
  mem : t.mem = stackMemory s
  sp : t.reg 2 = (stack s).body
  settings : t.reg 9 = l.settings
  keys : t.reg 18 = (l.commitments.payload 48 v.commitments.size).base
  indices : t.reg 19 = data l.indices (.cell v)
  cells : t.reg 20 = (l.cells.payload 2048 v.cells.size).base
  proofs : t.reg 21 = (l.proofs.payload 48 v.proofs.size).base
  work : t.reg 22 = l.work + 8
  result : t.reg 23 = l.result
  n : t.reg 24 = listCount s
  arg : t.reg 10 = data l.indices (.cell v)
  length : t.reg 11 = (count l.indices).base

def beforeCall (s : CPU) := execute Payload.ops (compared s).1

attribute [local irreducible] compared

theorem Entry.prepare {l : Layout} {v : Input} {s : CPU} (h : Entry l v s)
    (space : required v.commitments.size ≤ v.capacity) (same : Counts.Matches v) :
    Prepared l v s (beforeCall s) := by
  obtain ⟨pc,fr,_⟩ := h.compare space
  rw [if_pos same] at pc
  unfold beforeCall
  generalize (compared s).1 = u at pc fr ⊢
  unfold CountChecks.frame expected at fr
  rw [Frame.mk.injEq] at fr
  obtain ⟨mem,sp,ptr,n,settings,keys,work,result⟩ := fr
  have indices : u.reg 19 = l.indices.area.base := congrFun ptr .indices
  have cells : u.reg 20 = l.cells.area.base := congrFun ptr .cells
  have proofs : u.reg 21 = l.proofs.area.base := congrFun ptr .proofs
  have effect := Payload.effect u
  dsimp only at effect
  rw [pc,BitVec.add_assoc,mem,sp,settings,keys,indices,cells,proofs,work,result,n] at effect
  obtain ⟨pos,m,stk,setup,k,i,c,p,w,out,len,arg,size⟩ := effect
  have index := i.trans h.contents.data.pointers.1
  exact ⟨⟨space,same⟩,pos,m,stk,setup,k.trans (h.contents.commitments.address 48),
    index,c.trans h.contents.data.pointers.2,p.trans (h.contents.proofs.address 48),
    w,out,len,arg.trans index,size⟩

#print axioms Entry.prepare
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance
