import Proofs.KzgVerifyCellKzgProofBatch.X86Compare
import Proofs.KzgVerifyCellKzgProofBatch.X86Payload
import Proofs.KzgBatchImages.X86IndexFlow

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (byteView_read64)
open Crypto.Kzg.BatchImages.X86_64
open BatchImages.IndexCheck (data count)
open CountChecks (Frame)
open Crypto.Kzg.BatchResult (required)

structure Prepared (l : Layout) (v : Input) (s t : Cpu) : Prop where
  accepted : (BatchImages.IndexCheck.Request.cell v).Accepted
  pc : t.rip = s.rip + 139#64
  mem : t.mem = stackMemory .cell s
  sp : t.regs.get .rsp = (stack s).body
  live : t.ms = none
  df : t.flags.df = s.flags.df
  settings : t.regs.get .rbx = l.settings
  keys : t.regs.get .rbp = (l.commitments.payload 48 v.commitments.size).base
  indices : t.regs.get .r12 = data l.indices (.cell v)
  cells : t.regs.get .r13 = (l.cells.payload 2048 v.cells.size).base
  proofs : t.regs.get .r14 = (l.proofs.payload 48 v.proofs.size).base
  work : t.regs.get .r15 = l.work + 8
  arg : t.regs.get .rdi = data l.indices (.cell v)
  length : t.regs.get .rsi = (stack s).body + 112

def beforeCall (s : Cpu) := execute Payload.ops (compared s).1

attribute [local irreducible] compared

theorem Entry.prepare {l : Layout} {v : Input} {s : Cpu} (h : Entry l v s)
    (space : required v.commitments.size ≤ v.capacity) (same : Counts.Matches v)
    (target : canonical (s.rip + 2352#64) = true) :
    Prepared l v s (beforeCall s) := by
  obtain ⟨pc,fr,_⟩ := h.compare space target
  rw [if_pos same] at pc
  unfold beforeCall
  generalize (compared s).1 = u at pc fr ⊢
  unfold CountChecks.frame expected at fr
  rw [Frame.mk.injEq] at fr
  obtain ⟨mem,sp,ptr,n,live,df,settings,keys,work⟩ := fr
  have indices : u.regs.get .r12 = l.indices.area.base := congrFun ptr .indices
  have cells : u.regs.get .r13 = l.cells.area.base := congrFun ptr .cells
  have proofs : u.regs.get .r14 = l.proofs.area.base := congrFun ptr .proofs
  have effect := Payload.effect u (live.trans h.live)
  dsimp only at effect
  rw [pc,BitVec.add_assoc,mem,sp,df,settings,keys,indices,cells,proofs,work] at effect
  obtain ⟨pos,m,stk,ok,dir,setup,k,i,c,p,w,arg,size⟩ := effect
  rw [byteView_read64] at k i c p
  have index := i.trans h.contents.data.pointers.1
  exact ⟨⟨space,same⟩,pos,m,stk,ok,dir,setup,k.trans (h.contents.commitments.address 48),
    index,c.trans h.contents.data.pointers.2,p.trans (h.contents.proofs.address 48),
    w,arg.trans index,size⟩

#print axioms Entry.prepare
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance
