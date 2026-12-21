import Proofs.KzgVerifyCellKzgProofBatch.ARMCompare
import Proofs.KzgVerifyCellKzgProofBatch.ARMPayload
import Proofs.KzgBatchImages.ARMIndexFlow

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (frameMem)
open Crypto.Kzg.BatchImages.ARM64
open BatchImages.IndexCheck (data count)
open CountChecks (Frame)
open Crypto.Kzg.BatchResult (required)

structure Prepared (l : Layout) (v : Input) (s t : State) : Prop where
  accepted : (BatchImages.IndexCheck.Request.cell v).Accepted
  pc : t.pc = s.pc + 164#64
  mem : t.mem = frameMem s 96
  sp : t.sp = (stack s).body
  live : t.status = s.status
  settings : t.readReg64 .x19 = l.settings
  keys : t.readReg64 .x20 = (l.commitments.payload 48 v.commitments.size).base
  indices : t.readReg64 .x21 = data l.indices (.cell v)
  cells : t.readReg64 .x22 = (l.cells.payload 2048 v.cells.size).base
  proofs : t.readReg64 .x23 = (l.proofs.payload 48 v.proofs.size).base
  work : t.readReg64 .x24 = l.work + 8
  result : t.readReg64 .x25 = l.result
  n : t.readReg64 .x26 = listCount s
  arg : t.readReg64 .x0 = data l.indices (.cell v)
  length : t.readReg64 .x1 = (count l.indices).base

def beforeCall (s : State) := runDecoded Payload.ops (compared s).1

attribute [local irreducible] compared

theorem Entry.prepare {l : Layout} {v : Input} {s : State} (h : Entry l v s)
    (space : required v.commitments.size ≤ v.capacity) (same : Counts.Matches v) :
    Prepared l v s (beforeCall s) := by
  obtain ⟨pc,fr,_⟩ := h.compare space
  rw [if_pos same] at pc
  unfold beforeCall
  generalize (compared s).1 = u at pc fr ⊢
  unfold CountChecks.frame expected at fr
  rw [Frame.mk.injEq] at fr
  obtain ⟨mem,sp,ptr,n,live,settings,keys,work,result⟩ := fr
  have indices : u.readReg64 .x21 = l.indices.area.base := congrFun ptr .indices
  have cells : u.readReg64 .x22 = l.cells.area.base := congrFun ptr .cells
  have proofs : u.readReg64 .x23 = l.proofs.area.base := congrFun ptr .proofs
  have effect := Payload.effect u
    (by rw [mem,keys]; exact BatchImages.header_read h.space.valid.commitments (h.read .commitments) 8 (by decide))
    (by rw [mem,indices]; exact BatchImages.header_read h.space.valid.indices (h.read .indices) 8 (by decide))
    (by rw [mem,cells]; exact BatchImages.header_read h.space.valid.cells (h.read .cells) 8 (by decide))
    (by rw [mem,proofs]; exact BatchImages.header_read h.space.valid.proofs (h.read .proofs) 8 (by decide))
  dsimp only at effect
  rw [pc,BitVec.add_assoc,mem,sp,live,settings,keys,indices,cells,proofs,work,result,n] at effect
  obtain ⟨pos,m,stk,status,setup,k,i,c,p,w,out,len,arg,size⟩ := effect
  have index := i.trans h.contents.data.pointers.1
  exact ⟨⟨space,same⟩,pos,m,stk,status,setup,k.trans (h.contents.commitments.address 48),
    index,c.trans h.contents.data.pointers.2,p.trans (h.contents.proofs.address 48),
    w,out,len,arg.trans index,size⟩

#print axioms Entry.prepare
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance
