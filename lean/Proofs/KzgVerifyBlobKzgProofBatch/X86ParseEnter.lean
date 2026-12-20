import Proofs.KzgVerifyBlobKzgProofBatch.X86ParseSite

set_option autoImplicit false
set_option maxRecDepth 38000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Parse
open X86
open Crypto.Baseline (Region Authority)
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)


structure Frame (r : BlobRow) (pointer : BitVec 64) : Prop where
  room : 200 ≤ pointer.toNat
  away : (⟨pointer - 200#64,200⟩ : Region).Disjoint r.scratch
  inputAway : (⟨pointer - 200#64,200⟩ : Region).Disjoint r.input

variable {r : BlobRow} {p : Placement} {base : BitVec 64}
open Crypto.X86_64.Linked (LinkedReplay CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.Kzg.CellChallenge.X86_64 (Ready)
open Crypto.ChaCha20.X86_64 (execute)
open PointArgs (sp)

structure Start (r : BlobRow) (p : Placement) (base : BitVec 64) (adx : Bool)
    (auth : Authority) (s : Cpu) : Prop where
  placed : p ∈ Calls.profiles adx
  pc : s.rip = base + 252#64
  image : loaded (Calls.bytes adx p) base s
  code : CodeAuthority (Calls.bytes adx p) base auth
  live : s.ms = none
  ready : Ready auth s ops
  can : canonical (Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch.target p call base) = true
  push : PermittedAccesses auth (execute ops s) (Calls.call p call) (Calls.callPush s)
  idx : index s = BitVec.ofNat 64 r.index
  input : s.regs.get .rbp = r.input.base
  work : s.regs.get .r14 = r.poly.base
  frame : Frame r (sp s - 8#64)
  linkValid : (⟨sp s - 8#64,8⟩ : Region).Valid
  linkAway : (⟨sp s - 8#64,8⟩ : Region).Disjoint r.input

variable {s t : Cpu} {auth right : Authority} {adx : Bool}

theorem Start.enter (h : Start r p base adx auth s) :
    let u := launch p base s
    LinkedReplay (Block.family (Calls.bytes adx p) base) auth s (fullLog p s) u ∧
    Entry r base u ∧ sp u = sp s - 8#64 ∧
    u.mem = s.mem.writeSize .q (sp s - 8#64) (base + 279#64) := by
  obtain ⟨path,pos,stack,arg,count,out,mem,live⟩ :=
    run adx base s auth h.placed h.pc h.image h.code h.live h.ready h.can h.push
  rw [h.idx,h.input,BitVec.add_comm,r.source_base] at arg
  have f : Frame r (sp (launch p base s)) := stack.symm ▸ h.frame
  refine ⟨path,⟨pos,?_,arg,count,out.trans h.work,f.room,f.away,f.inputAway,live⟩,stack,mem⟩
  change (launch p base s).mem.readSize .q (sp (launch p base s)) = _
  rw [mem,stack,Crypto.X86_64.read64_write64]

theorem Start.trace (h : Start r p base adx auth s) (k : Start r p base adx right t)
    (stack : sp s = sp t) : fullLog p s = fullLog p t := by
  have pc := h.pc.trans k.pc.symm
  unfold fullLog
  rw [same_trace _ _ h.live k.live pc stack,pc]
  unfold Calls.callPush
  rw [show s.regs.get .rsp = t.regs.get .rsp from stack]

#print axioms Start.enter
#print axioms Start.trace
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Parse
