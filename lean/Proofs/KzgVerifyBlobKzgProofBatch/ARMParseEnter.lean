import Proofs.KzgVerifyBlobKzgProofBatch.ARMParseSite

set_option autoImplicit false
set_option maxRecDepth 38000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Parse
open Arm64 (State)
open Crypto.Baseline (Region Authority)
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)


structure Frame (r : BlobRow) (pointer : BitVec 64) : Prop where
  room : 224 ≤ pointer.toNat
  away : (⟨pointer - 224#64,224⟩ : Region).Disjoint r.scratch
  inputAway : (⟨pointer - 224#64,224⟩ : Region).Disjoint r.input

variable {r : BlobRow} {p : Placement} {base : BitVec 64}
open Crypto.ARM64.Linked (LinkedExecution)

structure Start (r : BlobRow) (p : Placement) (base : BitVec 64) (s : State) : Prop where
  placed : p ∈ arm64ShaCalls
  pc : s.pc = base + 252#64
  image : (Calls.program p base).CodeLoaded s.mem
  live : s.status = .Running
  idx : s.readReg64 .x26 = BitVec.ofNat 64 r.index
  input : s.readReg64 .x20 = r.input.base
  work : s.readReg64 .x23 = r.poly.base
  frame : Frame r s.sp

variable {s t : State}

theorem Start.enter (h : Start r p base s) :
    let u := launch p base s
    LinkedExecution (fun _ : Unit => Calls.program p base) s (log p base s) u ∧
    Entry r base u ∧ u.sp = s.sp ∧ u.mem = s.mem := by
  obtain ⟨path,pos,ret,arg,count,out,sp,mem,live⟩ := run base s h.placed h.pc h.image h.live
  rw [h.idx,h.input,r.source_base] at arg
  have f : Frame r (launch p base s).sp := sp.symm ▸ h.frame
  exact ⟨path,⟨pos,ret,arg,count,out.trans h.work,f.room,f.away,f.inputAway,live⟩,sp,mem⟩

theorem Start.trace (h : Start r p base s) (k : Start r p base t) (stack : s.sp = t.sp) :
    log p base s = log p base t := by
  unfold log
  rw [same_trace s t (h.pc.trans k.pc.symm) stack,stack]

#print axioms Start.enter
#print axioms Start.trace
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Parse
