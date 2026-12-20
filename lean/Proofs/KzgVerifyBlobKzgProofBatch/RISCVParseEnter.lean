import Proofs.KzgVerifyBlobKzgProofBatch.RISCVParseSite

set_option autoImplicit false
set_option maxRecDepth 38000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Parse
open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Region Authority)
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)


structure Frame (r : BlobRow) (pointer : BitVec 64) : Prop where
  room : 336 ≤ pointer.toNat
  away : (⟨pointer - 336#64,336⟩ : Region).Disjoint r.scratch
  inputAway : (⟨pointer - 336#64,336⟩ : Region).Disjoint r.input

variable {r : BlobRow} {p : Placement} {base : BitVec 64}
open Crypto.Keccak256 (CodeLoaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)

structure Start (r : BlobRow) (p : Placement) (base : BitVec 64) (s : CPU) : Prop where
  placed : p ∈ riscvShaCalls
  pc : s.pc = base + 198#64
  image : CodeLoaded (Calls.readCode s) base (Calls.bytes p)
  access : CodeGrants (Calls.bytes p) base s
  idx : s.reg 24 = BitVec.ofNat 64 r.index
  input : s.reg 18 = r.input.base
  work : s.reg 21 = r.poly.base
  frame : Frame r (s.reg 2)

variable {s t : CPU}

theorem Start.enter (h : Start r p base s) :
    let u := launch p base s
    PointArgs.Path p base s (log s) u ∧ Entry r base u ∧ u.reg 2 = s.reg 2 ∧ u.mem = s.mem := by
  obtain ⟨path,pos,ret,arg,count,out,sp,mem⟩ := run base s h.placed h.pc h.image h.access
  rw [h.idx,h.input,BitVec.add_comm,r.source_base] at arg
  have f : Frame r ((launch p base s).reg 2) := sp.symm ▸ h.frame
  exact ⟨path,⟨pos,ret,arg,count,out.trans h.work,f.room,f.away,f.inputAway⟩,sp,mem⟩

theorem Start.trace (h : Start r p base s) (k : Start r p base t) : log s = log t := by
  have pc := h.pc.trans k.pc.symm
  unfold log
  rw [same_trace s t pc,(effect s).2.2.2.1,(effect t).2.2.2.1,pc]

#print axioms Start.enter
#print axioms Start.trace
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Parse
