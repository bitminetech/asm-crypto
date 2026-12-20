import Proofs.KzgVerifyBlobKzgProofBatch.ARMPointSite

set_option autoImplicit false
set_option maxRecDepth 56000
set_option maxHeartbeats 4600000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validate
open Crypto.Baseline (Address Region Authority)
open PointArgs
open Crypto.Kzg.VerifyBlobKzgProof.ARM64 (PointSite)
open Arm64 (State)
open Crypto.BlsG1Uncompress.ARM64 (input inputBytes)

open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
variable {r : PointRow} {base : Address} {p : Placement}
open Crypto.ARM64.Linked (LinkedExecution)

structure Start (r : PointRow) (p : Placement) (base : Address) (s : State) : Prop where
  placed : p ∈ arm64ShaCalls
  pc : s.pc = base + BitVec.ofNat 64 (offset r.proof)
  image : (Calls.program p base).CodeLoaded s.mem
  live : s.status = .Running
  read : Readable r.proof s
  index : s.readReg64 .x26 = BitVec.ofNat 64 r.index
  input : s.readReg64 (src r.proof) = r.input.base
  array : s.mem.read64 (s.sp + slot r.proof) = r.array.base
  frame : Frame r s.sp

variable {s t : State}

theorem Start.enter (h : Start r p base s) :
    let u := launch r.proof p base s
    LinkedExecution (fun _ : Unit => Calls.program p base) s (log r.proof p base s) u ∧
    Entry r base u ∧ u.sp = s.sp ∧ u.mem = s.mem := by
  obtain ⟨path,pos,ret,inp,out,sp,mem,live⟩ := run r.proof base s h.placed h.pc h.image h.live h.read
  rw [h.index,h.input,r.source_base] at inp
  rw [h.index,h.array,r.output_base] at out
  exact ⟨path,⟨pos,ret,inp,out,sp.symm ▸ h.frame,live⟩,sp,mem⟩

theorem Start.trace (h : Start r p base s) (k : Start r p base t) (sp : s.sp = t.sp) :
    log r.proof p base s = log r.proof p base t := by
  unfold log
  rw [same_trace _ _ _ h.read k.read (h.pc.trans k.pc.symm) sp,sp]

#print axioms Start.enter
#print axioms Start.trace
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validate
