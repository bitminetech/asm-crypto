import Proofs.KzgVerifyBlobKzgProofBatch.RISCVPointSite

set_option autoImplicit false
set_option maxRecDepth 56000
set_option maxHeartbeats 4600000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validate
open Crypto.Baseline (Address Region Authority)
open PointArgs
open Crypto.Kzg.VerifyBlobKzgProof.RISCV64 (PointSite)
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsKeyValidatePoint.RISCV64 (callerInput callerOutput)
open Crypto.BlsG1Uncompress.RISCV64 (callerBytes)

open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
variable {r : PointRow} {base : Address} {p : Placement}
open Crypto.Keccak256 (CodeLoaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)

structure Start (r : PointRow) (p : Placement) (base : Address) (s : CPU) : Prop where
  placed : p ∈ riscvShaCalls
  pc : s.pc = base + BitVec.ofNat 64 (offset r.proof)
  image : CodeLoaded (Calls.readCode s) base (Calls.bytes p)
  access : CodeGrants (Calls.bytes p) base s
  index : s.reg 24 = BitVec.ofNat 64 r.index
  input : s.reg (src r.proof) = r.input.base
  array : s.reg (dst r.proof) = r.array.base
  frame : Frame r (s.reg 2)

variable {s t : CPU}

theorem Start.enter (h : Start r p base s) :
    let u := launch r.proof p base s
    Path p base s (log r.proof s) u ∧ Entry r base u ∧ u.reg 2 = s.reg 2 ∧ u.mem = s.mem := by
  obtain ⟨path,pos,ret,inp,out,sp,mem⟩ := run r.proof base s h.placed h.pc h.image h.access
  rw [h.index,h.input,r.source_base] at inp
  rw [h.index,h.array,r.output_base] at out
  exact ⟨path,⟨pos,ret,inp,out,sp.symm ▸ h.frame⟩,sp,mem⟩

theorem Start.trace (h : Start r p base s) (k : Start r p base t) :
    log r.proof s = log r.proof t := by
  have pc := h.pc.trans k.pc.symm
  unfold log
  rw [same_trace _ _ _ pc,(effect _ s).2.2.2.2.1,(effect _ t).2.2.2.2.1,pc]

#print axioms Start.enter
#print axioms Start.trace
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validate
