import Proofs.KzgVerifyBlobKzgProof.RISCVEvalInvoke

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.Kzg.VerifyBlobKzgProof.RISCV64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

variable {v : Input} {l : Layout} {a s t : CPU} {base : Addr} {k : Stack}

open Crypto.RISCV64 (Access)
open Crypto.Poly1305.RISCV64 (CodeGrants reservedStack savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.KzgVerifyBlobKzgProof.Image

variable {b : CPU}


open Wrapper.Follow
variable {c : Calculation}
open Crypto.Kzg.Evaluate.RISCV64 (blobContext BlobEvalSite BlobRun layoutAt request)
open Crypto.RISCV64.SailPort (Machine)
variable {machine second : Machine}

variable (p : Entry l v base a) (h : CalcLaunch l v base a s .evaluate) (site : BlobEvalSite (base + BitVec.ofInt 64 (delta .evaluate)) s machine) (aligned : (stack a).sp.toNat % 16 = 0)

theorem CalcLaunch.evalPoint (h : CalcLaunch l v base a s .evaluate) :
    (request s).atZ (memory s) = challenge v := by
  rw [h.evalRequest]
  exact (h.z rfl).value

open Crypto.Kzg.BatchInverse (residue)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.BlsFp6Mul.RISCV64 (restricted_read64 view_mem)
theorem eval_view_point :
    (evalCall p h site aligned).ctx.point = challenge v := by
  have eq := h.evalPoint
  change (request s).atZ (blobContext (base + BitVec.ofInt 64 (delta .evaluate)) s).entry.mem = _
  simpa only [Evaluate.Request.atZ,residue,readLimbs,blobContext,Crypto.Kzg.Evaluate.RISCV64.restrictedCPU,
    view_mem,restricted_read64,memory] using eq

theorem eval_pair (q : Entry l v base b) (g : CalcLaunch l v base b t .evaluate)
    (alt : BlobEvalSite (base + BitVec.ofInt 64 (delta .evaluate)) t second) (otherAligned : (stack b).sp.toNat % 16 = 0) (same : Same a b) :
    ∃ x y events, BlobRun (evalCall p h site aligned) x events ∧ BlobRun (evalCall q g alt otherAligned) y events ∧
      events.length ≤ evalLimit := by
  have sp : (stack a).child = (stack b).child := by
    simp only [stack,Stack.child,Stack.body,same.sp]
  have reg := h.sp.trans (sp.trans g.sp.symm)
  have frame : layoutAt s = layoutAt t := by rw [layoutAt,layoutAt,reg]
  have req := h.evalRequest.trans g.evalRequest.symm
  have point := (eval_view_point p h site aligned).trans (eval_view_point q g alt otherAligned).symm
  exact Crypto.Kzg.Evaluate.RISCV64.eval_pair (c := evalCall p h site aligned) (d := evalCall q g alt otherAligned)
    ⟨⟨h.pc.trans g.pc.symm,frame,req⟩,point⟩

#print axioms CalcLaunch.evalPoint
#print axioms eval_view_point
#print axioms eval_pair

end Crypto.Kzg.VerifyBlobKzgProof.RISCV64.Stages
