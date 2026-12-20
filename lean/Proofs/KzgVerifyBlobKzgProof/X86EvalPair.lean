import Proofs.KzgVerifyBlobKzgProof.X86EvalInvoke

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.Kzg.VerifyBlobKzgProof.X86_64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsXmd.X86_64 (rd)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

variable {v : Input} {l : Layout} {a s t : Cpu} {base : Val} {k : Stack}

open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.KzgVerifyBlobKzgProof.Image

variable {b : Cpu} {fast : Bool} {auth right : Authority}


open Wrapper.Follow
variable {c : Calculation}
open Crypto.Kzg.Evaluate.X86_64 (blobContext BlobEvalSite BlobRun layoutAt request)
variable {child other : Authority}

variable (p : Entry l v base fast auth a) (h : CalcLaunch l v base fast a s .evaluate) (site : BlobEvalSite (target .evaluate fast base) s fast child) (aligned : (stack a).sp.toNat % 16 = 8)

theorem CalcLaunch.evalPoint (h : CalcLaunch l v base fast a s .evaluate) :
    (request s).atZ (memory s) = challenge v := by
  rw [h.evalRequest]
  exact (h.z rfl).value

include p h site aligned in
theorem eval_pair (q : Entry l v base fast right b) (g : CalcLaunch l v base fast b t .evaluate)
    (alt : BlobEvalSite (target .evaluate fast base) t fast other) (otherAligned : (stack b).sp.toNat % 16 = 8) (same : Same a b) :
    ∃ x y events, BlobRun (blobContext (target .evaluate fast base) s fast child) x events ∧ BlobRun (blobContext (target .evaluate fast base) t fast other) y events ∧
      events.length ≤ evalLimit fast := by
  have sp : (stack a).child = (stack b).child := by
    simp only [stack,Stack.child,Stack.body,same.sp]
  have reg := h.sp.trans (sp.trans g.sp.symm)
  have frame : layoutAt s = layoutAt t := by rw [layoutAt,layoutAt,reg]
  have req := h.evalRequest.trans g.evalRequest.symm
  exact (eval_resources p h site aligned).eval_pair (eval_resources q g alt otherAligned)
    ⟨h.pc.trans g.pc.symm,frame,req,rfl⟩ (h.evalPoint.trans g.evalPoint.symm)

#print axioms CalcLaunch.evalPoint
#print axioms eval_pair

end Crypto.Kzg.VerifyBlobKzgProof.X86_64.Stages
