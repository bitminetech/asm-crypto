import Proofs.KzgVerifyBlobKzgProof.ARMEvalInvoke

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.Kzg.VerifyBlobKzgProof.ARM64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)

variable {v : Input} {l : Layout} {a s t : State} {base : Address} {k : Stack}

open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.KzgVerifyBlobKzgProof.Image

variable {b : State}

open Crypto.BlsHashToG2Point.ARM64 (returned)
variable {fast : Bool}


open Wrapper.Follow
variable {c : Calculation}
open Crypto.Kzg.Evaluate.ARM64 (blobContext BlobEvalSite BlobRun layoutAt request)


variable (p : Entry l v base a) (h : CalcLaunch l v base fast a s .evaluate) (site : BlobEvalSite (base + BitVec.ofInt 64 (delta .evaluate)) s) (aligned : (stack a).sp.toNat % 16 = 0)

theorem CalcLaunch.evalPoint (h : CalcLaunch l v base fast a s .evaluate) :
    (request s).atZ (memory s) = challenge v := by
  rw [h.evalRequest]
  exact (h.z rfl).value

theorem eval_pair (q : Entry l v base b) (g : CalcLaunch l v base fast b t .evaluate)
    (alt : BlobEvalSite (base + BitVec.ofInt 64 (delta .evaluate)) t) (otherAligned : (stack b).sp.toNat % 16 = 0) (same : Same a b) :
    ∃ x y events, BlobRun (evalCall p h site aligned) x events ∧ BlobRun (evalCall q g alt otherAligned) y events ∧
      events.length ≤ evalLimit := by
  have sp : (stack a).child = (stack b).child := by
    simp only [stack,Stack.child,Stack.body,same.sp]
  have reg := h.sp.trans (sp.trans g.sp.symm)
  have frame : layoutAt s = layoutAt t := by rw [layoutAt,layoutAt,reg]
  have req := h.evalRequest.trans g.evalRequest.symm
  exact Crypto.Kzg.Evaluate.ARM64.eval_pair (evalCall p h site aligned) (evalCall q g alt otherAligned)
    ⟨⟨h.pc.trans g.pc.symm,frame,req⟩,h.link.trans g.link.symm,h.evalPoint.trans g.evalPoint.symm⟩

#print axioms CalcLaunch.evalPoint
#print axioms eval_pair

end Crypto.Kzg.VerifyBlobKzgProof.ARM64.Stages
