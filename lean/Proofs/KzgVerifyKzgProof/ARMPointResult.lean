import Proofs.BlsHashToG2Point.ARMRetain
import Proofs.KzgVerifyKzgProof.ARMPoint
import Proofs.KzgVerifyKzgProof.ARMBack

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.VerifyKzgProof.ARM64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)

variable {v : Input} {l : Layout} {a s t : State} {base : Address} {k : Stack}

open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsHashToG2Point.ARM64.Stages (retained_write_all)
open Crypto.KzgVerifyKzgProof.Image

variable {b : State}

open Crypto.BlsHashToG2Point.ARM64 (returned)
variable {fast : Bool}

variable {c : Phase}

open Wrapper (callPC returnPC delta entered)


open Crypto.BlsCoreVerifyPoint (Child)
open Crypto.HMACSHA256 (stackRegion)

theorem Launched.point_resume (p : Entry l v base a)
    (h : Launched l v base fast a s c) (q : c.point)
    {e} (run : LinkedExecution (KzgValidateG1.ARM64.imageAt (base + BitVec.ofInt 64 (delta c))) s e t)
    (r : KzgValidateG1.ARM64.SerialResult s t) :
    Resumed l v base fast a t c := by
  have frame : Child (stack a) 2736 (l.worker.slot c.slot) (memory s) (memory t) := by
    rw [← h.point_output q]
    refine ⟨by change 2736 ≤ 3952;decide,Crypto.BlsHashToG2Point.ARM64.Stages.linked_retained run,?_⟩
    intro x st out
    rw [← h.point_stack] at st
    exact r.frame x st (.inr out)
  have abi : Restored s t := by
    have f := KzgValidateG1.ARM64.path_platform run
    exact ⟨r.returned,r.sp,r.live,r.saved,f.regs 18#5 (by decide),BlsXmd.ARM64.vector_registers f.vectors,
      fun _ => f.vectors,f.fpsr,f.threadPointer⟩
  refine h.resume p abi frame (Phase.point_result q ?_)
  rw [← h.point_bytes p q]
  refine ⟨r.status,?_⟩
  have dest := h.point_output q
  rw [VerifyImpl.Layout.at_slot] at dest
  have addr := congrArg Region.base dest
  change s.readReg64 .x1 = l.worker.ptr c.slot at addr
  rw [← addr]
  exact r.point

theorem Launched.point_public (p : Entry l v base a) (q : Entry l v base b)
    (h : Launched l v base fast a s c) (g : Launched l v base fast b t c)
    (which : c.point) (same : Same a b) : BlsKeyValidatePoint.ARM64.SamePublic s t := by
  have inp := congrArg Region.base ((h.point_input which).trans (g.point_input which).symm)
  have out := congrArg Region.base ((h.point_output which).trans (g.point_output which).symm)
  refine ⟨?_,inp,out,h.link.trans g.link.symm,(h.point_bytes p which).trans (g.point_bytes q which).symm⟩
  rw [h.sp,g.sp]
  simp only [stack,Stack.child,Stack.body,same.sp]

#print axioms Launched.point_resume
#print axioms Launched.point_public

end Crypto.Kzg.VerifyKzgProof.ARM64.Stages
