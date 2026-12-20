import Proofs.KzgVerifyBlobKzgProof.X86Point
import Proofs.KzgVerifyBlobKzgProof.X86Back

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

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

variable {c : Phase}

open Wrapper (callPC returnPC delta target call callPush)


open Crypto.BlsCoreVerifyPoint (Child)
open Crypto.HMACSHA256 (stackRegion)

open Crypto.BlsHashToG2Point.X86_64.Stages (byte_retained)

theorem Launched.point_resume (p : Entry l v base fast auth a)
    (h : Launched l v base fast a s c) (q : c.point)
    (r : KzgValidateG1.X86_64.Result s t) :
    Resumed l v base a t c := by
  have frame : Child (stack a) 2568 (l.worker.slot c.slot) (memory s) (memory t) := by
    rw [← h.point_output q]
    refine ⟨by change 2568 ≤ 3752;decide,byte_retained _ _,?_⟩
    intro x st out
    rw [← h.point_stack] at st
    change some (none,t.mem.read x) = some (none,s.mem.read x)
    rw [r.frame x st (.inr out)]
  have abi : Restored s t := by
    exact ⟨r.abi.returnPC,r.abi.stack,r.abi.live,r.abi.saved⟩
  refine h.resume p abi frame (Phase.point_result q ?_)
  rw [← h.point_bytes p q]
  refine ⟨r.status,?_⟩
  have dest := h.point_output q
  rw [VerifyImpl.Layout.at_slot] at dest
  have addr := congrArg Region.base dest
  change s.regs.get .rsi = l.worker.ptr c.slot at addr
  rw [← addr]
  exact r.success

theorem Launched.point_public (p : Entry l v base fast auth a) (q : Entry l v base fast right b)
    (h : Launched l v base fast a s c) (g : Launched l v base fast b t c)
    (which : c.point) (same : Same a b) : BlsKeyValidatePoint.X86_64.SamePublic s t := by
  have inp := congrArg Region.base ((h.point_input which).trans (g.point_input which).symm)
  have out := congrArg Region.base ((h.point_output which).trans (g.point_output which).symm)
  refine ⟨?_,inp,out,h.link.trans g.link.symm,(h.point_bytes p which).trans (g.point_bytes q which).symm⟩
  rw [h.sp,g.sp]
  simp only [stack,Stack.child,Stack.body,same.sp]

#print axioms Launched.point_resume
#print axioms Launched.point_public

end Crypto.Kzg.VerifyBlobKzgProof.X86_64.Stages
