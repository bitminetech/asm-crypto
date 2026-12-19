import Proofs.BlsFastVerify.ARMSend

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3800000

namespace Crypto.BlsFastVerify.ARM64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open EthLib.Cryptography.Bls.Signatures (DST)
open Arm64 (State)

variable {l : Layout} {msg : Input l.hash l.msg} {dst : Input l.hash DST}
  {a b s t u w : State} {base : Address} {k : Stack}
open Crypto.BlsCoreVerify.ARM64.Stages (Fixed)
open Crypto.ARM64.Linked (LinkedExecution)
variable {fast : Bool}

theorem close_pair (p : Entry l msg dst base a) (q : Entry l msg dst base b)
    (h : Finished l msg base a s) (j : Finished l msg base b t)
    (fixed : Fixed fast a s) (other : Fixed fast b t)
    (link : a.readReg64 .lr = b.readReg64 .lr)
    (same : a.sp = b.sp) :
    ∃ e, List.length e = 8 ∧
      LinkedExecution (imageAt base) s e (returned s) ∧ LinkedExecution (imageAt base) t e (returned t) ∧
      Outcome l fast a (returned s) ∧ Outcome l fast b (returned t) := by
  have x := h.restore p fixed
  have y := j.restore q other
  have i := h.toProgress.effect p
  have k := j.toProgress.effect q
  have eq : s.sp = t.sp := by
    rw [h.active.stack,j.active.stack]
    simp only [stack,Stack.body,same]
  have left := Wrapper.release x h.pc (p.image _ i)
  have right := Wrapper.release y j.pc (q.image _ k)
  rw [h.pc.trans j.pc.symm,eq,link] at left
  exact ⟨_,rfl,left,right,h.outcome p x,j.outcome q y⟩

#print axioms close_pair

end Crypto.BlsFastVerify.ARM64.Stages
