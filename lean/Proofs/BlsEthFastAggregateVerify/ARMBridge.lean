import Proofs.BlsEthFastAggregateVerify.ARMAtCore
import Proofs.BlsFastAggregateVerify.ARMSite
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsEthFastAggregateVerify.ARM64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)

variable {l : Layout} {msg : Input l.child.hash l.msg} {a s t : State} {base : Address} {k : Stack}

open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsHashToG2Point.ARM64.Stages (retained_write_all)
open Crypto.BlsEthFastAggregateVerify.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.child.hash DST} {b : State}

attribute [local irreducible] start checked screen


attribute [local irreducible] launch
open Crypto.BlsXmd.ARM64 (Context)
open Crypto.BlsHashToG2Point.ARM64 (Grant)
open Crypto.BlsCoreVerify (wire)
variable {top : Address} {ctx : Context} {g : Grant l.child.hash ctx top}

theorem Entry.worker_setup (p : Entry l msg dst base a) (fit : l.verifies)
    (u : BlsFastVerify.ARM64.Stages.SiteForAggregate l.child msg dst (coreBase base) g (launch a)) :
    BlsFastVerify.ARM64.Stages.Setup l.child msg dst (coreBase base) g (launch a) := by
  obtain ⟨room,content⟩ := p.worker fit
  apply u.setup

  have aligned : (launch a).sp &&& 15#64 = 0#64 := by
    rw [(p.step fit).stack,p.screen_stack]
    exact p.frame
  exact ⟨room,content,p.child_regs fit,by rw [Arm64.State.spAligned,aligned];decide,
    BlsFpToBytes.ARM64.stack_aligned_sub _ _ aligned (by decide),
    u.save,u.read,u.output,u.image⟩

theorem Entry.worker_same (p : Entry l msg dst base a) (q : Entry l msg dst base b)
    (fit : l.verifies) (sp : a.sp = b.sp)
    (key : l.keys.keys (memory a) = l.keys.keys (memory b))
    (sig : wire (l.child.core (stack a)) (memory a) = wire (l.child.core (stack b)) (memory b)) :
    BlsFastVerify.ARM64.Stages.Same l.child (launch a) (launch b) := by
  have r := p.inputs
  have t := q.inputs
  have i := p.sent fit
  have j := q.sent fit
  have eq : stack a = stack b := by rw [stack,stack,sp]
  refine ⟨?_,(p.step fit).link.trans (q.step fit).link.symm,(i.keys_eq r).trans (key.trans (j.keys_eq t).symm),
    (i.wire_eq r).trans (sig.trans (j.wire_eq t).symm)⟩
  rw [(p.step fit).stack,(q.step fit).stack,p.screen_stack,q.screen_stack,eq]

#print axioms Entry.worker_setup
#print axioms Entry.worker_same

end Crypto.BlsEthFastAggregateVerify.ARM64.Stages
