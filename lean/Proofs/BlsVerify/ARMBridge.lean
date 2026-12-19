import Proofs.BlsVerify.ARMAtCore
import Proofs.BlsVerify.ARMSite
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsVerify.ARM64.Stages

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
open Crypto.BlsVerify.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.child.hash DST} {b : State}

attribute [local irreducible] start checked


attribute [local irreducible] launch
open Crypto.BlsXmd.ARM64 (Context)
open Crypto.BlsHashToG2Point.ARM64 (Grant)
open Crypto.BlsCoreVerify (publicKey wire key_preserved)
variable {top : Address} {ctx : Context} {g : Grant l.child.hash ctx top}

theorem Entry.worker_setup (p : Entry l msg dst base a) (fit : l.fits)
    (u : BlsCoreVerify.ARM64.Stages.SiteForVerify l.child msg dst (coreBase base) g (launch a)) :
    BlsCoreVerify.ARM64.Stages.Setup l.child msg dst (coreBase base) g (launch a) := by
  obtain ⟨room,content⟩ := p.worker fit
  apply u.setup

  have aligned : (launch a).sp &&& 15#64 = 0#64 := by
    rw [(p.step fit).stack,p.checked_stack]
    exact p.frame
  exact ⟨room,content,p.child_regs fit,u.literal,by rw [Arm64.State.spAligned,aligned];decide,
    BlsFpToBytes.ARM64.stack_aligned_sub _ _ aligned (by decide),
    u.save,u.read,u.output,u.header,u.test,u.image⟩

theorem Entry.worker_same (p : Entry l msg dst base a) (q : Entry l msg dst base b)
    (fit : l.fits) (sp : a.sp = b.sp)
    (key : publicKey l.child (memory a) = publicKey l.child (memory b))
    (sig : wire l.child (memory a) = wire l.child (memory b)) :
    BlsCoreVerify.ARM64.Stages.Same l.child (launch a) (launch b) := by
  have r := p.inputs.whole fit
  have t := q.inputs.whole fit
  have i := (p.sent fit).effect l
  have j := (q.sent fit).effect l
  have eq : stack a = stack b := by rw [stack,stack,sp]
  refine ⟨?_,(p.step fit).link.trans (q.step fit).link.symm,(key_preserved r i).trans (key.trans (key_preserved t j).symm),
    (i.wire_eq r).trans (sig.trans (j.wire_eq t).symm)⟩
  rw [(p.step fit).stack,(q.step fit).stack,p.checked_stack,q.checked_stack,eq]

#print axioms Entry.worker_setup
#print axioms Entry.worker_same

end Crypto.BlsVerify.ARM64.Stages
