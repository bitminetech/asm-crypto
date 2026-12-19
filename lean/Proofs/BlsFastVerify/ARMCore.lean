import Proofs.BlsFastVerify.ARMPath
import Proofs.BlsVerify.ARMSite
import Proofs.BlsVerify.Landing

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

open Crypto.BlsFastVerify.Image
open Crypto.BlsVerify (Nested)
open Crypto.BlsCoreVerify (wire publicKey)
open Crypto.BlsXmd.ARM64 (Context)
open Crypto.BlsHashToG2Point.ARM64 (Grant)

variable {top : Address} {ctx : Context} {g : Grant l.hash ctx top}

def coreBase (base : Address) := base + BitVec.ofInt 64 arm64CoreDelta

theorem Landing.nested (h : Landing l msg (stack a) base .core s) :
    Nested (stack a) (BlsCoreVerify.ARM64.Stages.stack s) :=
  ⟨h.sp,by change 3968 ≤ 3968; exact le_rfl⟩

theorem Landing.worker_regs (h : Landing l msg k base .core s) :
    BlsCoreVerify.ARM64.Stages.EntryRegs (l.core k) msg (coreBase base) s := by
  obtain ⟨key,message,sig,work,out⟩ := h.actual
  exact ⟨h.pc,key,message,sig,work,out,h.live⟩

theorem Landing.worker (h : Landing l msg (stack a) base .core s)
    (v : Space l (stack a) msg dst) (c : Contents l msg dst (memory a))
    (e : Effect l (stack a) (memory a) (memory s)) :
    BlsCoreVerify.Arguments (l.core (stack a)) (BlsCoreVerify.ARM64.Stages.stack s) msg dst ∧
    BlsCoreVerify.Contents (l.core (stack a)) msg dst (memory s) := by
  have t := c.keep v e
  exact ⟨v.worker h.nested,t.message,t.tag⟩

theorem Landing.worker_same (h : Landing l msg k base .core s)
    (q : Landing l msg k base .core t)
    (key : publicKey (l.core k) (memory s) = publicKey (l.core k) (memory t))
    (sig : wire (l.core k) (memory s) = wire (l.core k) (memory t)) :
    BlsCoreVerify.ARM64.Stages.Same (l.core k) s t :=
  ⟨h.sp.trans q.sp.symm,h.link.trans q.link.symm,key,sig⟩

theorem Landing.worker_setup (h : Landing l msg (stack a) base .core s)
    (p : Entry l msg dst base a)
    (e : Effect l (stack a) (memory a) (memory s))
    (u : BlsCoreVerify.ARM64.Stages.SiteForVerify (l.core (stack a)) msg dst (coreBase base) g s) :
    BlsCoreVerify.ARM64.Stages.Setup (l.core (stack a)) msg dst (coreBase base) g s := by
  obtain ⟨room,content⟩ := h.worker p.inputs p.data e
  apply u.setup

  have aligned : s.sp &&& 15#64 = 0#64 := by
    rw [h.sp]
    change (a.sp - 288#64 - 0#64) &&& 15#64 = 0#64
    rw [BitVec.sub_zero]
    exact BlsG1Double.ARM64.aligned_sub _ _ (beq_iff_eq.mp p.aligned) (by decide)
  exact ⟨room,content,h.worker_regs,u.literal,by rw [Arm64.State.spAligned,aligned];decide,
    BlsFpToBytes.ARM64.stack_aligned_sub _ _ aligned (by decide),
    u.save,u.read,u.output,u.header,u.test,u.image⟩

#print axioms Landing.nested
#print axioms Landing.worker_regs
#print axioms Landing.worker
#print axioms Landing.worker_same
#print axioms Landing.worker_setup

end Crypto.BlsFastVerify.ARM64.Stages
