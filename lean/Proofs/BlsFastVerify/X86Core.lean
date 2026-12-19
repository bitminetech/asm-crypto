import Proofs.BlsFastVerify.X86Path
import Proofs.BlsVerify.X86Site
import Proofs.BlsVerify.Landing

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3800000

namespace Crypto.BlsFastVerify.X86_64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open EthLib.Cryptography.Bls.Signatures (DST)
open X86
open Crypto.X86_64 (byteView)

variable {l : Layout} {msg : Input l.hash l.msg} {dst : Input l.hash DST}
  {a b s t u w : Cpu} {base : Val} {k : Stack} {fast : Bool}

open Crypto.BlsFastVerify.Image
open Crypto.BlsVerify (Nested)
open Crypto.BlsCoreVerify (wire publicKey)
open Crypto.BlsXmd.X86_64 (Context)
open Crypto.BlsHashToG2Point.X86_64 (Grant)

variable {top : Address} {ctx : Context} {g : Grant l.hash ctx top}

def coreBase (fast : Bool) (base : Val) := CallSite.core.target fast base

theorem Landing.nested (h : Landing l msg (stack a) fast base .core s) :
    Nested (stack a) (BlsCoreVerify.X86_64.Stages.stack s) :=
  ⟨h.sp,by change 3768 ≤ 3768; exact le_rfl⟩

theorem Landing.worker_regs (h : Landing l msg k fast base .core s) :
    BlsCoreVerify.X86_64.Stages.EntryRegs (l.core k) msg (coreBase fast base) s := by
  obtain ⟨key,message,sig,work,out⟩ := h.actual
  exact ⟨h.pc,key,message,sig,work,out,h.live⟩

theorem Landing.worker (h : Landing l msg (stack a) fast base .core s)
    (v : Space l (stack a) msg dst) (c : Contents l msg dst (memory a))
    (e : Effect l (stack a) (memory a) (memory s)) :
    BlsCoreVerify.Arguments (l.core (stack a)) (BlsCoreVerify.X86_64.Stages.stack s) msg dst ∧
    BlsCoreVerify.Contents (l.core (stack a)) msg dst (memory s) := by
  have t := c.keep v e
  exact ⟨v.worker h.nested,t.message,t.tag⟩

theorem Landing.worker_same (h : Landing l msg k fast base .core s)
    (q : Landing l msg k fast base .core t)
    (key : publicKey (l.core k) (memory s) = publicKey (l.core k) (memory t))
    (sig : wire (l.core k) (memory s) = wire (l.core k) (memory t)) :
    BlsCoreVerify.X86_64.Stages.Same (l.core k) s t :=
  ⟨h.sp.trans q.sp.symm,key,sig⟩

open Crypto.BlsG2Double.X86_64 (FeatureProfile hasADX)
open Crypto.Baseline (Authority)
variable {auth : Authority}

theorem Landing.core_link (h : Landing l msg (stack a) fast base .core s)
    (p : Entry l msg dst base fast auth a) :
    BlsCoreVerify.X86_64.Stages.Link (l.core (stack a)) s := by
  have eq : BlsCoreVerify.X86_64.Stages.linkSlot s = (stack a).returnSlot := by
    unfold BlsCoreVerify.X86_64.Stages.linkSlot
    rw [h.sp]
    rfl
  have inc := Stack.link_in p.inputs.room
  constructor
  · rw [eq]
    exact BlsVerify.Stack_link_valid p.inputs.room
  · rw [eq]
    exact fun q x => p.inputs.work q ⟨inc q x.2,x.1⟩
  · rw [eq]
    exact fun q x => p.inputs.out q ⟨inc q x.2,x.1⟩
  · rw [eq]
    exact h.nested.link p.inputs.room
  · rw [h.link]
    exact (p.code.code 97 (by cases fast <;> decide +kernel)).1

theorem Landing.worker_setup [FeatureProfile] (h : Landing l msg (stack a) hasADX base .core s)
    (p : Entry l msg dst base hasADX auth a)
    (e : Effect l (stack a) (memory a) (memory s))
    (u : BlsCoreVerify.X86_64.Stages.SiteForVerify (l.core (stack a)) msg dst (coreBase hasADX base) auth g s) :
    BlsCoreVerify.X86_64.Stages.Setup (l.core (stack a)) msg dst (coreBase hasADX base) auth g s := by
  obtain ⟨room,content⟩ := h.worker p.inputs p.data e
  apply u.setup

  exact ⟨room,content,h.worker_regs,u.literal,h.core_link p,u.save,u.restore,u.push,
    u.output,u.header,u.test,u.failed,u.targets,u.code,u.image⟩

#print axioms Landing.nested
#print axioms Landing.worker_regs
#print axioms Landing.worker
#print axioms Landing.worker_same
#print axioms Landing.core_link
#print axioms Landing.worker_setup

end Crypto.BlsFastVerify.X86_64.Stages
