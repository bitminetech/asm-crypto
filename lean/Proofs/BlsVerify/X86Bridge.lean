import Proofs.BlsVerify.X86AtCore
import Proofs.BlsVerify.X86Site
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsVerify.X86_64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsXmd.X86_64 (rd)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

variable {l : Layout} {msg : Input l.child.hash l.msg} {a s t : Cpu} {base : Val} {k : Stack}

open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.BlsVerify.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.child.hash DST} {b : Cpu} {fast : Bool} {auth right : Authority}

attribute [local irreducible] start checked


attribute [local irreducible] launch
open Crypto.BlsXmd.X86_64 (Context)
open Crypto.BlsHashToG2Point.X86_64 (Grant)
open Crypto.BlsCoreVerify (publicKey wire key_preserved)
variable {top : Address} {ctx : Context} {g : Grant l.child.hash ctx top}

open Crypto.BlsG2Double.X86_64 (FeatureProfile hasADX)


theorem Entry.core_link (p : Entry l msg dst base fast auth a) (fit : l.fits) : BlsCoreVerify.X86_64.Stages.Link l.child (launch fast a) := by
  have e := p.step fit
  have eq : BlsCoreVerify.X86_64.Stages.linkSlot (launch fast a) = (stack a).returnSlot := by
    unfold BlsCoreVerify.X86_64.Stages.linkSlot
    rw [e.stack,p.checked_stack]
    rfl
  have h := Stack.link_in p.inputs.room
  constructor
  · rw [eq]
    exact Stack_link_valid p.inputs.room
  · rw [eq]
    exact fun q x => p.inputs.work q ⟨h q x.2,p.inputs.valid.inside q x.1⟩
  · rw [eq]
    exact fun q x => p.inputs.out q ⟨h q x.2,x.1⟩
  · rw [eq]
    exact (p.landing fit).nested.link p.inputs.room
  · rw [e.link]
    exact (p.code.code 38 (by cases fast <;> decide +kernel)).1

theorem Entry.worker_setup [FeatureProfile] (p : Entry l msg dst base hasADX auth a) (fit : l.fits)
    (u : BlsCoreVerify.X86_64.Stages.SiteForVerify l.child msg dst (coreBase hasADX base) auth g (launch hasADX a)) :
    BlsCoreVerify.X86_64.Stages.Setup l.child msg dst (coreBase hasADX base) auth g (launch hasADX a) := by
  obtain ⟨room,content⟩ := p.worker fit
  apply u.setup

  exact ⟨room,content,p.child_regs fit,u.literal,p.core_link fit,u.save,u.restore,u.push,
    u.output,u.header,u.test,u.failed,u.targets,u.code,u.image⟩

theorem Entry.worker_same (p : Entry l msg dst base fast auth a) (q : Entry l msg dst base fast auth b)
    (fit : l.fits) (sp : a.regs.get .rsp = b.regs.get .rsp)
    (key : publicKey l.child (memory a) = publicKey l.child (memory b))
    (sig : wire l.child (memory a) = wire l.child (memory b)) :
    BlsCoreVerify.X86_64.Stages.Same l.child (launch fast a) (launch fast b) := by
  have r := p.inputs.whole fit
  have t := q.inputs.whole fit
  have i := (p.sent fit).effect l
  have j := (q.sent fit).effect l
  have eq : stack a = stack b := by rw [stack,stack,sp]
  refine ⟨?_,(key_preserved r i).trans (key.trans (key_preserved t j).symm),
    (i.wire_eq r).trans (sig.trans (j.wire_eq t).symm)⟩
  rw [(p.step fit).stack,(q.step fit).stack,p.checked_stack,q.checked_stack,eq]

#print axioms Entry.core_link
#print axioms Entry.worker_setup
#print axioms Entry.worker_same

end Crypto.BlsVerify.X86_64.Stages
