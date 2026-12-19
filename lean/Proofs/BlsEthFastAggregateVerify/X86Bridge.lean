import Proofs.BlsEthFastAggregateVerify.X86AtCore
import Proofs.BlsFastAggregateVerify.X86Site
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsEthFastAggregateVerify.X86_64.Stages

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
open Crypto.BlsEthFastAggregateVerify.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.child.hash DST} {b : Cpu} {fast : Bool} {auth right : Authority}

attribute [local irreducible] start checked screen


attribute [local irreducible] launch
open Crypto.BlsXmd.X86_64 (Context)
open Crypto.BlsHashToG2Point.X86_64 (Grant)
open Crypto.BlsCoreVerify (wire)
variable {top : Address} {ctx : Context} {g : Grant l.child.hash ctx top}

open Crypto.BlsG2Double.X86_64 (FeatureProfile hasADX)


theorem Entry.core_link (p : Entry l msg dst base fast auth a) (fit : l.verifies) : BlsFastVerify.X86_64.Stages.Link l.child (launch fast a) := by
  have e := p.step fit
  have eq : BlsFastVerify.X86_64.Stages.linkSlot (launch fast a) = (stack a).returnSlot := by
    unfold BlsFastVerify.X86_64.Stages.linkSlot
    rw [e.stack,p.screen_stack]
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
    exact (p.code.code 49 (by cases fast <;> decide +kernel)).1

theorem Entry.worker_setup [FeatureProfile] (p : Entry l msg dst base hasADX auth a) (fit : l.verifies)
    (u : BlsFastVerify.X86_64.Stages.SiteForAggregate l.child msg dst (coreBase hasADX base) auth g (launch hasADX a)) :
    BlsFastVerify.X86_64.Stages.Setup l.child msg dst (coreBase hasADX base) auth g (launch hasADX a) := by
  obtain ⟨room,content⟩ := p.worker fit
  apply u.setup

  exact ⟨room,content,p.child_regs fit,p.core_link fit,u.save,u.restore,u.push,
    u.output,u.failed,u.targets,u.code,u.image⟩

theorem Entry.worker_same (p : Entry l msg dst base fast auth a) (q : Entry l msg dst base fast auth b)
    (fit : l.verifies) (sp : a.regs.get .rsp = b.regs.get .rsp)
    (key : l.keys.keys (memory a) = l.keys.keys (memory b))
    (sig : wire (l.child.core (stack a)) (memory a) = wire (l.child.core (stack b)) (memory b)) :
    BlsFastVerify.X86_64.Stages.Same l.child (launch fast a) (launch fast b) := by
  have r := p.inputs
  have t := q.inputs
  have i := p.sent fit
  have j := q.sent fit
  have eq : stack a = stack b := by rw [stack,stack,sp]
  refine ⟨?_,(i.keys_eq r).trans (key.trans (j.keys_eq t).symm),
    (i.wire_eq r).trans (sig.trans (j.wire_eq t).symm)⟩
  rw [(p.step fit).stack,(q.step fit).stack,p.screen_stack,q.screen_stack,eq]

#print axioms Entry.core_link
#print axioms Entry.worker_setup
#print axioms Entry.worker_same

end Crypto.BlsEthFastAggregateVerify.X86_64.Stages
