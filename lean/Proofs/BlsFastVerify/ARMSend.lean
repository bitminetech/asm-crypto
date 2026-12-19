import Proofs.BlsFastVerify.ARMCore
import Proofs.BlsFastVerify.ARMExit
import Proofs.BlsFastVerify.Witness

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
variable {fast : Bool}

set_option backward.isDefEq.respectTransparency true

def dispatch (site : CallSite) (s : State) : State :=
  entered site s

structure Sent (l : Layout) (msg : Input l.hash l.msg) (base : Address)
    (a s t : State) (site : CallSite) : Prop where
  landed : Landing l msg (stack a) base site t
  trail : Trail l (stack a) (memory (start a)) (memory t)
  localSame : Unchanged (memory s) (memory t) (stack a).localFrame
  outSame : Unchanged (memory s) (memory t) l.out

variable {site : CallSite}

theorem Progress.send (_p : Entry l msg dst base a)
    (h : Progress l msg base a s site.start)
    (temp : site ≠ .aggregate → s.readReg64 .x24 = (stack a).body) :
    Sent l msg base a s (dispatch site s) site := by
  have landed := h.active.invoke site temp h.pc

  refine ⟨landed,?_,?_,?_⟩ <;> unfold dispatch <;>
    rw [invocation_memory base site s h.pc]
  · exact h.trail
  · exact fun _ _ => rfl
  · exact fun _ _ => rfl

attribute [local irreducible] dispatch

theorem Sent.effect (h : Sent l msg base a s t site) (p : Entry l msg dst base a) :
    Effect l (stack a) (memory a) (memory t) := p.effect.trans h.trail.toEffect

theorem Sent.data (h : Sent l msg base a s t site) (p : Entry l msg dst base a) :
    Contents l msg dst (memory t) :=
  p.data.keep p.inputs (h.effect p)

theorem Entry.first (p : Entry l msg dst base a) :
    Sent l msg base a (cleared a) (dispatch .aggregate (cleared a)) .aggregate := by
  have h : Progress l msg base a (cleared a) CallSite.aggregate.start :=
    ⟨p.clear.active,p.clear.pc,p.clear.trail⟩
  exact h.send (site := .aggregate) p (fun ne => (ne rfl).elim)

theorem AtCompression.send (h : AtCompression l msg base a s) (p : Entry l msg dst base a) :
    Sent l msg base a s (dispatch .compress s) .compress :=
  h.toProgress.send (site := .compress) p (fun _ => h.temp)

theorem AtCore.send (h : AtCore l msg base a s) (p : Entry l msg dst base a) :
    Sent l msg base a s (dispatch .core s) .core :=
  h.toProgress.send (site := .core) p (fun _ => h.temp)

theorem Sent.key (h : Sent l msg base a s t .core) (p : Entry l msg dst base a)
    (c : AtCore l msg base a s) :
    CanonicalKey l (stack a) (l.keys.keys (memory a)) (memory t) :=
  CanonicalKey.keep c.encoding p.inputs h.localSame

theorem Sent.finished (h : Sent l msg base a s t .core) (p : Entry l msg dst base a)
    (c : AtCore l msg base a s)
    (z : BlsCoreVerify.ARM64.Stages.Outcome (l.core (stack a)) fast t u) : Finished l msg base a u := by
  have tr := Trail.worker p.inputs h.landed.nested z.effect
  refine ⟨⟨⟨?_,?_,?_,?_,?_,?_,z.live⟩,?_,h.trail.trans tr⟩,
    (h.key p c).answer p.inputs (h.effect p) z.result⟩
  · rw [z.abi.stack,h.landed.sp,Stack.child,show (stack a).link = 0 by rfl]; simp
  · exact (congrFun z.abi.nonvolatile 1).trans h.landed.key
  · exact (congrFun z.abi.nonvolatile 2).trans h.landed.message
  · exact (congrFun z.abi.nonvolatile 3).trans h.landed.signature
  · exact (congrFun z.abi.nonvolatile 4).trans h.landed.work
  · exact (congrFun z.abi.nonvolatile 5).trans h.landed.output
  · exact z.pc.trans h.landed.link

#print axioms Progress.send
#print axioms Sent.effect
#print axioms Sent.data
#print axioms Entry.first
#print axioms AtCompression.send
#print axioms AtCore.send
#print axioms Sent.key
#print axioms Sent.finished

end Crypto.BlsFastVerify.ARM64.Stages
