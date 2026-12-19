import Proofs.BlsFastVerify.RISCVCore
import Proofs.BlsFastVerify.RISCVExit
import Proofs.BlsFastVerify.Witness

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3800000

namespace Crypto.BlsFastVerify.RISCV64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open EthLib.Cryptography.Bls.Signatures (DST)
open Crypto.RISCV64 (CPU Addr)

variable {l : Layout} {msg : Input l.hash l.msg} {dst : Input l.hash DST}
  {a b s t u w : CPU} {base : Addr} {k : Stack}

set_option backward.isDefEq.respectTransparency true

def dispatch (base : Addr) (site : CallSite) (s : CPU) : CPU :=
  entered site base s

structure Sent (l : Layout) (msg : Input l.hash l.msg) (base : Addr)
    (a s t : CPU) (site : CallSite) : Prop where
  landed : Landing l msg (stack a) base site t
  trail : Trail l (stack a) (memory (start a)) (memory t)
  localSame : Unchanged (memory s) (memory t) (stack a).localFrame
  outSame : Unchanged (memory s) (memory t) l.out

variable {site : CallSite}

theorem Progress.send (_p : Entry l msg dst base a)
    (h : Progress l msg base a s site.start)
    (temp : site ≠ .aggregate → s.reg 22#5 = (stack a).body + 192#64) :
    Sent l msg base a s (dispatch base site s) site := by
  have landed := h.active.invoke site temp h.pc

  refine ⟨landed,?_,?_,?_⟩ <;> unfold dispatch <;>
    rw [invocation_memory base site s]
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
    Sent l msg base a (cleared a) (dispatch base .aggregate (cleared a)) .aggregate := by
  have h : Progress l msg base a (cleared a) CallSite.aggregate.start :=
    ⟨p.clear.active,p.clear.pc,p.clear.trail⟩
  exact h.send (site := .aggregate) p (fun ne => (ne rfl).elim)

theorem AtCompression.send (h : AtCompression l msg base a s) (p : Entry l msg dst base a) :
    Sent l msg base a s (dispatch base .compress s) .compress :=
  h.toProgress.send (site := .compress) p (fun _ => h.temp)

theorem AtCore.send (h : AtCore l msg base a s) (p : Entry l msg dst base a) :
    Sent l msg base a s (dispatch base .core s) .core :=
  h.toProgress.send (site := .core) p (fun _ => h.temp)

theorem Sent.key (h : Sent l msg base a s t .core) (p : Entry l msg dst base a)
    (c : AtCore l msg base a s) :
    CanonicalKey l (stack a) (l.keys.keys (memory a)) (memory t) :=
  CanonicalKey.keep c.encoding p.inputs h.localSame

theorem Sent.finished (h : Sent l msg base a s t .core) (p : Entry l msg dst base a)
    (c : AtCore l msg base a s)
    (z : BlsCoreVerify.RISCV64.Stages.Outcome (l.core (stack a)) t u) : Finished l msg base a u := by
  have tr := Trail.worker p.inputs h.landed.nested z.effect
  refine ⟨⟨⟨?_,?_,?_,?_,?_,?_⟩,?_,h.trail.trans tr⟩,
    (h.key p c).answer p.inputs (h.effect p) z.result⟩
  · rw [z.abi.stack,h.landed.sp,Stack.child,show (stack a).link = 0 by rfl]; simp
  · exact (z.abi.saved 2).trans h.landed.key
  · exact (z.abi.saved 3).trans h.landed.message
  · exact (z.abi.saved 4).trans h.landed.signature
  · exact (z.abi.saved 5).trans h.landed.work
  · exact (z.abi.saved 6).trans h.landed.output
  · exact z.pc.trans h.landed.link

#print axioms Progress.send
#print axioms Sent.effect
#print axioms Sent.data
#print axioms Entry.first
#print axioms AtCompression.send
#print axioms AtCore.send
#print axioms Sent.key
#print axioms Sent.finished

end Crypto.BlsFastVerify.RISCV64.Stages
