import Proofs.BlsFastVerify.X86Core
import Proofs.BlsFastVerify.X86Exit
import Proofs.BlsFastVerify.Witness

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
variable {auth : Crypto.Baseline.Authority}

set_option backward.isDefEq.respectTransparency true

def dispatch (fast : Bool) (site : CallSite) (s : Cpu) : Cpu :=
  entered fast site s

structure Sent (l : Layout) (msg : Input l.hash l.msg) (base : Val) (fast : Bool)
    (a s t : Cpu) (site : CallSite) : Prop where
  landed : Landing l msg (stack a) fast base site t
  trail : Trail l (stack a) (memory (start a)) (memory t)
  localSame : Unchanged (memory s) (memory t) (stack a).localFrame
  outSame : Unchanged (memory s) (memory t) l.out

variable {site : CallSite}

theorem Progress.send (p : Entry l msg dst base fast auth a)
    (h : Progress l msg base a s site.start)
    (temp : site ≠ .aggregate → s.regs.get .r15 = (stack a).body) :
    Sent l msg base fast a s (dispatch fast site s) site := by
  have landed := h.active.invoke fast site temp h.pc (p.targets site)

  obtain ⟨tr,_,out,localSame⟩ := h.active.link fast site p.inputs h.pc (p.targets site)
  exact ⟨landed,h.trail.trans tr,localSame,out⟩

attribute [local irreducible] dispatch

theorem Sent.effect (h : Sent l msg base fast a s t site) (p : Entry l msg dst base fast auth a) :
    Effect l (stack a) (memory a) (memory t) := p.effect.trans h.trail.toEffect

theorem Sent.data (h : Sent l msg base fast a s t site) (p : Entry l msg dst base fast auth a) :
    Contents l msg dst (memory t) :=
  p.data.keep p.inputs (h.effect p)

theorem Entry.first (p : Entry l msg dst base fast auth a) :
    Sent l msg base fast a (cleared a) (dispatch fast .aggregate (cleared a)) .aggregate := by
  have h : Progress l msg base a (cleared a) CallSite.aggregate.start :=
    ⟨p.clear.active,p.clear.pc,p.clear.trail⟩
  exact h.send (site := .aggregate) p (fun ne => (ne rfl).elim)

theorem AtCompression.send (h : AtCompression l msg base a s) (p : Entry l msg dst base fast auth a) :
    Sent l msg base fast a s (dispatch fast .compress s) .compress :=
  h.toProgress.send (site := .compress) p (fun _ => h.temp)

theorem AtCore.send (h : AtCore l msg base a s) (p : Entry l msg dst base fast auth a) :
    Sent l msg base fast a s (dispatch fast .core s) .core :=
  h.toProgress.send (site := .core) p (fun _ => h.temp)

theorem Sent.key (h : Sent l msg base fast a s t .core) (p : Entry l msg dst base fast auth a)
    (c : AtCore l msg base a s) :
    CanonicalKey l (stack a) (l.keys.keys (memory a)) (memory t) :=
  CanonicalKey.keep c.encoding p.inputs h.localSame

theorem Sent.finished (h : Sent l msg base fast a s t .core) (p : Entry l msg dst base fast auth a)
    (c : AtCore l msg base a s)
    (z : BlsCoreVerify.X86_64.Stages.Outcome (l.core (stack a)) t u) : Finished l msg base a u := by
  have tr := Trail.worker p.inputs h.landed.nested z.effect
  refine ⟨⟨⟨?_,?_,?_,?_,?_,?_,z.abi.live⟩,?_,h.trail.trans tr⟩,
    (h.key p c).answer p.inputs (h.effect p) z.result⟩
  · rw [z.abi.stack,h.landed.sp,Stack.child,show (stack a).link = 8 by rfl]
    bv_omega
  · exact (z.abi.preserved 0).trans h.landed.key
  · exact (z.abi.preserved 1).trans h.landed.message
  · exact (z.abi.preserved 2).trans h.landed.signature
  · exact (z.abi.preserved 3).trans h.landed.work
  · exact (z.abi.preserved 4).trans h.landed.output
  · exact z.abi.pc.trans h.landed.link

#print axioms Progress.send
#print axioms Sent.effect
#print axioms Sent.data
#print axioms Entry.first
#print axioms AtCompression.send
#print axioms AtCore.send
#print axioms Sent.key
#print axioms Sent.finished

end Crypto.BlsFastVerify.X86_64.Stages
