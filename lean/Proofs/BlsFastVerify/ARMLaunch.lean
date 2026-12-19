import Proofs.BlsFastVerify.ARMSaved
import Proofs.BlsFastVerify.ARMFlow
import Proofs.BlsFastVerify.ARMArrival
import Proofs.BlsFastVerify.Link

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsFastVerify.ARM64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsFastVerify.ARM64.Wrapper (updated writeDest writeNext writeOffset writtenValue)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : State} {base : Address} {k : Stack}


open Crypto.BlsFastVerify.Image

def parameters (l : Layout) (msg : Input l.hash l.msg) (k : Stack) (_base : Address)
    (site : CallSite) (s : State) : Prop :=
  match site with
  | .aggregate => s.readReg64 .x0 = l.keys.base ∧ s.readReg64 .x1 = k.body
  | .compress => s.readReg64 .x0 = k.body ∧ s.readReg64 .x1 = (encoded k).base
  | .core => s.readReg64 .x0 = (encoded k).base ∧ s.readReg64 .x1 = msg.region.base ∧
      s.readReg64 .x2 = l.signature ∧ s.readReg64 .x3 = l.work.base ∧ s.readReg64 .x4 = l.valid

structure Landing (l : Layout) (msg : Input l.hash l.msg) (k : Stack)
    (base : Address) (site : CallSite) (s : State) : Prop where
  pc : s.pc = base + BitVec.ofInt 64 site.delta
  sp : s.sp = k.child
  link : s.readReg64 .lr = base + BitVec.ofNat 64 (site.offset + 4)
  actual : parameters l msg k base site s
  temp : s.readReg64 .x24 = k.body
  key : s.readReg64 .x19 = l.keys.base
  message : s.readReg64 .x20 = msg.region.base
  signature : s.readReg64 .x21 = l.signature
  work : s.readReg64 .x22 = l.work.base
  output : s.readReg64 .x23 = l.valid
  live : s.status = .Running

theorem Active.invoke (site : CallSite) (h : Active l msg (Crypto.BlsFastVerify.ARM64.Stages.stack a) s)
    (tmp : site ≠ .aggregate → s.readReg64 .x24 = (Crypto.BlsFastVerify.ARM64.Stages.stack a).body)
    (pos : s.pc = base + BitVec.ofNat 64 site.start)
     :
    Landing l msg (Crypto.BlsFastVerify.ARM64.Stages.stack a) base site (entered site s) := by
  have e := entered_effect site base s pos
  obtain ⟨key,ms,sig⟩ := keeps_key site s
  refine ⟨e.pc,?_,e.link,?_,?_,key.trans h.key,ms.trans h.message,sig.trans h.signature,
    e.point.trans h.work,e.slot.trans h.output,e.live.trans h.live⟩
  · rw [e.stack,h.stack]
    rw [Stack.child,show (Crypto.BlsFastVerify.ARM64.Stages.stack a).link = 0 by rfl]; simp
  · cases site
    · rw [parameters,e.first,e.second]
      exact ⟨h.key,h.stack⟩
    · rw [parameters,e.first,e.second]
      have ht := tmp (by intro e; cases e)
      exact ⟨ht,congrArg (· + 144#64) ht⟩
    · rw [parameters,e.first,e.second,e.third,e.fourth,e.fifth]
      refine ⟨?_,h.message,h.signature,h.work,h.output⟩
      have ht := tmp (by intro e; cases e)
      exact congrArg (· + 144#64) ht
  · rw [e.temp]
    cases site
    · simp only [CallSite.temp,h.stack]
    · exact tmp (by intro e; cases e)
    · exact tmp (by intro e; cases e)

theorem invocation_memory (base : Address) (site : CallSite) (s : State) (pos : s.pc = base + BitVec.ofNat 64 site.start) :
    memory (entered site s) = memory s := (entered_effect site base s pos).memory

#print axioms Active.invoke
#print axioms invocation_memory

end Crypto.BlsFastVerify.ARM64.Stages
