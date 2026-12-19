import Proofs.BlsCoreVerify.ARMSaved

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsCoreVerify.ARM64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsCoreVerify.ARM64.Wrapper (updated writeDest writeNext writeOffset writtenValue)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : State} {base : Address} {k : Stack}


open Crypto.BlsCoreVerify.Image

def parameters (l : Layout) (msg : Input l.hash l.msg) (k : Stack) (base : Address)
    (site : CallSite) (s : State) : Prop :=
  match site with
  | .parse => s.readReg64 .x0 = l.signature ∧ s.readReg64 .x1 = l.r
  | .group => s.readReg64 .x0 = l.r ∧ s.readReg64 .x1 = k.body
  | .validate => s.readReg64 .x0 = l.point ∧ s.readReg64 .x1 = l.q
  | .negate => s.readReg64 .x0 = l.q ∧ s.readReg64 .x1 = l.neg
  | .hash => s.readReg64 .x0 = msg.region.base ∧ s.readReg64 .x1 = base + BitVec.ofInt 64 arm64DstDelta ∧
      s.readReg64 .x2 = l.area.base ∧ s.readReg64 .x3 = l.q
  | .pair => s.readReg64 .x0 = l.work.base ∧ s.readReg64 .x1 = l.area.base ∧ s.readReg64 .x2 = l.valid

structure Landing (l : Layout) (msg : Input l.hash l.msg) (k : Stack)
    (base : Address) (site : CallSite) (s : State) : Prop where
  pc : s.pc = base + BitVec.ofInt 64 site.delta
  sp : s.sp = k.child
  link : s.readReg64 .lr = base + BitVec.ofNat 64 (site.offset + 4)
  actual : parameters l msg k base site s
  key : s.readReg64 .x19 = l.point
  message : s.readReg64 .x20 = msg.region.base
  signature : s.readReg64 .x21 = l.signature
  work : s.readReg64 .x22 = l.work.base
  output : s.readReg64 .x23 = l.valid
  live : s.status = .Running

theorem Active.invoke (site : CallSite) (h : Active l msg (Crypto.BlsCoreVerify.ARM64.Stages.stack a) s)
    (pos : s.pc = base + BitVec.ofNat 64 site.start)
     :
    Landing l msg (Crypto.BlsCoreVerify.ARM64.Stages.stack a) base site (entered site s) := by
  have e := entered_effect site base s pos
  obtain ⟨key,ms,sig⟩ := keeps_key site s
  refine ⟨e.pc,?_,e.link,?_,key.trans h.key,ms.trans h.message,sig.trans h.signature,
    e.point.trans h.work,e.slot.trans h.output,e.live.trans h.live⟩
  · rw [e.stack,h.stack]
    rw [Stack.child,show (Crypto.BlsCoreVerify.ARM64.Stages.stack a).link = 0 by rfl]; simp
  · cases site
    · rw [parameters,e.first,e.second]
      exact ⟨h.signature,congrArg (· + 152#64) h.work⟩
    · rw [parameters,e.first,e.second]
      exact ⟨congrArg (· + 152#64) h.work,h.stack⟩
    · rw [parameters,e.first,e.second]
      exact ⟨h.key,congrArg (· + 584#64) h.work⟩
    · rw [parameters,e.first,e.second]
      exact ⟨congrArg (· + 584#64) h.work,congrArg (· + 440#64) h.work⟩
    · rw [parameters,e.first,e.second,e.third,e.fourth]
      exact ⟨h.message,tag_address s base pos,congrArg (· + 880#64) h.work,congrArg (· + 584#64) h.work⟩
    · rw [parameters,e.first,e.second,e.third]
      exact ⟨h.work,congrArg (· + 880#64) h.work,h.output⟩

theorem invocation_memory (base : Address) (site : CallSite) (s : State) (pos : s.pc = base + BitVec.ofNat 64 site.start) :
    memory (entered site s) = memory s := (entered_effect site base s pos).memory

#print axioms Active.invoke
#print axioms invocation_memory

end Crypto.BlsCoreVerify.ARM64.Stages
