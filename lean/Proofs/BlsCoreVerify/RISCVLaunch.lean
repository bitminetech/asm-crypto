import Proofs.BlsCoreVerify.RISCVSaved

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsCoreVerify.RISCV64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsCoreVerify.RISCV64.Wrapper (updated writeDest writeNext writeOffset writtenValue)
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : CPU} {base : Addr} {k : Stack}


open Crypto.BlsCoreVerify.Image

def parameters (l : Layout) (msg : Input l.hash l.msg) (k : Stack) (base : Addr)
    (site : CallSite) (s : CPU) : Prop :=
  match site with
  | .parse => s.reg 10#5 = l.signature ∧ s.reg 11#5 = l.r
  | .group => s.reg 10#5 = l.r ∧ s.reg 11#5 = k.body
  | .validate => s.reg 10#5 = l.point ∧ s.reg 11#5 = l.q
  | .negate => s.reg 10#5 = l.q ∧ s.reg 11#5 = l.neg
  | .hash => s.reg 10#5 = msg.region.base ∧ s.reg 11#5 = base + BitVec.ofInt 64 riscvDstDelta ∧
      s.reg 12#5 = l.area.base ∧ s.reg 13#5 = l.q
  | .pair => s.reg 10#5 = l.work.base ∧ s.reg 11#5 = l.area.base ∧ s.reg 12#5 = l.valid

structure Landing (l : Layout) (msg : Input l.hash l.msg) (k : Stack)
    (base : Addr) (site : CallSite) (s : CPU) : Prop where
  pc : s.pc = base + BitVec.ofInt 64 site.delta
  sp : s.reg 2#5 = k.child
  link : s.reg 1#5 = base + BitVec.ofNat 64 (site.offset + 4)
  actual : parameters l msg k base site s
  key : s.reg 9#5 = l.point
  message : s.reg 18#5 = msg.region.base
  signature : s.reg 19#5 = l.signature
  work : s.reg 20#5 = l.work.base
  output : s.reg 21#5 = l.valid

theorem Active.invoke (site : CallSite) (h : Active l msg (Crypto.BlsCoreVerify.RISCV64.Stages.stack a) s)
    (pos : s.pc = base + BitVec.ofNat 64 site.start)
     :
    Landing l msg (Crypto.BlsCoreVerify.RISCV64.Stages.stack a) base site (entered site base s) := by
  have e := entered_effect site base s
  obtain ⟨key,ms,sig⟩ := keeps_key site base s
  refine ⟨e.pc,?_,e.link,?_,key.trans h.key,ms.trans h.message,sig.trans h.signature,
    e.point.trans h.work,e.slot.trans h.output⟩
  · rw [e.stack,h.stack]
    rw [Stack.child,show (Crypto.BlsCoreVerify.RISCV64.Stages.stack a).link = 0 by rfl]; simp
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

theorem invocation_memory (base : Addr) (site : CallSite) (s : CPU) :
    memory (entered site base s) = memory s := (entered_effect site base s).memory

#print axioms Active.invoke
#print axioms invocation_memory

end Crypto.BlsCoreVerify.RISCV64.Stages
