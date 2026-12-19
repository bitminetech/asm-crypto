import Proofs.BlsFastVerify.RISCVSaved
import Proofs.BlsFastVerify.RISCVFlow
import Proofs.BlsFastVerify.RISCVArrival
import Proofs.BlsFastVerify.Link

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsFastVerify.RISCV64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsFastVerify.RISCV64.Wrapper (updated writeDest writeNext writeOffset writtenValue)
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : CPU} {base : Addr} {k : Stack}


open Crypto.BlsFastVerify.Image

def parameters (l : Layout) (msg : Input l.hash l.msg) (k : Stack) (_base : Addr)
    (site : CallSite) (s : CPU) : Prop :=
  match site with
  | .aggregate => s.reg 10#5 = l.keys.base ∧ s.reg 11#5 = k.body
  | .compress => s.reg 10#5 = k.body ∧ s.reg 11#5 = (encoded k).base
  | .core => s.reg 10#5 = (encoded k).base ∧ s.reg 11#5 = msg.region.base ∧
      s.reg 12#5 = l.signature ∧ s.reg 13#5 = l.work.base ∧ s.reg 14#5 = l.valid

structure Landing (l : Layout) (msg : Input l.hash l.msg) (k : Stack)
    (base : Addr) (site : CallSite) (s : CPU) : Prop where
  pc : s.pc = base + BitVec.ofInt 64 site.delta
  sp : s.reg 2#5 = k.child
  link : s.reg 1#5 = base + BitVec.ofNat 64 (site.offset + 4)
  actual : parameters l msg k base site s
  temp : s.reg 22#5 = k.body + 192#64
  key : s.reg 9#5 = l.keys.base
  message : s.reg 18#5 = msg.region.base
  signature : s.reg 19#5 = l.signature
  work : s.reg 20#5 = l.work.base
  output : s.reg 21#5 = l.valid

theorem Active.invoke (site : CallSite) (h : Active l msg (Crypto.BlsFastVerify.RISCV64.Stages.stack a) s)
    (tmp : site ≠ .aggregate → s.reg 22#5 = (Crypto.BlsFastVerify.RISCV64.Stages.stack a).body + 192#64)
    (pos : s.pc = base + BitVec.ofNat 64 site.start)
     :
    Landing l msg (Crypto.BlsFastVerify.RISCV64.Stages.stack a) base site (entered site base s) := by
  have e := entered_effect site base s
  obtain ⟨key,ms,sig⟩ := keeps_key site base s
  refine ⟨e.pc,?_,e.link,?_,?_,key.trans h.key,ms.trans h.message,sig.trans h.signature,
    e.point.trans h.work,e.slot.trans h.output⟩
  · rw [e.stack,h.stack]
    rw [Stack.child,show (Crypto.BlsFastVerify.RISCV64.Stages.stack a).link = 0 by rfl]; simp
  · cases site
    · rw [parameters,e.first,e.second]
      exact ⟨h.key,h.stack⟩
    · rw [parameters,e.first,e.second]
      have ht := tmp (by intro e; cases e)
      simp only [CallSite.first,CallSite.second,ht,encoded,HMACSHA256.regionSlice,Stack.localFrame,
        HMACSHA256.stackRegion,Stack.body]
      all_goals constructor <;> bv_omega
    · rw [parameters,e.first,e.second,e.third,e.fourth,e.fifth]
      refine ⟨?_,h.message,h.signature,h.work,h.output⟩
      have ht := tmp (by intro e; cases e)
      simp only [CallSite.first,ht,encoded,HMACSHA256.regionSlice,Stack.localFrame,
        HMACSHA256.stackRegion,Stack.body]
      all_goals bv_omega
  · rw [e.temp]
    cases site
    · simp only [CallSite.temp,h.stack]
    · exact tmp (by intro e; cases e)
    · exact tmp (by intro e; cases e)

theorem invocation_memory (base : Addr) (site : CallSite) (s : CPU) :
    memory (entered site base s) = memory s := (entered_effect site base s).memory

#print axioms Active.invoke
#print axioms invocation_memory

end Crypto.BlsFastVerify.RISCV64.Stages
