import Proofs.KzgVerifyImpl.RISCVFlow

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.VerifyImpl.RISCV64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

variable {l : Layout} {a s t : CPU} {base : Addr} {k : Stack}


open Crypto.KzgVerifyImpl.Image

def parameters (l : Layout) (base : Addr)
    (site : CallSite) (s : CPU) : Prop :=
  match site with
  | .negY => s.reg 10#5 = l.y ∧ s.reg 11#5 = l.work
  | .canonY => s.reg 10#5 = l.work ∧ s.reg 11#5 = l.scalar
  | .mulP => s.reg 10#5 = l.p ∧ s.reg 11#5 = l.scalar ∧ s.reg 12#5 = l.work
  | .addP => s.reg 10#5 = l.area ∧ s.reg 11#5 = l.work ∧ s.reg 12#5 = l.p
  | .negH => s.reg 10#5 = base + BitVec.ofInt 64 (riscvTwistDelta + 96) ∧ s.reg 11#5 = l.h + 96#64
  | .negZ => s.reg 10#5 = l.z ∧ s.reg 11#5 = l.work
  | .canonZ => s.reg 10#5 = l.work ∧ s.reg 11#5 = l.scalar
  | .mulQ => s.reg 10#5 = l.q ∧ s.reg 11#5 = l.scalar ∧ s.reg 12#5 = l.work
  | .addQ => s.reg 10#5 = l.setup ∧ s.reg 11#5 = l.work ∧ s.reg 12#5 = l.q
  | .pairing => s.reg 10#5 = l.pairs ∧ s.reg 11#5 = l.work ∧ s.reg 12#5 = l.valid

structure Landing (l : Layout) (k : Stack)
    (base : Addr) (site : CallSite) (s : CPU) : Prop where
  pc : s.pc = base + BitVec.ofInt 64 site.delta
  sp : s.reg 2#5 = k.child
  link : s.reg 1#5 = base + BitVec.ofNat 64 (site.offset + 4)
  actual : parameters l base site s
  setup : s.reg 9#5 = l.setup
  area : s.reg 18#5 = l.area
  output : s.reg 19#5 = l.valid
  pairs : s.reg 20#5 = l.pairs

theorem Active.invoke (site : CallSite) (h : Active l (Crypto.Kzg.VerifyImpl.RISCV64.Stages.stack a) s)
    (pool : site = .negH → s.reg 5#5 = base + BitVec.ofInt 64 riscvTwistDelta) :
    Landing l (Crypto.Kzg.VerifyImpl.RISCV64.Stages.stack a) base site (entered site base s) := by
  have e := entered_effect site base s
  obtain ⟨key,ms,sig⟩ := keeps_inputs site base s
  refine ⟨e.pc,?_,e.link,?_,key.trans h.setup,ms.trans h.area,sig.trans h.output,
    e.point.trans h.pairs⟩
  · rw [e.stack,h.stack]
    rw [Stack.child,show (Crypto.Kzg.VerifyImpl.RISCV64.Stages.stack a).link = 0 by rfl]; simp
  · cases site
    · rw [parameters,e.first,e.second]
      exact ⟨congrArg (· + 320#64) h.area,congrArg (· + 1256#64) h.area⟩
    · rw [parameters,e.first,e.second]
      exact ⟨congrArg (· + 1256#64) h.area,congrArg (· + 352#64) h.area⟩
    · rw [parameters,e.first,e.second,e.third]
      exact ⟨congrArg (· + 8#64) h.pairs,congrArg (· + 352#64) h.area,congrArg (· + 1256#64) h.area⟩
    · rw [parameters,e.first,e.second,e.third]
      exact ⟨h.area,congrArg (· + 1256#64) h.area,congrArg (· + 8#64) h.pairs⟩
    · rw [parameters,e.first,e.second]
      refine ⟨congrArg (· + 96#64) (pool rfl) |>.trans (by rw [BitVec.add_assoc];rfl),?_⟩
      exact (congrArg (· + 248#64) h.pairs).trans (by rw [Layout.h,BitVec.add_assoc]; rfl)
    · rw [parameters,e.first,e.second]
      exact ⟨congrArg (· + 288#64) h.area,congrArg (· + 1256#64) h.area⟩
    · rw [parameters,e.first,e.second]
      exact ⟨congrArg (· + 1256#64) h.area,congrArg (· + 352#64) h.area⟩
    · rw [parameters,e.first,e.second,e.third]
      exact ⟨congrArg (· + 584#64) h.pairs,congrArg (· + 352#64) h.area,congrArg (· + 1256#64) h.area⟩
    · rw [parameters,e.first,e.second,e.third]
      exact ⟨h.setup,congrArg (· + 1256#64) h.area,congrArg (· + 584#64) h.pairs⟩
    · rw [parameters,e.first,e.second,e.third]
      exact ⟨h.pairs,congrArg (· + 1256#64) h.area,h.output⟩

#print axioms Active.invoke

end Crypto.Kzg.VerifyImpl.RISCV64.Stages
