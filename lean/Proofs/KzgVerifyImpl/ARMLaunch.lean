import Proofs.KzgVerifyImpl.ARMFlow

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.VerifyImpl.ARM64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsFp12Conjugate (copyWords)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)

variable {l : Layout} {a s t : State} {base : Address} {k : Stack}


open Crypto.KzgVerifyImpl.Image

def parameters (l : Layout) (base : Address)
    (site : CallSite) (s : State) : Prop :=
  match site with
  | .negY => s.readReg64 .x0 = l.y ∧ s.readReg64 .x1 = l.work
  | .canonY => s.readReg64 .x0 = l.work ∧ s.readReg64 .x1 = l.scalar
  | .mulP => s.readReg64 .x0 = l.p ∧ s.readReg64 .x1 = l.scalar ∧ s.readReg64 .x2 = l.work
  | .addP => s.readReg64 .x0 = l.area ∧ s.readReg64 .x1 = l.work ∧ s.readReg64 .x2 = l.p
  | .negH => s.readReg64 .x0 = base + BitVec.ofInt 64 (arm64TwistDelta + 96) ∧ s.readReg64 .x1 = l.h + 96#64
  | .negZ => s.readReg64 .x0 = l.z ∧ s.readReg64 .x1 = l.work
  | .canonZ => s.readReg64 .x0 = l.work ∧ s.readReg64 .x1 = l.scalar
  | .mulQ => s.readReg64 .x0 = l.q ∧ s.readReg64 .x1 = l.scalar ∧ s.readReg64 .x2 = l.work
  | .addQ => s.readReg64 .x0 = l.setup ∧ s.readReg64 .x1 = l.work ∧ s.readReg64 .x2 = l.q
  | .pairing => s.readReg64 .x0 = l.pairs ∧ s.readReg64 .x1 = l.work ∧ s.readReg64 .x2 = l.valid

structure Landing (l : Layout) (k : Stack)
    (base : Address) (site : CallSite) (s : State) : Prop where
  pc : s.pc = base + BitVec.ofInt 64 site.delta
  sp : s.sp = k.child
  link : s.readReg64 .lr = base + BitVec.ofNat 64 (site.offset + 4)
  actual : parameters l base site s
  setup : s.readReg64 .x19 = l.setup
  area : s.readReg64 .x20 = l.area
  output : s.readReg64 .x21 = l.valid
  pairs : s.readReg64 .x22 = l.pairs
  live : s.status = .Running

theorem Active.invoke (site : CallSite) (h : Active l (Crypto.Kzg.VerifyImpl.ARM64.Stages.stack a) s)
    (pos : s.pc = base + BitVec.ofNat 64 site.start) :
    Landing l (Crypto.Kzg.VerifyImpl.ARM64.Stages.stack a) base site (entered site s) := by
  have e := entered_effect site base s pos
  obtain ⟨key,ms,sig⟩ := keeps_inputs site s
  refine ⟨e.pc,?_,e.link,?_,key.trans h.setup,ms.trans h.area,sig.trans h.output,
    e.point.trans h.pairs,e.live.trans h.live⟩
  · rw [e.stack,h.stack]
    rw [Stack.child,show (Crypto.Kzg.VerifyImpl.ARM64.Stages.stack a).link = 0 by rfl]; simp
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
      refine ⟨ordinate_address s base pos,?_⟩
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

end Crypto.Kzg.VerifyImpl.ARM64.Stages
