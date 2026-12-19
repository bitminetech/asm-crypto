import Proofs.KzgVerifyImpl.X86Flow

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.VerifyImpl.X86_64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsFp12Conjugate (copyWords)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

variable {l : Layout} {a s t : Cpu} {base : Val} {k : Stack}


open Crypto.KzgVerifyImpl.Image

def parameters (l : Layout) (base : Val)
    (site : CallSite) (s : Cpu) : Prop :=
  match site with
  | .negY => s.regs.get .rdi = l.y ∧ s.regs.get .rsi = l.work
  | .canonY => s.regs.get .rdi = l.work ∧ s.regs.get .rsi = l.scalar
  | .mulP => s.regs.get .rdi = l.p ∧ s.regs.get .rsi = l.scalar ∧ s.regs.get .rdx = l.work
  | .addP => s.regs.get .rdi = l.area ∧ s.regs.get .rsi = l.work ∧ s.regs.get .rdx = l.p
  | .negH => s.regs.get .rdi = base + BitVec.ofInt 64 (x86TwistDelta + 96) ∧ s.regs.get .rsi = l.h + 96#64
  | .negZ => s.regs.get .rdi = l.z ∧ s.regs.get .rsi = l.work
  | .canonZ => s.regs.get .rdi = l.work ∧ s.regs.get .rsi = l.scalar
  | .mulQ => s.regs.get .rdi = l.q ∧ s.regs.get .rsi = l.scalar ∧ s.regs.get .rdx = l.work
  | .addQ => s.regs.get .rdi = l.setup ∧ s.regs.get .rsi = l.work ∧ s.regs.get .rdx = l.q
  | .pairing => s.regs.get .rdi = l.pairs ∧ s.regs.get .rsi = l.work ∧ s.regs.get .rdx = l.valid

structure Landing (l : Layout) (k : Stack)
    (fast : Bool) (base : Val) (site : CallSite) (s : Cpu) : Prop where
  pc : s.rip = site.target fast base
  sp : s.regs.get .rsp = k.child
  link : s.mem.readSize .q (s.regs.get .rsp) = base + BitVec.ofNat 64 (site.offset + 5)
  actual : parameters l base site s
  setup : s.regs.get .rbx = l.setup
  area : s.regs.get .rbp = l.area
  output : s.regs.get .r12 = l.valid
  pairs : s.regs.get .r13 = l.pairs
  live : s.ms = none

theorem Active.invoke (fast : Bool) (site : CallSite) (h : Active l (Crypto.Kzg.VerifyImpl.X86_64.Stages.stack a) s)
    (pos : s.rip = base + BitVec.ofNat 64 site.start)
    (target : X86.canonical (site.target fast base) = true) :
    Landing l (Crypto.Kzg.VerifyImpl.X86_64.Stages.stack a) fast base site (entered fast site s) := by
  have e := entered_effect site pos h.live target
  obtain ⟨key,ms,sig⟩ := keeps_inputs site pos h.live target
  refine ⟨e.pc,?_,e.link,?_,key.trans h.setup,ms.trans h.area,sig.trans h.output,
    e.point.trans h.pairs,e.live⟩
  · rw [e.stack,h.stack]
    rfl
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

end Crypto.Kzg.VerifyImpl.X86_64.Stages
