import Proofs.BlsCoreVerify.X86Saved

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsCoreVerify.X86_64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsCoreVerify.X86_64.Wrapper (updated writeDest writeNext writeOffset writtenValue)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : Cpu} {base : Val} {k : Stack}


open Crypto.BlsCoreVerify.Image

def parameters (l : Layout) (msg : Input l.hash l.msg) (k : Stack) (base : Val)
    (site : CallSite) (s : Cpu) : Prop :=
  match site with
  | .parse => s.regs.get .rdi = l.signature ∧ s.regs.get .rsi = l.r
  | .group => s.regs.get .rdi = l.r ∧ s.regs.get .rsi = k.body
  | .validate => s.regs.get .rdi = l.point ∧ s.regs.get .rsi = l.q
  | .negate => s.regs.get .rdi = l.q ∧ s.regs.get .rsi = l.neg
  | .hash => s.regs.get .rdi = msg.region.base ∧ s.regs.get .rsi = base + BitVec.ofInt 64 x86DstDelta ∧
      s.regs.get .rdx = l.area.base ∧ s.regs.get .rcx = l.q
  | .pair => s.regs.get .rdi = l.work.base ∧ s.regs.get .rsi = l.area.base ∧ s.regs.get .rdx = l.valid

structure Landing (l : Layout) (msg : Input l.hash l.msg) (k : Stack)
    (fast : Bool) (base : Val) (site : CallSite) (s : Cpu) : Prop where
  pc : s.rip = site.target fast base
  sp : s.regs.get .rsp = k.child
  link : s.mem.readSize .q (s.regs.get .rsp) = base + BitVec.ofNat 64 (site.offset + 5)
  actual : parameters l msg k base site s
  key : s.regs.get .rbx = l.point
  message : s.regs.get .rbp = msg.region.base
  signature : s.regs.get .r12 = l.signature
  work : s.regs.get .r13 = l.work.base
  output : s.regs.get .r14 = l.valid
  live : s.ms = none

theorem Active.invoke (fast : Bool) (site : CallSite) (h : Active l msg (Crypto.BlsCoreVerify.X86_64.Stages.stack a) s)
    (pos : s.rip = base + BitVec.ofNat 64 site.start)
    (target : X86.canonical (site.target fast base) = true) :
    Landing l msg (Crypto.BlsCoreVerify.X86_64.Stages.stack a) fast base site (entered fast site s) := by
  have e := entered_effect site pos h.live target
  obtain ⟨key,ms,sig⟩ := keeps_key site pos h.live target
  refine ⟨e.pc,?_,e.link,?_,key.trans h.key,ms.trans h.message,sig.trans h.signature,
    e.point.trans h.work,e.slot.trans h.output,e.live⟩
  · rw [e.stack,h.stack]
    rfl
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

theorem Active.link (fast : Bool) (site : CallSite) (h : Active l msg (Crypto.BlsCoreVerify.X86_64.Stages.stack a) s)
    (room : Space l (Crypto.BlsCoreVerify.X86_64.Stages.stack a)) (pos : s.rip = base + BitVec.ofNat 64 site.start)
    (target : X86.canonical (site.target fast base) = true) :
    let t := entered fast site s
    Trail l (Crypto.BlsCoreVerify.X86_64.Stages.stack a) (memory s) (memory t) ∧ Unchanged (memory s) (memory t) l.work ∧
      Unchanged (memory s) (memory t) l.out := by
  have e := entered_effect site pos h.live target
  have valid : ((Crypto.BlsCoreVerify.X86_64.Stages.stack a).returnSlot).Valid := by
    rw [← Stack.slice_link]
    exact HMACSHA256.regionSlice_valid _ _ _ (Stack.valid room.room) (by change 3688+8 ≤ 3768;decide)
  apply Trail.call_link room (by change 16 ≤ 72;decide) (Crypto.BlsHashToG2Point.X86_64.Stages.byte_retained _ _)
  intro p away
  rw [e.memory,Crypto.X86_64.byteView_write64,h.stack]
  exact BlsPairingCheck.outside_store _ _ (a := (Crypto.BlsCoreVerify.X86_64.Stages.stack a).child) valid p away

#print axioms Active.invoke
#print axioms Active.link

end Crypto.BlsCoreVerify.X86_64.Stages
