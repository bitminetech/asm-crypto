import Proofs.BlsFastVerify.X86Saved
import Proofs.BlsFastVerify.X86Flow
import Proofs.BlsFastVerify.X86Arrival
import Proofs.BlsFastVerify.Link

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsFastVerify.X86_64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsFastVerify.X86_64.Wrapper (updated writeDest writeNext writeOffset writtenValue)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : Cpu} {base : Val} {k : Stack}


open Crypto.BlsFastVerify.Image

def parameters (l : Layout) (msg : Input l.hash l.msg) (k : Stack) (_base : Val)
    (site : CallSite) (s : Cpu) : Prop :=
  match site with
  | .aggregate => s.regs.get .rdi = l.keys.base ∧ s.regs.get .rsi = k.body
  | .compress => s.regs.get .rdi = k.body ∧ s.regs.get .rsi = (encoded k).base
  | .core => s.regs.get .rdi = (encoded k).base ∧ s.regs.get .rsi = msg.region.base ∧
      s.regs.get .rdx = l.signature ∧ s.regs.get .rcx = l.work.base ∧ s.regs.get .r8 = l.valid

structure Landing (l : Layout) (msg : Input l.hash l.msg) (k : Stack)
    (fast : Bool) (base : Val) (site : CallSite) (s : Cpu) : Prop where
  pc : s.rip = site.target fast base
  sp : s.regs.get .rsp = k.child
  link : s.mem.readSize .q (s.regs.get .rsp) = base + BitVec.ofNat 64 (site.offset + 5)
  actual : parameters l msg k base site s
  temp : s.regs.get .r15 = k.body
  key : s.regs.get .rbx = l.keys.base
  message : s.regs.get .rbp = msg.region.base
  signature : s.regs.get .r12 = l.signature
  work : s.regs.get .r13 = l.work.base
  output : s.regs.get .r14 = l.valid
  live : s.ms = none

theorem Active.invoke (fast : Bool) (site : CallSite) (h : Active l msg (Crypto.BlsFastVerify.X86_64.Stages.stack a) s)
    (tmp : site ≠ .aggregate → s.regs.get .r15 = (Crypto.BlsFastVerify.X86_64.Stages.stack a).body)
    (pos : s.rip = base + BitVec.ofNat 64 site.start)
    (target : X86.canonical (site.target fast base) = true) :
    Landing l msg (Crypto.BlsFastVerify.X86_64.Stages.stack a) fast base site (entered fast site s) := by
  have e := entered_effect site pos h.live target
  obtain ⟨key,ms,sig⟩ := keeps_key site pos h.live target
  refine ⟨e.pc,?_,e.link,?_,?_,key.trans h.key,ms.trans h.message,sig.trans h.signature,
    e.point.trans h.work,e.slot.trans h.output,e.live⟩
  · rw [e.stack,h.stack]
    rfl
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

variable {dst : Input l.hash EthLib.Cryptography.Bls.Signatures.DST}

theorem Active.link (fast : Bool) (site : CallSite) (h : Active l msg (Crypto.BlsFastVerify.X86_64.Stages.stack a) s)
    (room : Space l (Crypto.BlsFastVerify.X86_64.Stages.stack a) msg dst) (pos : s.rip = base + BitVec.ofNat 64 site.start)
    (target : X86.canonical (site.target fast base) = true) :
    let t := entered fast site s
    Trail l (Crypto.BlsFastVerify.X86_64.Stages.stack a) (memory s) (memory t) ∧ Unchanged (memory s) (memory t) l.work ∧
      Unchanged (memory s) (memory t) l.out ∧ Unchanged (memory s) (memory t) (Crypto.BlsFastVerify.X86_64.Stages.stack a).localFrame := by
  have e := entered_effect site pos h.live target
  have valid : ((Crypto.BlsFastVerify.X86_64.Stages.stack a).returnSlot).Valid := by
    rw [← Stack.slice_link]
    exact HMACSHA256.regionSlice_valid _ _ _ (Stack.valid room.room) (by change 3768+8 ≤ 4024;decide)
  apply Trail.call_link room (by change 192 ≤ 248;decide) (Crypto.BlsHashToG2Point.X86_64.Stages.byte_retained _ _)
  intro p away
  rw [e.memory,Crypto.X86_64.byteView_write64,h.stack]
  exact BlsPairingCheck.outside_store _ _ (a := (Crypto.BlsFastVerify.X86_64.Stages.stack a).child) valid p away

#print axioms Active.invoke
#print axioms Active.link

end Crypto.BlsFastVerify.X86_64.Stages
