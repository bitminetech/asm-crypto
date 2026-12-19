import Proofs.BlsEthFastAggregateVerify.X86Bridge

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsEthFastAggregateVerify.X86_64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsXmd.X86_64 (rd)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

variable {l : Layout} {msg : Input l.child.hash l.msg} {a s t : Cpu} {base : Val} {k : Stack}

open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.BlsEthFastAggregateVerify.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.child.hash DST} {b : Cpu} {fast : Bool} {auth right : Authority}

attribute [local irreducible] start checked


attribute [local irreducible] launch

structure Ready (l : Layout) (base : Address) (short : Route) (a s : Cpu) : Prop where
  pc : s.rip = base + BitVec.ofNat 64 (reportOffset short)
  sp : s.regs.get .rsp = (stack a).body
  saved : Unchanged (memory (start a)) (memory s) (stack a).localFrame
  answer : Answer l (stack a) (memory a) (memory s) (BitVec.ofNat 64 short.toNat)
  live : s.ms = none

theorem Entry.reject (p : Entry l msg dst base fast auth a) (bad : ¬l.fits) :
    Ready l base .insufficient a (checked a) := by
  refine ⟨p.small_pc bad,p.checked_stack,?_,p.frame_checked.short p.inputs bad,p.checked_regs.live⟩
  unfold checked
  exact fun _ _ => rfl

theorem Entry.accept (p : Entry l msg dst base fast auth a) (fit : l.verifies)
    (h : BlsFastVerify.X86_64.Stages.Outcome l.child (launch fast a) s) :
    Ready l base .worker a s := by
  have e := p.step fit
  have u := p.landing fit
  refine ⟨?_,?_,u.saved p.inputs h.effect,(p.sent fit).success p.inputs fit u.nested h.effect h.result,h.abi.live⟩
  · exact h.abi.pc.trans e.link
  · rw [h.abi.stack,e.stack,p.screen_stack,BitVec.sub_add_cancel]

variable {short : Route}

theorem Ready.exit (p : Entry l msg dst base fast auth a) (h : Ready l base short a s) :
    Exit a (report short s) := by

  refine ⟨spill_valid p.inputs.room,?_,spill_kept p.inputs.room p.capture h.saved,h.live,?_,p.link.target⟩
  · simpa (config := {decide := true}) [report,Regs.get_set_ne] using h.sp
  · have kept := h.answer.effect.keep (r := linkSlot a)
      ⟨p.link.valid,p.link.stackAway,fun q z => p.link.work q ⟨p.inputs.valid.inside q z.1,z.2⟩,p.link.out⟩
    have v := BlsPairingCheck.keep_word kept p.link.valid
    unfold memory at v
    rw [← Crypto.X86_64.byteView_read64,← Crypto.X86_64.byteView_read64] at v
    exact v

#print axioms Entry.reject
#print axioms Entry.accept
#print axioms Ready.exit

end Crypto.BlsEthFastAggregateVerify.X86_64.Stages
