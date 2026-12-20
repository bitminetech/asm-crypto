import Proofs.BlsFastAggregateVerifyCached.X86Begin
import Proofs.BlsFastAggregateVerifyCached.X86Report
import Proofs.BlsFastAggregateVerifyCached.Answer

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsFastAggregateVerifyCached.X86_64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsXmd.X86_64 (rd)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : Cpu} {base : Val} {k : Stack}

open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.BlsFastAggregateVerifyCached.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : Cpu} {fast : Bool} {auth right : Authority}

attribute [local irreducible] start checked




theorem Entry.checked_stack (p : Entry l msg dst base fast auth a) :
    (checked a).regs.get .rsp = (stack a).body := by
  have eq (s : Cpu) : (afterGate s).regs.get .rsp = s.regs.get .rsp := by
    simp (config := {decide := true}) [afterGate,Regs.get_set_ne]
  unfold checked
  exact (eq _).trans p.capture.stack

theorem Entry.checked_live (p : Entry l msg dst base fast auth a) : (checked a).ms = none := by
  unfold checked
  exact p.capture.live

structure Ready (l : Layout) (base : Address) (short : Bool) (a s : Cpu) : Prop where
  pc : s.rip = base + BitVec.ofNat 64 (reportOffset short)
  sp : s.regs.get .rsp = (stack a).body
  saved : Unchanged (memory (start a)) (memory s) (Crypto.HMACSHA256.stackRegion (a.regs.get .rsp) 48)
  answer : Answer l (stack a) (memory a) (memory s) (BitVec.ofNat 64 short.toNat)
  live : s.ms = none

theorem Entry.reject (p : Entry l msg dst base fast auth a) (bad : ¬l.fits) :
    Ready l base true a (checked a) := by
  refine ⟨p.small_pc bad,p.checked_stack,?_,p.frame_checked.short p.inputs bad,p.checked_live⟩
  unfold checked
  exact fun _ _ => rfl

variable {short : Bool}

theorem Ready.exit (p : Entry l msg dst base fast auth a) (h : Ready l base short a s) :
    Exit a (report short s) := by

  refine ⟨spill_valid p.inputs.room,?_,by
    have keep := h.saved
    unfold memory at keep
    rw [p.capture.memory] at keep
    exact keep,h.live,?_,p.link.target⟩
  · simpa (config := {decide := true}) [report,Regs.get_set_ne] using h.sp
  · have kept : BlsXmd.ARM64.Same (memory a) (memory s) (linkSlot a) := by
      intro q z
      exact h.answer.effect.frame q (fun x => p.link.stackAway q ⟨x,z⟩)
        (fun ⟨i,hi,x⟩ => p.link.cache q ⟨p.inputs.valid.table.slot_inside hi.2 q x,z⟩)
        (fun x => p.link.out q ⟨x,z⟩) (fun x => p.link.work q ⟨p.inputs.valid.inside q x,z⟩)
    have v := BlsPairingCheck.keep_word kept p.link.valid
    unfold memory at v
    rw [← Crypto.X86_64.byteView_read64,← Crypto.X86_64.byteView_read64] at v
    exact v

#print axioms Entry.checked_stack
#print axioms Entry.checked_live
#print axioms Entry.reject
#print axioms Ready.exit

end Crypto.BlsFastAggregateVerifyCached.X86_64.Stages
