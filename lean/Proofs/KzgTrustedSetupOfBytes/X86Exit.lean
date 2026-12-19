import Proofs.KzgTrustedSetupOfBytes.X86Report
import Proofs.KzgTrustedSetupOfBytes.Answer
import Proofs.BlsPairingCheck.Records
import Proofs.KzgTrustedSetupOfBytes.X86Screen

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.TrustedSetupOfBytes.X86_64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsXmd.X86_64 (rd)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

variable {v : Input} {l : Layout v} {a s t : Cpu} {base : Val} {k : Stack}

open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.KzgTrustedSetupOfBytes.Image

variable {b : Cpu} {fast : Bool} {auth right : Authority}

attribute [local irreducible] start prepared

structure Ready {v : Input} (l : Layout v) (base : Address) (short : Route) (a s : Cpu) : Prop where
  pc : s.rip = base + BitVec.ofNat 64 (reportOffset short)
  sp : s.regs.get .rsp = (stack a).body
  saved : Unchanged (memory (start a)) (memory s) (stack a).localFrame
  answer : Answer l (stack a) (memory a) (memory s) (BitVec.ofNat 64 short.toNat)
  live : s.ms = none

theorem Entry.reject (p : Entry l base fast auth a) (bad : ¬Sized v) :
    Ready l base .invalid a (screen v a) := by
  have z := fixed v a
  have mem : (screen v a).mem = (start a).mem := by
    rw [z.mem]
    unfold prepared
    rfl
  have stk : (screen v a).regs.get .rsp = (stack a).body := by
    rw [z.stack]
    unfold prepared
    exact p.capture.stack
  refine ⟨?_,stk,?_,Answer.short (p.screen_frame.effect _) bad,?_⟩
  · rw [p.screen_pc,if_neg bad]; rfl
  · unfold memory
    rw [mem]
    exact fun _ _ => rfl
  · rw [z.live]
    unfold prepared
    exact p.capture.live

variable {short : Route}

theorem Ready.exit (p : Entry l base fast auth a) (h : Ready l base short a s) :
    Exit a (report short s) := by

  refine ⟨spill_valid p.inputs.room,?_,spill_kept p.inputs.room p.capture h.saved,h.live,?_,p.link.target⟩
  · simpa (config := {decide := true}) [report,Regs.get_set_ne] using h.sp
  · have kept : Unchanged (memory a) (memory s) (linkSlot a) :=
      fun q hit => h.answer.effect.outside q (fun j => p.link.stackAway q ⟨j,hit⟩)
        (fun j => p.link.out q ⟨j,hit⟩)
    have word := BlsPairingCheck.keep_word kept p.link.valid
    unfold memory at word
    rw [← Crypto.X86_64.byteView_read64,← Crypto.X86_64.byteView_read64] at word
    exact word

#print axioms Entry.reject
#print axioms Ready.exit

end Crypto.Kzg.TrustedSetupOfBytes.X86_64.Stages
