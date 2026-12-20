import Proofs.KzgVerifyBlobKzgProof.X86Report
import Proofs.KzgVerifyBlobKzgProof.Answer
import Proofs.BlsPairingCheck.Records
import Proofs.KzgVerifyBlobKzgProof.X86Inspect

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.VerifyBlobKzgProof.X86_64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsXmd.X86_64 (rd)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

variable {v : Input} {l : Layout} {a s t : Cpu} {base : Val} {k : Stack}

open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.KzgVerifyBlobKzgProof.Image

variable {b : Cpu} {fast : Bool} {auth right : Authority}

attribute [local irreducible] start

structure Closing (l : Layout) (v : Input) (base : Address) (short : Route) (a s : Cpu) : Prop where
  pc : s.rip = base + BitVec.ofNat 64 (reportOffset short)
  sp : s.regs.get .rsp = (stack a).body
  saved : Unchanged (memory (start a)) (memory s) (stack a).localFrame
  answer : Answer l v (stack a) (memory a) (memory s) (BitVec.ofNat 64 short.toNat)
  live : s.ms = none

theorem Entry.reject (p : Entry l v base fast auth a) (bad : v.capacity < required) :
    Closing l v base .tooSmall a (testedA a) := by

  have pc := p.first_pc
  rw [if_neg (Nat.not_le.mpr bad)] at pc

  obtain ⟨regs,_,mem,live⟩ := amount_effect (prepared a) p.capture.live
  have same : memory (testedA a) = memory (start a) := by
    change byteView (sized (prepared a)).mem = _
    rw [mem]
    rfl
  refine ⟨pc,?_,?_,?_,live⟩
  · change (sized (prepared a)).regs.get .rsp = _
    rw [regs]
    exact p.capture.stack
  · rw [same]
    exact .refl _ _
  · rw [same]
    exact p.effect.short bad

variable {short : Route}

theorem Closing.exit (p : Entry l v base fast auth a) (h : Closing l v base short a s) :
    Exit a (report short s) := by

  refine ⟨spill_valid p.inputs.room,?_,spill_kept p.inputs.room p.capture h.saved,h.live,?_,p.link.target⟩
  · simpa (config := {decide := true}) [report,Regs.get_set_ne] using h.sp
  · have kept : Unchanged (memory a) (memory s) (linkSlot a) :=
      fun q hit => h.answer.effect.frame q (fun j => p.link.stackAway q ⟨j,hit⟩)
        (fun j => p.link.scratch q ⟨j,hit⟩) (fun j => p.link.out q ⟨j,hit⟩)
    have word := BlsPairingCheck.keep_word kept p.link.valid
    unfold memory at word
    rw [← Crypto.X86_64.byteView_read64,← Crypto.X86_64.byteView_read64] at word
    exact word

#print axioms Entry.reject
#print axioms Closing.exit

end Crypto.Kzg.VerifyBlobKzgProof.X86_64.Stages
