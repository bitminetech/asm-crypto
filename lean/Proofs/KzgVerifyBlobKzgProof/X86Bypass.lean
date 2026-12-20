import Proofs.KzgVerifyBlobKzgProof.X86Close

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

structure Bypass (l : Layout) (v : Input) (base : Address) (a s : Cpu) : Prop where
  pc : s.rip = base + BitVec.ofNat 64 (Wrapper.epilogue .accepted)
  sp : s.regs.get .rsp = (stack a).body
  saved : Unchanged (memory (start a)) (memory s) (stack a).localFrame
  answer : Answer l v (stack a) (memory a) (memory s) (s.regs.get .rax)
  live : s.ms = none

theorem Bypass.exit (p : Entry l v base fast auth a) (h : Bypass l v base a s) :
    Exit a s := by

  refine ⟨spill_valid p.inputs.room,?_,spill_kept p.inputs.room p.capture h.saved,h.live,?_,p.link.target⟩
  · exact h.sp
  · have kept : Unchanged (memory a) (memory s) (linkSlot a) :=
      fun q hit => h.answer.effect.frame q (fun j => p.link.stackAway q ⟨j,hit⟩)
        (fun j => p.link.scratch q ⟨j,hit⟩) (fun j => p.link.out q ⟨j,hit⟩)
    have word := BlsPairingCheck.keep_word kept p.link.valid
    unfold memory at word
    rw [← Crypto.X86_64.byteView_read64,← Crypto.X86_64.byteView_read64] at word
    exact word

def unwind (s : Cpu) := execute finish s

theorem Bypass.outcome (p : Entry l v base fast auth a) (h : Bypass l v base a s) :
    Outcome l v a (unwind s) := by

  have z := h.exit p
  obtain ⟨val,_,_,mem,_⟩ := return_effect _ z.live z.canonical
  refine ⟨z.abi,?_⟩
  unfold memory unwind
  rw [val,mem]
  exact h.answer

theorem bypass_pair (p : Entry l v base fast auth a) (q : Entry l v base fast right b)
    (h : Bypass l v base a s) (j : Bypass l v base b t)
    (same : a.regs.get .rsp = b.regs.get .rsp) :
    ∃ e, List.length e = 8 ∧
      LinkedReplay (profileWrapperFamily fast base) auth s e (unwind s) ∧ LinkedReplay (profileWrapperFamily fast base) right t e (unwind t) ∧
      Outcome l v a (unwind s) ∧ Outcome l v b (unwind t) := by
  have i := h.answer.effect
  have k := j.answer.effect
  have eq : s.regs.get .rsp = t.regs.get .rsp := by
    rw [h.sp,j.sp]
    simp only [stack,Stack.body,same]

  have x := h.exit p
  have y := j.exit q
  obtain ⟨e,left,right,n⟩ := Wrapper.profile_return_paired fast .accepted s t h.pc j.pc
    (p.image _ i) (q.image _ k) p.code q.code x.live y.live x.canonical y.canonical eq
    (Wrapper.return_grants _ _ x.live (by rw [x.stack];exact p.restore))
    (Wrapper.return_grants _ _ y.live (by rw [y.stack];exact q.restore))
  exact ⟨e,n,left,right,h.outcome p,j.outcome q⟩

#print axioms Bypass.exit
#print axioms Bypass.outcome
#print axioms bypass_pair

end Crypto.Kzg.VerifyBlobKzgProof.X86_64.Stages
