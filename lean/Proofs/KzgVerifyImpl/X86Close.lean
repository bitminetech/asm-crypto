import Proofs.KzgVerifyImpl.X86Entry

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.VerifyImpl.X86_64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsFp12Conjugate (copyWords)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

variable {l : Layout} {a s t : Cpu} {base : Val} {k : Stack}

open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.KzgVerifyImpl.Image

variable {arg : Input} {b : Cpu} {fast : Bool} {auth right : Authority}

theorem AtExit.restore (p : Entry l arg base fast auth a) (h : AtExit l arg base a s) : Exit a s := by
  refine ⟨spill_valid p.space,h.1.regs.stack,spill_kept p.space p.capture h.1.trail,
    h.1.regs.live,?_,p.link.target⟩
  have kept := (h.1.effect p).unchanged p.link.stackAway p.link.work p.link.out
  have v := BlsPairingCheck.keep_word kept p.link.valid
  unfold memory at v
  rw [← Crypto.X86_64.byteView_read64,← Crypto.X86_64.byteView_read64] at v
  exact v

structure Outcome (l : Layout) (arg : Input) (a s : Cpu) : Prop where
  abi : BlsXmd.X86_64.Returned a s
  result : Result l (memory s) arg
  effect : Effect l (stack a) (memory a) (memory s)

theorem AtExit.outcome (p : Entry l arg base fast auth a) (h : AtExit l arg base a s)
    (z : Exit a s) : Outcome l arg a (execute finish s) := by
  have eq : memory (execute finish s) = memory s := by
    unfold memory
    rw [(return_effect s z.live z.canonical).2.2.2.1]
  exact ⟨z.abi,by rw [eq];exact h.2,by rw [eq];exact h.1.effect p⟩

theorem close_pair (p : Entry l arg base fast auth a) (q : Entry l arg base fast auth b)
    (h : AtExit l arg base a s) (j : AtExit l arg base b t)
    (same : a.regs.get .rsp = b.regs.get .rsp) :
    ∃ e, List.length e = 8 ∧
      LinkedReplay (profileWrapperFamily fast base) auth s e (execute finish s) ∧ LinkedReplay (profileWrapperFamily fast base) auth t e (execute finish t) ∧
      Outcome l arg a (execute finish s) ∧ Outcome l arg b (execute finish t) := by
  have x := h.restore p
  have y := j.restore q
  have i := h.1.effect p
  have k := j.1.effect q
  have eq : s.regs.get .rsp = t.regs.get .rsp := by
    rw [h.1.regs.stack,j.1.regs.stack]
    simp only [stack,Stack.body,same]
  obtain ⟨e,left,right,n⟩ := profile_return_paired fast s t h.1.pc j.1.pc (p.image _ i)
    (q.image _ k) p.code q.code x.live y.live x.canonical y.canonical eq
    (return_grants _ _ x.live (by rw [h.1.regs.stack];exact p.restore))
    (return_grants _ _ y.live (by rw [j.1.regs.stack];exact q.restore))
  exact ⟨e,n,left,right,h.outcome p x,j.outcome q y⟩

#print axioms AtExit.restore
#print axioms AtExit.outcome
#print axioms close_pair

end Crypto.Kzg.VerifyImpl.X86_64.Stages
