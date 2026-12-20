import Proofs.BlsFastAggregateVerifyCached.X86Depart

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


variable {short : Bool}

structure Outcome (l : Layout) (a s : Cpu) : Prop where
  abi : BlsXmd.X86_64.Returned a s
  answer : Answer l (stack a) (memory a) (memory s) (s.regs.get .rax)

def done (base : Address) (short : Bool) (s : Cpu) := execute finish (departing base short s)

theorem Ready.outcome (p : Entry l msg dst base fast auth a) (h : Ready l base short a s) :
    Outcome l a (done base short s) := by

  have z := h.exiting p
  obtain ⟨val,_,_,mem,_⟩ := return_effect _ z.live z.canonical
  refine ⟨z.abi,?_⟩
  unfold memory done
  rw [val,mem]
  exact h.answer

theorem close_pair (p : Entry l msg dst base fast auth a) (q : Entry l msg dst base fast right b)
    (h : Ready l base short a s) (j : Ready l base short b t)
    (same : a.regs.get .rsp = b.regs.get .rsp) :
    ∃ e, List.length e ≤ 10 ∧
      LinkedReplay (profileWrapperFamily fast base) auth s e (done base short s) ∧ LinkedReplay (profileWrapperFamily fast base) right t e (done base short t) ∧
      Outcome l a (done base short s) ∧ Outcome l b (done base short t) := by
  have i := h.answer.effect
  have k := j.answer.effect
  have x := h.exiting p
  have y := j.exiting q
  obtain ⟨e,left,rightRun,n⟩ := Wrapper.profile_return_paired fast
    (departing base short s) (departing base short t) (base := base) rfl rfl
    (p.image _ i) (q.image _ k) p.code q.code x.live y.live x.canonical y.canonical
    (by rw [x.stack,y.stack,same])
    (Wrapper.return_grants _ _ x.live (by rw [x.stack];exact p.restore))
    (Wrapper.return_grants _ _ y.live (by rw [y.stack];exact q.restore))
  refine ⟨_,?_,(h.depart p).append left,(j.depart q).append rightRun,h.outcome p,j.outcome q⟩
  rw [List.length_append,n]
  cases short <;> exact of_decide_eq_true rfl

#print axioms Ready.outcome
#print axioms close_pair

end Crypto.BlsFastAggregateVerifyCached.X86_64.Stages
