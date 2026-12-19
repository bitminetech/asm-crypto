import Proofs.BlsEthFastAggregateVerify.X86Exit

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


variable {short : Route}

structure Outcome (l : Layout) (a s : Cpu) : Prop where
  abi : BlsXmd.X86_64.Returned a s
  answer : Answer l (stack a) (memory a) (memory s) (s.regs.get .rax)

def done (short : Route) (s : Cpu) := execute finish (report short s)

theorem Ready.outcome (p : Entry l msg dst base fast auth a) (h : Ready l base short a s) :
    Outcome l a (done short s) := by

  have z := h.exit p
  obtain ⟨val,_,_,mem,_⟩ := return_effect _ z.live z.canonical
  refine ⟨z.abi,?_⟩
  unfold memory done
  rw [val,mem]
  exact h.answer

theorem close_pair (p : Entry l msg dst base fast auth a) (q : Entry l msg dst base fast auth b)
    (h : Ready l base short a s) (j : Ready l base short b t)
    (same : a.regs.get .rsp = b.regs.get .rsp) :
    ∃ e, List.length e = 9 ∧
      LinkedReplay (profileWrapperFamily fast base) auth s e (done short s) ∧ LinkedReplay (profileWrapperFamily fast base) auth t e (done short t) ∧
      Outcome l a (done short s) ∧ Outcome l b (done short t) := by
  have i := h.answer.effect
  have k := j.answer.effect
  have eq : s.regs.get .rsp = t.regs.get .rsp := by
    rw [h.sp,j.sp]
    simp only [stack,Stack.body,same]

  have x := h.exit p
  have y := j.exit q
  obtain ⟨e,n,left,right⟩ := report_return short h.pc j.pc eq (p.image _ i) (q.image _ k)
    p.code q.code x y
    (Wrapper.return_grants _ _ x.live (by rw [x.stack];exact p.restore))
    (Wrapper.return_grants _ _ y.live (by rw [y.stack];exact q.restore))
  exact ⟨e,n,left,right,h.outcome p,j.outcome q⟩

#print axioms Ready.outcome
#print axioms close_pair

end Crypto.BlsEthFastAggregateVerify.X86_64.Stages
