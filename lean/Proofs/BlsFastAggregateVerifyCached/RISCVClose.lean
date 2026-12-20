import Proofs.BlsFastAggregateVerifyCached.RISCVDepart

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsFastAggregateVerifyCached.RISCV64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : CPU} {base : Addr} {k : Stack}

open Crypto.RISCV64 (Access)
open Crypto.Poly1305.RISCV64 (CodeGrants reservedStack savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsHashToG2Point.RISCV64.Stages (retained_access)
open Crypto.BlsFastAggregateVerifyCached.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : CPU}

attribute [local irreducible] start checked


variable {short : Bool}

structure Outcome (l : Layout) (a s : CPU) : Prop where
  abi : BlsXmd.RISCV64.ABI a s
  pc : s.pc = a.reg 1
  answer : Answer l (stack a) (memory a) (memory s) (s.reg 10#5)

def done (base : Address) (short : Bool) (s : CPU) := returned (departing base short s)

theorem Ready.outcome (p : Entry l msg dst base a) (h : Ready l base short a s) :
    Outcome l a (done base short s) := by

  have z := h.exiting p
  obtain ⟨val,_,mem⟩ := returned_effect (departing base short s)
  refine ⟨z.abi,z.returned_pc p.aligned,?_⟩
  unfold memory done
  rw [val,mem]
  have out : (departing base short s).reg 10#5 = BitVec.ofNat 64 short.toNat := by
    simp (config := {decide := true}) [departing,report,CPU.reg,CPU.put]
  rw [out]
  exact h.answer

theorem close_pair (p : Entry l msg dst base a) (q : Entry l msg dst base b)
    (h : Ready l base short a s) (j : Ready l base short b t)
    (same : a.reg 2#5 = b.reg 2#5) :
    ∃ e, List.length e ≤ 17 ∧
      Replay base s e (done base short s) ∧ Replay base t e (done base short t) ∧
      Outcome l a (done base short s) ∧ Outcome l b (done base short t) := by
  have i := h.answer.effect
  have k := j.answer.effect
  have x := h.exiting p
  have y := j.exiting q
  obtain ⟨e,n,left,right⟩ := Wrapper.finish_paired (base := base)
    (departing base short s) (departing base short t) rfl rfl
    (by rw [x.stack,y.stack,same])
    (p.image _ i) (q.image _ k) (p.code _ i) (q.code _ k)
    (by rw [x.stack];exact fun v hit => retained_access i.access _ (p.restore v hit))
    (by rw [y.stack];exact fun v hit => retained_access k.access _ (q.restore v hit))
  refine ⟨_,?_,(h.depart p).append left,(j.depart q).append right,h.outcome p,j.outcome q⟩
  rw [List.length_append,n]
  cases short <;> exact of_decide_eq_true rfl

#print axioms Ready.outcome
#print axioms close_pair

end Crypto.BlsFastAggregateVerifyCached.RISCV64.Stages
