import Proofs.BlsEthFastAggregateVerify.ARMExit

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsEthFastAggregateVerify.ARM64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)

variable {l : Layout} {msg : Input l.child.hash l.msg} {a s t : State} {base : Address} {k : Stack}

open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsHashToG2Point.ARM64.Stages (retained_write_all)
open Crypto.BlsEthFastAggregateVerify.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.child.hash DST} {b : State}

attribute [local irreducible] start checked


open Crypto.BlsHashToG2Point.ARM64 (returned)
variable {fast : Bool}

variable {short : Route}

structure Outcome (l : Layout) (fast : Bool) (a s : State) : Prop where
  abi : BlsXmd.ARM64.ProfileABI fast a s
  pc : s.pc = a.readReg64 .lr
  live : s.status = .Running
  answer : Answer l (stack a) (memory a) (memory s) (s.readReg64 .x0)

def done (short : Route) (s : State) := returned (report short s)

theorem Ready.outcome (p : Entry l msg dst base a) (h : Ready l base fast short a s) :
    Outcome l fast a (done short s) := by

  have z := h.exit p
  have u := z.unwind
  refine ⟨z.abi,u.pc,u.live,?_⟩
  unfold memory done
  rw [u.value,u.memory]
  exact h.answer

theorem close_pair (p : Entry l msg dst base a) (q : Entry l msg dst base b)
    (h : Ready l base fast short a s) (j : Ready l base fast short b t)
    (link : a.readReg64 .lr = b.readReg64 .lr)
    (same : a.sp = b.sp) :
    ∃ e, List.length e = 8 ∧
      LinkedExecution (imageAt base) s e (done short s) ∧ LinkedExecution (imageAt base) t e (done short t) ∧
      Outcome l fast a (done short s) ∧ Outcome l fast b (done short t) := by
  have i := h.answer.effect
  have k := j.answer.effect
  have eq : s.sp = t.sp := by
    rw [h.sp,j.sp]
    simp only [stack,Stack.body,same]

  have left := report_return short h.pc (p.image _ i) (h.exit p)
  have right := report_return short j.pc (q.image _ k) (j.exit q)
  rw [eq,link] at left
  exact ⟨_,rfl,left,right,h.outcome p,j.outcome q⟩

#print axioms Ready.outcome
#print axioms close_pair

end Crypto.BlsEthFastAggregateVerify.ARM64.Stages
