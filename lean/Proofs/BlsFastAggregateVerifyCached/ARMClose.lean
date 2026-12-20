import Proofs.BlsFastAggregateVerifyCached.ARMDepart

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsFastAggregateVerifyCached.ARM64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : State} {base : Address} {k : Stack}

open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsHashToG2Point.ARM64.Stages (retained_write_all)
open Crypto.BlsFastAggregateVerifyCached.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : State}

attribute [local irreducible] start checked



variable {fast : Bool}

variable {short : Bool}

structure Outcome (l : Layout) (fast : Bool) (a s : State) : Prop where
  abi : BlsXmd.ARM64.ProfileABI fast a s
  pc : s.pc = a.readReg64 .lr
  live : s.status = .Running
  answer : Answer l (stack a) (memory a) (memory s) (s.readReg64 .x0)

def done (base : Address) (short : Bool) (s : State) := returned (departing base short s)

theorem Ready.outcome (p : Entry l msg dst base a) (h : Ready l base fast short a s) :
    Outcome l fast a (done base short s) := by

  have z := h.exiting p
  have u := z.unwind
  refine ⟨z.abi,?_,?_,?_⟩
  · unfold done
    rw [release_frame]
    exact u.pc
  · unfold done
    rw [release_frame]
    exact u.live
  unfold memory done
  rw [release_frame]
  rw [u.value,u.memory]
  exact h.answer

theorem close_pair (p : Entry l msg dst base a) (q : Entry l msg dst base b)
    (h : Ready l base fast short a s) (j : Ready l base fast short b t)
    (link : a.readReg64 .lr = b.readReg64 .lr)
    (same : a.sp = b.sp) :
    ∃ e, List.length e ≤ 10 ∧
      LinkedExecution (imageAt base) s e (done base short s) ∧ LinkedExecution (imageAt base) t e (done base short t) ∧
      Outcome l fast a (done base short s) ∧ Outcome l fast b (done base short t) := by
  have i := h.answer.effect
  have k := j.answer.effect
  have eq : s.sp = t.sp := by
    rw [h.sp,j.sp]
    simp only [stack,Stack.body,same]

  have left := (h.depart p).append (Wrapper.release (h.exiting p) rfl
    (p.image (departing base short s) i))
  have right := (j.depart q).append (Wrapper.release (j.exiting q) rfl
    (q.image (departing base short t) k))
  change LinkedExecution _ s (leaveEvents base s.sp short ++
    Wrapper.returnEvents (base+668#64) s.sp (a.readReg64 .lr)) _ at left
  change LinkedExecution _ t (leaveEvents base t.sp short ++
    Wrapper.returnEvents (base+668#64) t.sp (b.readReg64 .lr)) _ at right
  rw [eq,link] at left
  exact ⟨_,by cases short <;> exact of_decide_eq_true rfl,left,right,h.outcome p,j.outcome q⟩

#print axioms Ready.outcome
#print axioms close_pair

end Crypto.BlsFastAggregateVerifyCached.ARM64.Stages
