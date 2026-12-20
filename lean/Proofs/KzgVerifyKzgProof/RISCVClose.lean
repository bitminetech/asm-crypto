import Proofs.KzgVerifyKzgProof.RISCVExit

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.VerifyKzgProof.RISCV64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

variable {v : Input} {l : Layout} {a s t : CPU} {base : Addr} {k : Stack}

open Crypto.RISCV64 (Access)
open Crypto.Poly1305.RISCV64 (CodeGrants reservedStack savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsHashToG2Point.RISCV64.Stages (retained_access)
open Crypto.KzgVerifyKzgProof.Image

variable {b : CPU}

variable {short : Route}

structure Outcome (l : Layout) (v : Input) (a s : CPU) : Prop where
  abi : BlsXmd.RISCV64.ABI a s
  pc : s.pc = a.reg 1
  answer : Answer l v (stack a) (memory a) (memory s) (s.reg 10#5)

def done (short : Route) (s : CPU) := returned (report short s)

theorem Closing.outcome (p : Entry l v base a) (h : Closing l v base short a s) :
    Outcome l v a (done short s) := by

  have z := h.exit p
  obtain ⟨val,_,mem⟩ := returned_effect (report short s)
  refine ⟨z.abi,z.returned_pc p.aligned,?_⟩
  unfold memory done
  rw [val,mem]
  have out : (report short s).reg 10#5 = BitVec.ofNat 64 short.toNat := by
    simp (config := {decide := true}) [report,Crypto.RISCV64.reg_put]
  rw [out]
  exact h.answer

theorem close_pair (p : Entry l v base a) (q : Entry l v base b)
    (h : Closing l v base short a s) (j : Closing l v base short b t)
    (same : a.reg 2#5 = b.reg 2#5) :
    ∃ e, List.length e = 16 ∧
      Replay base s e (done short s) ∧ Replay base t e (done short t) ∧
      Outcome l v a (done short s) ∧ Outcome l v b (done short t) := by
  have i := h.answer.effect
  have k := j.answer.effect
  have eq : s.reg 2#5 = t.reg 2#5 := by
    rw [h.sp,j.sp]
    simp only [stack,Stack.body,same]

  obtain ⟨e,n,left,right⟩ := report_return short h.pc j.pc eq (p.image _ i)
    (q.image _ k) (p.code _ i) (q.code _ k)
    (by rw [h.sp];exact fun v hit => retained_access i.access _ (p.restore v hit))
    (by rw [j.sp];exact fun v hit => retained_access k.access _ (q.restore v hit))
  exact ⟨e,n,left,right,h.outcome p,j.outcome q⟩

#print axioms Closing.outcome
#print axioms close_pair

end Crypto.Kzg.VerifyKzgProof.RISCV64.Stages
