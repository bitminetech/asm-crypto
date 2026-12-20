import Proofs.KzgVerifyKzgProof.RISCVClose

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

structure Bypass (l : Layout) (v : Input) (base : Address) (a s : CPU) : Prop where
  pc : s.pc = base + BitVec.ofNat 64 (Wrapper.epilogue .accepted)
  sp : s.reg 2#5 = (stack a).body
  saved : Unchanged (memory (start a)) (memory s) (stack a).localFrame
  answer : Answer l v (stack a) (memory a) (memory s) (s.reg 10#5)
  fixed : BlsXmd.RISCV64.Plain a s

theorem Bypass.exit (p : Entry l v base a) (h : Bypass l v base a s) :
    Exit a s := by

  refine ⟨spill_valid p.inputs.room,?_,spill_kept p.inputs.room p.capture h.saved,?_,?_⟩
  · exact h.sp
  · exact h.fixed.gp
  · exact h.fixed.tp

def unwind (s : CPU) := returned s

theorem Bypass.outcome (p : Entry l v base a) (h : Bypass l v base a s) :
    Outcome l v a (unwind s) := by

  have z := h.exit p
  obtain ⟨val,_,mem⟩ := returned_effect s
  refine ⟨z.abi,z.returned_pc p.aligned,?_⟩
  unfold memory unwind
  rw [val,mem]
  exact h.answer

theorem bypass_pair (p : Entry l v base a) (q : Entry l v base b)
    (h : Bypass l v base a s) (j : Bypass l v base b t)
    (same : a.reg 2#5 = b.reg 2#5) :
    ∃ e, List.length e = 15 ∧
      Replay base s e (unwind s) ∧ Replay base t e (unwind t) ∧
      Outcome l v a (unwind s) ∧ Outcome l v b (unwind t) := by
  have i := h.answer.effect
  have k := j.answer.effect
  have eq : s.reg 2#5 = t.reg 2#5 := by
    rw [h.sp,j.sp]
    simp only [stack,Stack.body,same]

  obtain ⟨e,n,left,right⟩ := Wrapper.finish_paired .accepted s t h.pc j.pc eq (p.image _ i)
    (q.image _ k) (p.code _ i) (q.code _ k)
    (by rw [h.sp];exact fun v hit => retained_access i.access _ (p.restore v hit))
    (by rw [j.sp];exact fun v hit => retained_access k.access _ (q.restore v hit))
  exact ⟨e,n,left,right,h.outcome p,j.outcome q⟩

#print axioms Bypass.exit
#print axioms Bypass.outcome
#print axioms bypass_pair

end Crypto.Kzg.VerifyKzgProof.RISCV64.Stages
