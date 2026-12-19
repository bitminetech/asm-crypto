import Proofs.KzgVerifyImpl.RISCVEntry

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.VerifyImpl.RISCV64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

variable {l : Layout} {a s t : CPU} {base : Addr} {k : Stack}

open Crypto.RISCV64 (Access)
open Crypto.Poly1305.RISCV64 (CodeGrants reservedStack savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsHashToG2Point.RISCV64.Stages (retained_access)
open Crypto.KzgVerifyImpl.Image

variable {arg : Input} {b : CPU}

theorem AtExit.restore (p : Entry l arg base a) (h : AtExit l arg base a s)
    (fixed : BlsXmd.RISCV64.Plain a s) : Exit a s :=
  ⟨spill_valid p.space,h.1.regs.stack,spill_kept p.space p.capture h.1.trail,
    fixed.gp,fixed.tp⟩

structure Outcome (l : Layout) (arg : Input) (a s : CPU) : Prop where
  abi : BlsXmd.RISCV64.ABI a s
  pc : s.pc = a.reg 1
  result : Result l (memory s) arg
  effect : Effect l (stack a) (memory a) (memory s)

theorem AtExit.outcome (p : Entry l arg base a) (h : AtExit l arg base a s)
    (z : Exit a s) : Outcome l arg a (returned s) := by
  have eq : memory (returned s) = memory s := by
    exact (returned_effect s).2.2
  exact ⟨z.abi,z.returned_pc p.aligned,by rw [eq];exact h.2,by rw [eq];exact h.1.effect p⟩

theorem close_pair (p : Entry l arg base a) (q : Entry l arg base b)
    (h : AtExit l arg base a s) (j : AtExit l arg base b t)
    (fixed : BlsXmd.RISCV64.Plain a s) (other : BlsXmd.RISCV64.Plain b t)
    (same : a.reg 2#5 = b.reg 2#5) :
    ∃ e, List.length e = 15 ∧
      Replay base s e (returned s) ∧ Replay base t e (returned t) ∧
      Outcome l arg a (returned s) ∧ Outcome l arg b (returned t) := by
  have x := h.restore p fixed
  have y := j.restore q other
  have i := h.1.effect p
  have k := j.1.effect q
  have eq : s.reg 2#5 = t.reg 2#5 := by
    rw [h.1.regs.stack,j.1.regs.stack]
    simp only [stack,Stack.body,same]
  obtain ⟨e,n,left,right⟩ := finish_paired s t h.1.pc j.1.pc eq (p.image _ i)
    (q.image _ k) (p.code _ i) (q.code _ k)
    (by rw [h.1.regs.stack];exact fun v hit => retained_access i.access _ (p.restore v hit))
    (by rw [j.1.regs.stack];exact fun v hit => retained_access k.access _ (q.restore v hit))
  exact ⟨e,n,left,right,h.outcome p x,j.outcome q y⟩

#print axioms AtExit.restore
#print axioms AtExit.outcome
#print axioms close_pair

end Crypto.Kzg.VerifyImpl.RISCV64.Stages
