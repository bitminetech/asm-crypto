import Proofs.BlsFastVerify.RISCVSend

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3800000

namespace Crypto.BlsFastVerify.RISCV64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open EthLib.Cryptography.Bls.Signatures (DST)
open Crypto.RISCV64 (CPU Addr)

variable {l : Layout} {msg : Input l.hash l.msg} {dst : Input l.hash DST}
  {a b s t u w : CPU} {base : Addr} {k : Stack}
open Crypto.BlsHashToG2Point.RISCV64.Stages (retained_access)

theorem close_pair (p : Entry l msg dst base a) (q : Entry l msg dst base b)
    (h : Finished l msg base a s) (j : Finished l msg base b t)
    (fixed : BlsXmd.RISCV64.Plain a s) (other : BlsXmd.RISCV64.Plain b t)
    (same : a.reg 2#5 = b.reg 2#5) :
    ∃ e, List.length e = 15 ∧
      Replay base s e (returned s) ∧ Replay base t e (returned t) ∧
      Outcome l a (returned s) ∧ Outcome l b (returned t) := by
  have x := h.restore p fixed
  have y := j.restore q other
  have i := h.toProgress.effect p
  have k := j.toProgress.effect q
  have eq : s.reg 2#5 = t.reg 2#5 := by
    rw [h.active.stack,j.active.stack]
    simp only [stack,Stack.body,same]
  obtain ⟨e,n,left,right⟩ := Wrapper.finish_paired s t h.pc j.pc eq (p.image _ i)
    (q.image _ k) (p.code _ i) (q.code _ k)
    (by rw [h.active.stack];exact fun v hit => retained_access i.access _ (p.restore v hit))
    (by rw [j.active.stack];exact fun v hit => retained_access k.access _ (q.restore v hit))
  exact ⟨e,n,left,right,h.outcome p x,j.outcome q y⟩

#print axioms close_pair

end Crypto.BlsFastVerify.RISCV64.Stages
