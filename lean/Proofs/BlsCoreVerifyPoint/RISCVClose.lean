import Proofs.BlsCoreVerifyPoint.RISCVExit

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsCoreVerifyPoint.RISCV64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsCoreVerifyPoint.RISCV64.Wrapper (updated writeDest writeNext writeOffset writtenValue)
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : CPU} {base : Addr} {k : Stack}

open Crypto.RISCV64 (Access)
open Crypto.Poly1305.RISCV64 (CodeGrants reservedStack savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsHashToG2Point.RISCV64.Stages (retained_access)
open Crypto.BlsCoreVerifyPoint.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : CPU}


open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.BlsSkToPk (Literals install)

variable {c : Chunk}

theorem close_pair (p : Entry l msg dst base a) (q : Entry l msg dst base b)
    (h : AtExit l msg base a s) (j : AtExit l msg base b t)
    (fixed : BlsXmd.RISCV64.Plain a s) (other : BlsXmd.RISCV64.Plain b t)
    (same : a.reg 2#5 = b.reg 2#5) :
    ∃ e, List.length e = 15 ∧
      Replay base s e (returned s) ∧ Replay base t e (returned t) ∧
      Outcome l a (returned s) ∧ Outcome l b (returned t) := by
  have x := h.restore p fixed
  have y := j.restore q other
  have i := h.1.effect p
  have k := j.1.effect q
  have eq : s.reg 2#5 = t.reg 2#5 := by
    rw [h.1.regs.stack,j.1.regs.stack]
    simp only [stack,Stack.body,same]
  obtain ⟨e,n,left,right⟩ := Wrapper.finish_paired s t h.1.pc j.1.pc eq (p.image _ i)
    (q.image _ k) (p.code _ i) (q.code _ k)
    (by rw [h.1.regs.stack];exact fun v hit => retained_access i.access _ (p.restore v hit))
    (by rw [j.1.regs.stack];exact fun v hit => retained_access k.access _ (q.restore v hit))
  exact ⟨e,n,left,right,h.outcome p x,j.outcome q y⟩

#print axioms close_pair

end Crypto.BlsCoreVerifyPoint.RISCV64.Stages
