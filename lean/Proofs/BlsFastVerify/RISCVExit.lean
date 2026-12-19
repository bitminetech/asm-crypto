import Proofs.BlsFastVerify.RISCVPath
import Proofs.BlsFastVerify.RISCVRelease
import Proofs.BlsCoreVerify.RISCVExit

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
open Crypto.BlsCoreVerify (wire publicKey)
set_option backward.isDefEq.respectTransparency true

theorem Progress.effect {off : Nat} (h : Progress l msg base a s off)
    (p : Entry l msg dst base a) :
    Effect l (stack a) (memory a) (memory s) :=
  p.effect.trans h.trail.toEffect

theorem Finished.restore (p : Entry l msg dst base a) (h : Finished l msg base a s)
    (fixed : BlsXmd.RISCV64.Plain a s) : Exit a s :=
  ⟨spill_valid p.inputs.room,h.active.stack,spill_kept p.inputs.room p.capture h.trail,
    fixed.gp,fixed.tp⟩

structure Outcome (l : Layout) (a s : CPU) : Prop where
  abi : BlsXmd.RISCV64.ABI a s
  pc : s.pc = a.reg 1
  result : Answer l (stack a) (memory a) (memory s)
  effect : Effect l (stack a) (memory a) (memory s)

theorem Finished.outcome (p : Entry l msg dst base a) (h : Finished l msg base a s)
    (z : Exit a s) : Outcome l a (returned s) := by
  have eq : memory (returned s) = memory s := by
    exact (returned_effect s).2.2
  exact ⟨z.abi,z.returned_pc p.aligned,by rw [eq];exact h.answer,by rw [eq];exact h.toProgress.effect p⟩

#print axioms Progress.effect
#print axioms Finished.restore
#print axioms Finished.outcome

end Crypto.BlsFastVerify.RISCV64.Stages
