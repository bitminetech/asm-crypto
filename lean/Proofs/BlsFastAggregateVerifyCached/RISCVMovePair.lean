import Proofs.BlsFastAggregateVerifyCached.RISCVMoved

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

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


open EthLib.Cryptography.Bls (G1 Fp)
variable {keys : KeyTable} {c d : Cache} {n i j : Nat} {tail : List Nat} {point : G1 Fp}

open Shift
variable {q : G1 Fp}

variable (h : ShiftAccess l msg dst base a) (v : Space l (stack a) msg dst)
  (z : Added l msg base a n i j keys c point q t)

include h v z in
theorem Added.move_path : Replay base t (moveTrace t) (moved t) := by
  have eff := z.data.effect
  apply Shift.move_path t base (h.entry.image t eff) (h.entry.code t eff) z.pc _ (z.copying v)
  rw [show t.reg 2 = _ from z.resident.sp]
  exact fun k hk => ⟨retained_access eff.access _ (h.sumRead k hk),retained_access eff.access _ (h.sumWrite k hk)⟩

include h v z in
theorem Added.move_pair {y : CPU} (rightSide : ShiftAccess l msg dst base b) (w : Space l (stack b) msg dst)
    (other : Added l msg base b n i j keys d point q y) (same : a.reg 2#5 = b.reg 2#5) :
    ∃ e, List.length e = 93 ∧ Replay base t e (Shift.moved t) ∧
      Replay base y e (Shift.moved y) ∧
      Moved l msg base a (n+1) j keys (updated keys c i) (G1.add point q) (Shift.moved t) ∧
      Moved l msg base b (n+1) j keys (updated keys d i) (G1.add point q) (Shift.moved y) := by
  have sp : (stack a).body = (stack b).body := by simp only [Stack.body,stack,same]
  have eq := z.resident.sp.trans (sp.trans other.resident.sp.symm)
  obtain ⟨events,len⟩ := move_public t y (z.copying v) (other.copying w)
    (z.pc.trans other.pc.symm) eq
  refine ⟨_,len,z.move_path h v,?_,z.shift v,other.shift w⟩
  rw [events]
  exact other.move_path rightSide w

#print axioms Added.move_path
#print axioms Added.move_pair

end Crypto.BlsFastAggregateVerifyCached.RISCV64.Stages
