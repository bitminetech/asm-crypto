import Proofs.BlsFastAggregateVerifyCached.ARMMoved

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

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


open EthLib.Cryptography.Bls (G1 Fp)
open Wrapper (hinted)
variable {fast : Bool}

variable {keys : KeyTable} {c d : Cache} {n i j : Nat} {tail : List Nat} {point : G1 Fp}

open Shift
variable {q : G1 Fp}

variable (h : ShiftAccess l msg dst base a) (v : Space l (stack a) msg dst)
  (z : Added l msg base fast a n i j keys c point q t)

include h v z in
theorem Added.move_path : LinkedExecution (imageAt base) t (moveTrace t) (moved t) :=
  Shift.move_path t base (h.entry.image t z.data.effect) z.pc z.resident.live (z.copying h v)

include h v z in
theorem Added.move_pair {y : State} (rightSide : ShiftAccess l msg dst base b) (w : Space l (stack b) msg dst)
    (other : Added l msg base fast b n i j keys d point q y) (same : a.sp = b.sp) :
    ∃ e, List.length e = 39 ∧ LinkedExecution (imageAt base) t e (Shift.moved t) ∧
      LinkedExecution (imageAt base) y e (Shift.moved y) ∧
      Moved l msg base fast a (n+1) j keys (updated keys c i) (G1.add point q) (Shift.moved t) ∧
      Moved l msg base fast b (n+1) j keys (updated keys d i) (G1.add point q) (Shift.moved y) := by
  have sp : (stack a).body = (stack b).body := by simp only [Stack.body,stack,same]
  have eq := z.resident.sp.trans (sp.trans other.resident.sp.symm)
  obtain ⟨events,len⟩ := move_public t y (z.copying h v) (other.copying rightSide w)
    (z.pc.trans other.pc.symm) eq
  refine ⟨_,len,z.move_path h v,?_,z.shift h v,other.shift rightSide w⟩
  rw [events]
  exact other.move_path rightSide w

#print axioms Added.move_path
#print axioms Added.move_pair

end Crypto.BlsFastAggregateVerifyCached.ARM64.Stages
