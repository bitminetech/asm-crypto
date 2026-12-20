import Proofs.BlsFastAggregateVerifyCached.ARMFollowing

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

variable (h : RoundAccess l msg dst base a)
  (z : Moved l msg base fast a n (tail.length+1) keys c point t)
  (progress : l.table.indices.drop n = tail)
  (length : n + tail.length = l.table.indices.length)

include h z in
theorem Moved.path : LinkedExecution (imageAt base) t (latchTrace t) (latched t) := by

  exact latch_path t z.pc (h.entry.image t z.data.effect) z.resident.live

include h z progress length in
theorem Moved.pair {y : State} (r : RoundAccess l msg dst base b)
    (other : Moved l msg base fast b n (tail.length+1) keys d point y)
    (same : a.sp = b.sp) :
    ∃ e, List.length e = 2 ∧ LinkedExecution (imageAt base) t e (latched t) ∧
      LinkedExecution (imageAt base) y e (latched y) ∧
      Following l msg base fast a keys n tail point c (latched t) ∧
      Following l msg base fast b keys n tail point d (latched y) := by
  refine ⟨_,rfl,z.path h,?_,z.follow h progress length,other.follow r progress length⟩

  have sp : (stack a).body = (stack b).body := by simp only [Stack.body,stack,same]
  have eq : latchTrace t = latchTrace y := by
    rw [latchTrace,latchTrace,z.pc,other.pc,z.resident.sp,other.resident.sp,sp,
      z.branch h length,other.branch r length]
  rw [eq]
  exact other.path r

theorem LoopTop.reject (g : LoopTop l msg base fast a keys n (i::tail) point c s)
    (v : l.table.Valid) (bad : ¬i < l.table.count) :
    Finished l msg base fast a keys none c (guarded s) := by
  refine .reject ?_ g.current.advance (p := point) ?_
  · rw [g.test v,if_neg bad];rfl
  · rw [guard_memory];exact g.data

theorem Resolved.reject (e : Resolved l msg base fast a n i j keys c point t)
    (bad : keyRejected keys i = true) :
    Finished l msg base fast a keys none (updated keys c i) t :=
  .reject (by rw [e.pos,if_pos bad]) e.resident e.data

#print axioms Moved.path
#print axioms Moved.pair
#print axioms LoopTop.reject
#print axioms Resolved.reject

end Crypto.BlsFastAggregateVerifyCached.ARM64.Stages
