import Proofs.BlsFastAggregateVerifyCached.ARMPublishGate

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

open Publish (commit commitTrace store_events store_bound)
variable (h : WriteAccess l msg dst base a) (hi : l.table.reads i)
    (z : Validated l msg base fast a n i j keys c point t) (miss : ¬(c i).hit (keys i))

include h hi z miss in
theorem Validated.write_pair {y : State} (q : WriteAccess l msg dst base b)
    (other : Validated l msg base fast b n i j keys d point y)
    (cold : ¬(d i).hit (keys i)) (valid : ValidCache l.table.count c)
    (good : ValidCache l.table.count d) (same : a.sp = b.sp) :
    ∃ s' t' e, List.length e ≤ 29 ∧
      LinkedExecution (imageAt base) t e s' ∧ LinkedExecution (imageAt base) y e t' ∧
      Resolved l msg base fast a n i j keys c point s' ∧ Resolved l msg base fast b n i j keys d point t' := by
  have lft := z.published h hi miss
  have rgt := other.published q hi cold
  have sp : (stack a).body = (stack b).body := by simp only [Stack.body,stack,same]
  have eq : commitTrace t = commitTrace y := by
    rw [store_events (h.entry.inputs.writes hi) z.located z.resident.sp (z.access h hi),
      store_events (q.entry.inputs.writes hi) other.located other.resident.sp (other.access q hi),
      z.pc,other.pc,z.status,other.status,sp]
  have tailEq : hitEvents (commit t) 132 = hitEvents (commit y) 132 := by
    rw [hitEvents,hitEvents,lft.to_add hi valid,rgt.to_add hi good,lft.pos,rgt.pos,
      lft.resident.sp,rgt.resident.sp,sp,lft.entry,rgt.entry]
  refine ⟨_,_,_,?_,(z.publish h hi).append (lft.gate h hi),?_,
    lft.resolve hi valid,rgt.resolve hi good⟩
  · rw [List.length_append]
    exact Nat.add_le_add (store_bound t) (show (hitEvents (commit t) 132).length ≤ 3 from le_refl _)
  · rw [eq,tailEq]
    exact (other.publish q hi).append (rgt.gate q hi)

#print axioms Validated.write_pair

end Crypto.BlsFastAggregateVerifyCached.ARM64.Stages
