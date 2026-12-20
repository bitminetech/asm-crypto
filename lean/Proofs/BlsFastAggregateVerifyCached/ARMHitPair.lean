import Proofs.BlsFastAggregateVerifyCached.ARMHitPath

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

def hitTrace (base : Address) (bad : Bool) (t : State) :=
  hitEvents t 264 ++ if bad then [] else [⟨base+404#64,base+536#64,t.sp,t.sp,[]⟩]

theorem hit_length (base : Address) (bad : Bool) (t : State) :
    (hitTrace base bad t).length ≤ 4 := by
  unfold hitTrace; rw [List.length_append]; cases bad <;> first | exact le_refl _ | exact Nat.le.step (Nat.le.refl)

variable (h : CompareAccess l msg dst base a) (g : LoopTop l msg base fast a keys n (i::tail) point c s) (ok : i < l.table.count)
  (z : AtProbe l msg base fast a n i (i::tail).length keys c s t) (used : (c i).hit (keys i)) (valid : ValidCache l.table.count c)

include h g ok z used valid in
theorem AtProbe.hit_run :
    LinkedExecution (imageAt base) t (hitTrace base (keyRejected keys i) t) (hitResult base (keyRejected keys i) t) := by
  have path := z.hit_path h g ok used
  have pc := z.hit_pc g ok used valid
  have effect := g.data.effect
  rw [← z.mem] at effect
  unfold hitTrace hitResult
  by_cases bad : keyRejected keys i = true
  · rw [if_pos bad,if_pos bad,List.append_nil]
    exact path
  rw [if_neg bad] at pc
  rw [if_neg bad,if_neg bad]
  exact path.append (skip_replay _ pc (h.entry.image (onHit 264 t) effect) z.hit_resident.live)

include h g ok z used valid in
theorem AtProbe.hit_pair {x y : State} (q : CompareAccess l msg dst base b)
    (u : LoopTop l msg base fast b keys n (i::tail) point d x) (other : AtProbe l msg base fast b n i (i::tail).length keys d x y)
    (hit : (d i).hit (keys i)) (good : ValidCache l.table.count d) (same : a.sp = b.sp) :
    ∃ s' t' e, List.length e ≤ 4 ∧
      LinkedExecution (imageAt base) t e s' ∧ LinkedExecution (imageAt base) y e t' ∧
      Resolved l msg base fast a n i (i::tail).length keys c point s' ∧
      Resolved l msg base fast b n i (i::tail).length keys d point t' := by
  have eq : hitTrace base (keyRejected keys i) t = hitTrace base (keyRejected keys i) y := by
    have stackEq : (stack a).body = (stack b).body := by simp only [Stack.body,stack,same]
    rw [hitTrace,hitTrace,hitEvents,hitEvents,z.hit_pc g ok used valid,other.hit_pc u ok hit good,
      z.hit_site used,other.hit_site hit,z.resident.sp,other.resident.sp,stackEq,z.entry,other.entry]
  refine ⟨_,_,_,hit_length _ _ _,z.hit_run h g ok used valid,?_,
    z.resolved g ok used valid,other.resolved u ok hit good⟩
  rw [eq]
  exact other.hit_run q u ok hit good

#print axioms hit_length
#print axioms AtProbe.hit_run
#print axioms AtProbe.hit_pair

end Crypto.BlsFastAggregateVerifyCached.ARM64.Stages
