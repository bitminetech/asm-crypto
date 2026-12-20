import Proofs.BlsFastAggregateVerifyCached.X86HitPath

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.X86_64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsXmd.X86_64 (rd)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : Cpu} {base : Val} {k : Stack}

open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.BlsFastAggregateVerifyCached.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : Cpu} {fast : Bool} {auth right : Authority}

attribute [local irreducible] start checked


open EthLib.Cryptography.Bls (G1 Fp)
open Crypto.BlsXmd.X86_64 (rd Granted record)

variable {keys : KeyTable} {c d : Cache} {n i j : Nat} {tail : List Nat} {point : G1 Fp}

def hitTrace (base : Address) (bad : Bool) (t : Cpu) :=
  record t.rip hitGate (statusRows t) ++ if bad then [] else [(base+536#64,skipToAdd,[])]

theorem hit_length (base : Address) (bad : Bool) (t : Cpu) :
    (hitTrace base bad t).length ≤ 3 := by
  unfold hitTrace; rw [List.length_append]; cases bad <;> first | exact le_refl _ | exact Nat.le.step (Nat.le.refl)

variable (h : CompareAccess l msg dst base fast auth a) (g : LoopTop l msg base a keys n (i::tail) point c s) (ok : i < l.table.count)
  (z : AtProbe l msg base a n i (i::tail).length keys c s t) (used : (c i).hit (keys i)) (valid : ValidCache l.table.count c)

include h g ok z used valid in
theorem AtProbe.hit_run :
    Traverse fast base auth t (hitTrace base (keyRejected keys i) t) (hitResult base (keyRejected keys i) t) := by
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
  exact path.append (.wrapper (skip_replay _ pc z.hit_resident.live (h.entry.image (onHit t) effect)
    h.entry.code (h.entry.code.code 861 (by cases fast <;> decide +kernel)).1))

include h g ok z used valid in
theorem AtProbe.hit_pair {x y : Cpu} (q : CompareAccess l msg dst base fast right b)
    (u : LoopTop l msg base b keys n (i::tail) point d x) (other : AtProbe l msg base b n i (i::tail).length keys d x y)
    (hit : (d i).hit (keys i)) (good : ValidCache l.table.count d) :
    ∃ s' t' e, List.length e ≤ 3 ∧
      Traverse fast base auth t e s' ∧ Traverse fast base right y e t' ∧
      Resolved l msg base a n i (i::tail).length keys c point s' ∧
      Resolved l msg base b n i (i::tail).length keys d point t' := by
  have eq : hitTrace base (keyRejected keys i) t = hitTrace base (keyRejected keys i) y := by
    rw [hitTrace,hitTrace,statusRows,statusRows,z.hit_site used,other.hit_site hit,z.entry,other.entry]
  refine ⟨_,_,_,hit_length _ _ _,z.hit_run h g ok used valid,?_,
    z.resolved g ok used valid,other.resolved u ok hit good⟩
  rw [eq]
  exact other.hit_run q u ok hit good

#print axioms hit_length
#print axioms AtProbe.hit_run
#print axioms AtProbe.hit_pair

end Crypto.BlsFastAggregateVerifyCached.X86_64.Stages
