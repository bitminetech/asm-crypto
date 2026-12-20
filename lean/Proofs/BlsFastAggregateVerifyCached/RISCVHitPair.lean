import Proofs.BlsFastAggregateVerifyCached.RISCVHitPath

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
variable {keys : KeyTable} {c d : Cache} {n i : Nat} {tail : List Nat} {point : G1 Fp}

def hitTrace (base : Address) (bad : Bool) (t : CPU) :=
  hitLog t ++ if bad then [] else [[Access.fetch (base+264#64) 2]]

theorem hit_length (base : Address) (bad : Bool) (t : CPU) :
    (hitTrace base bad t).length ≤ 4 := by
  unfold hitTrace; rw [List.length_append]; cases bad <;> first | exact le_refl _ | exact Nat.le.step (Nat.le.refl)

variable (h : CompareAccess l msg dst base a) (g : LoopTop l msg base a keys n (i::tail) point c s) (ok : i < l.table.count)
  (z : AtProbe l msg base a n i (i::tail).length keys c s t) (used : (c i).hit (keys i)) (valid : ValidCache l.table.count c)

include h g ok z used valid in
theorem AtProbe.hit_run :
    Replay base t (hitTrace base (keyRejected keys i) t) (hitResult base (keyRejected keys i) t) := by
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
  exact path.append (skip_replay _ pc (h.entry.image (onHit t) effect) (h.entry.code (onHit t) effect))

include h g ok z used valid in
theorem AtProbe.hit_pair {x y : CPU} (q : CompareAccess l msg dst base b)
    (u : LoopTop l msg base b keys n (i::tail) point d x) (other : AtProbe l msg base b n i (i::tail).length keys d x y)
    (hit : (d i).hit (keys i)) (good : ValidCache l.table.count d) :
    ∃ s' t' e, List.length e ≤ 4 ∧
      Replay base t e s' ∧ Replay base y e t' ∧
      Resolved l msg base a n i (i::tail).length keys c point s' ∧
      Resolved l msg base b n i (i::tail).length keys d point t' := by
  have eq : hitTrace base (keyRejected keys i) t = hitTrace base (keyRejected keys i) y := by
    have eq26 : t.reg 26 = y.reg 26 := z.entry.trans other.entry.symm
    rw [hitTrace,hitTrace,hitLog,hitLog,z.hit_site used,other.hit_site hit,eq26]
  refine ⟨_,_,_,hit_length _ _ _,z.hit_run h g ok used valid,?_,
    z.resolved g ok used valid,other.resolved u ok hit good⟩
  rw [eq]
  exact other.hit_run q u ok hit good

#print axioms hit_length
#print axioms AtProbe.hit_run
#print axioms AtProbe.hit_pair

end Crypto.BlsFastAggregateVerifyCached.RISCV64.Stages
