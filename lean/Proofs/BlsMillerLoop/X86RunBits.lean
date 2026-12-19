import Proofs.BlsMillerLoop.X86Iteration

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.X86_64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.BlsMillerLoop.Image
open X86
open Crypto.BlsFp12Conjugate.X86_64 (src dst)
open Crypto.ChaCha20.X86_64 (fromReg execute)
open Crypto.BlsFp12CyclotomicPow.X86_64 (clear)
open Crypto.BlsFp12CyclotomicPow.X86_64 (copyOneWord zeroWord observations Grants)
open Crypto.Baseline (Authority)
open Crypto.BlsFp12Conjugate (copyWords copiedRegion)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_canWrite)
open Crypto.BlsMiller (Allows)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsG2Double.X86_64 (FeatureProfile)

open Crypto.Keccak256 (byteLength)
open Crypto.BlsFp12CyclotomicPow.X86_64 (observed)
open Crypto.X86_64 (Event)
open Crypto.ARM64.Imported (read8_of_cell)
variable [FeatureProfile]
open EthLib.Cryptography.Bls (Fp12)
open Crypto.BlsFp6Mul.X86_64 (restrict)
variable {start : Cpu} {auth : Authority} {s t : X86.Cpu} {es : List Event} {b : Buffers} {k : Stack}
  {phase : Sweep} {i : Nat} {xs : List Pair}
variable {m n : Arm64.Memory} {site : Site} {v : BlsMillerLoop.State}
  {f : Fp12} {left right : List Row} {r : Row} {add : Bool}

theorem Engine.runBits {other : Cpu} {auth' : Authority} (a : Engine start auth b k m s) (d : Engine other auth' b k n t) (same : start.rip = other.rip)
    (pool : ParamData start auth b k m) (pool' : ParamData other auth' b k n)
    (pos : s.rip = start.rip + 1038#64) (pos' : t.rip = other.rip + 1038#64)
    (idx : Index i s) (idx' : Index i t) (hi : i ≤ 62) (vs : Holds b (memory s) v) (vt : Holds b (memory t) v) :
    ∃ u w, ∃ es : List Event, es.length ≤ (i+1) * roundCost b.count ∧
      Path start auth s es u ∧ Path other auth' t es w ∧
      Engine start auth b k m u ∧ Engine other auth' b k n w ∧
      Fixed s u ∧ Fixed t w ∧
      PassFrame b k (memory s) (memory u) ∧ PassFrame b k (memory t) (memory w) ∧
      u.rip = start.rip + 1285#64 ∧
      w.rip = other.rip + 1285#64 ∧
      Holds b (memory u) (finishRounds i v) ∧ Holds b (memory w) (finishRounds i v) := by
  induction i generalizing s t v with
  | zero =>
    obtain ⟨u,w,events,limit,p,q,au,aw,cu,cw,iu,iw,pu,pw,hu,hw,_,_⟩ :=
      a.iteration d same pool pool' pos pos' idx idx' hi vs vt
    rw [finish_zero_round,Nat.one_mul]
    exact ⟨u,w,events,limit,p,q,au,aw,cu,cw,iu,iw,pu,pw,hu,hw⟩
  | succ i ih =>
    obtain ⟨x,y,front,limit,p,q,ax,ay,cx,cy,ix,iy,px,py,hx,hy,i1,i2⟩ :=
      a.iteration d same pool pool' pos pos' idx idx' hi vs vt
    have pc1 : x.rip = start.rip + 1038#64 := by rw [px,resumePC,if_neg (Nat.succ_ne_zero _)]
    have pc2 : y.rip = other.rip + 1038#64 := by rw [py,resumePC,if_neg (Nat.succ_ne_zero _)]
    obtain ⟨u,w,tail,small,r1,r2,au,aw,cu,cw,iu,iw,pu,pw,hu,hw⟩ :=
      ih ax ay pc1 pc2 (i1 (Nat.succ_ne_zero _)) (i2 (Nat.succ_ne_zero _)) (by omega) hx hy
    rw [finish_step hi]
    refine ⟨u,w,_,?_,p.append r1,q.append r2,au,aw,cx.trans cu,cy.trans cw,
      ix.trans iu,iy.trans iw,pu,pw,hu,hw⟩
    rw [List.length_append,Nat.succ_mul,Nat.add_comm _ (roundCost b.count)]
    exact Nat.add_le_add limit small

theorem Engine.runAll {other : Cpu} {auth' : Authority} (a : Engine start auth b k m s) (d : Engine other auth' b k n t) (same : start.rip = other.rip)
    (pool : ParamData start auth b k m) (pool' : ParamData other auth' b k n)
    (pos : s.rip = start.rip + 1038#64) (pos' : t.rip = other.rip + 1038#64)
    (idx : Index 62 s) (idx' : Index 62 t)
    (vs : Holds b (memory s) (BlsMillerLoop.start xs))
    (vt : Holds b (memory t) (BlsMillerLoop.start xs)) :
    ∃ u w, ∃ es : List Event, es.length ≤ 63 * roundCost b.count ∧
      Path start auth s es u ∧ Path other auth' t es w ∧
      Engine start auth b k m u ∧ Engine other auth' b k n w ∧
      Fixed s u ∧ Fixed t w ∧
      PassFrame b k (memory s) (memory u) ∧ PassFrame b k (memory t) (memory w) ∧
      u.rip = start.rip + 1285#64 ∧
      w.rip = other.rip + 1285#64 ∧
      Holds b (memory u) (evaluate xs) ∧ Holds b (memory w) (evaluate xs) := by
  rw [← finish_start]
  exact a.runBits d same pool pool' pos pos' idx idx' (Nat.le_refl _) vs vt

#print axioms Engine.runBits
#print axioms Engine.runAll

end Crypto.BlsMillerLoop.X86_64
