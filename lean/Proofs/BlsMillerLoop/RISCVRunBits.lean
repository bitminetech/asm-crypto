import Proofs.BlsMillerLoop.RISCVIteration

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.RISCV64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.BlsMillerLoop.Image
open Crypto.RISCV64 (CPU Instruction)
open Crypto.BlsFp12CyclotomicPow.RISCV64 (execute scalar scalar_step Op)
open Crypto.BlsFp12CyclotomicPow.RISCV64 (copyCycle zeroCycle loop loopObservations observations DataGrants)
open Crypto.BlsFp12Conjugate (copyWords copiedRegion)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_canWrite)
open Crypto.BlsMiller (Allows)
open Crypto.RISCV64 (Branch reg_zero)
open Crypto.Keccak256 (byteLength)
open Crypto.RISCV64 (Addr)
open EthLib.Cryptography.Bls (Fp12)
variable {start : CPU} {s t : Crypto.RISCV64.CPU} {es : Trace} {b : Buffers} {k : Stack}
  {phase : Sweep} {i : Nat} {xs : List Pair}
variable {m n : Arm64.Memory} {site : Site} {v : BlsMillerLoop.State}
  {f : Fp12} {left right : List Row} {r : Row} {add : Bool}

theorem Engine.runBits {other : CPU} (a : Engine start b k m s) (d : Engine other b k n t) (same : start.pc = other.pc)
    (pos : s.pc = start.pc + 200#64) (pos' : t.pc = other.pc + 200#64)
    (idx : Index i s) (idx' : Index i t) (hi : i ≤ 62) (vs : Holds b (memory s) v) (vt : Holds b (memory t) v) :
    ∃ u w, ∃ es : Trace, es.length ≤ (i+1) * roundCost b.count ∧
      Path start s es u ∧ Path other t es w ∧
      Engine start b k m u ∧ Engine other b k n w ∧
      Fixed s u ∧ Fixed t w ∧
      PassFrame b k (memory s) (memory u) ∧ PassFrame b k (memory t) (memory w) ∧
      u.pc = start.pc + 354#64 ∧
      w.pc = other.pc + 354#64 ∧
      Holds b (memory u) (finishRounds i v) ∧ Holds b (memory w) (finishRounds i v) := by
  induction i generalizing s t v with
  | zero =>
    obtain ⟨u,w,events,limit,p,q,au,aw,cu,cw,iu,iw,pu,pw,hu,hw,_,_⟩ :=
      a.iteration d same pos pos' idx idx' hi vs vt
    rw [finish_zero_round,Nat.one_mul]
    exact ⟨u,w,events,limit,p,q,au,aw,cu,cw,iu,iw,pu,pw,hu,hw⟩
  | succ i ih =>
    obtain ⟨x,y,front,limit,p,q,ax,ay,cx,cy,ix,iy,px,py,hx,hy,i1,i2⟩ :=
      a.iteration d same pos pos' idx idx' hi vs vt
    have pc1 : x.pc = start.pc + 200#64 := by rw [px,resumePC,if_neg (Nat.succ_ne_zero _)]
    have pc2 : y.pc = other.pc + 200#64 := by rw [py,resumePC,if_neg (Nat.succ_ne_zero _)]
    obtain ⟨u,w,tail,small,r1,r2,au,aw,cu,cw,iu,iw,pu,pw,hu,hw⟩ :=
      ih ax ay pc1 pc2 (i1 (Nat.succ_ne_zero _)) (i2 (Nat.succ_ne_zero _)) (by omega) hx hy
    rw [finish_step hi]
    refine ⟨u,w,_,?_,p.append r1,q.append r2,au,aw,cx.trans cu,cy.trans cw,
      ix.trans iu,iy.trans iw,pu,pw,hu,hw⟩
    rw [List.length_append,Nat.succ_mul,Nat.add_comm _ (roundCost b.count)]
    exact Nat.add_le_add limit small

theorem Engine.runAll {other : CPU} (a : Engine start b k m s) (d : Engine other b k n t) (same : start.pc = other.pc)
    (pos : s.pc = start.pc + 200#64) (pos' : t.pc = other.pc + 200#64)
    (idx : Index 62 s) (idx' : Index 62 t)
    (vs : Holds b (memory s) (BlsMillerLoop.start xs))
    (vt : Holds b (memory t) (BlsMillerLoop.start xs)) :
    ∃ u w, ∃ es : Trace, es.length ≤ 63 * roundCost b.count ∧
      Path start s es u ∧ Path other t es w ∧
      Engine start b k m u ∧ Engine other b k n w ∧
      Fixed s u ∧ Fixed t w ∧
      PassFrame b k (memory s) (memory u) ∧ PassFrame b k (memory t) (memory w) ∧
      u.pc = start.pc + 354#64 ∧
      w.pc = other.pc + 354#64 ∧
      Holds b (memory u) (evaluate xs) ∧ Holds b (memory w) (evaluate xs) := by
  rw [← finish_start]
  exact a.runBits d same pos pos' idx idx' (Nat.le_refl _) vs vt

#print axioms Engine.runBits
#print axioms Engine.runAll

end Crypto.BlsMillerLoop.RISCV64
