import Proofs.BlsMillerLoop.X86LatchStep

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

def roundCost (n : Nat) := bodyCost n + 3

theorem Engine.iteration {other : Cpu} {auth' : Authority} (a : Engine start auth b k m s) (d : Engine other auth' b k n t) (same : start.rip = other.rip)
    (pool : ParamData start auth b k m) (pool' : ParamData other auth' b k n)
    (pos : s.rip = start.rip + 1038#64) (pos' : t.rip = other.rip + 1038#64)
    (idx : Index i s) (idx' : Index i t) (hi : i ≤ 62) (vs : Holds b (memory s) v) (vt : Holds b (memory t) v) :
    ∃ u w, ∃ es : List Event, es.length ≤ roundCost b.count ∧
      Path start auth s es u ∧ Path other auth' t es w ∧
      Engine start auth b k m u ∧ Engine other auth' b k n w ∧
      Fixed s u ∧ Fixed t w ∧
      PassFrame b k (memory s) (memory u) ∧ PassFrame b k (memory t) (memory w) ∧
      u.rip = start.rip + BitVec.ofNat 64 (resumePC i) ∧
      w.rip = other.rip + BitVec.ofNat 64 (resumePC i) ∧
      Holds b (memory u) (round i v) ∧ Holds b (memory w) (round i v) ∧
      (i ≠ 0 → Index (i-1) u) ∧ (i ≠ 0 → Index (i-1) w) := by
  obtain ⟨x,y,front,limit,p,q,ax,ay,cx,cy,ix,iy,px,py,hx,hy,i1,i2⟩ :=
    a.body d same pool pool' pos pos' idx idx' hi vs vt
  obtain ⟨r1,au,cu,iu,hu⟩ := ax.latchStep px i1 hi hx
  obtain ⟨r2,aw,cw,iw,hw⟩ := ay.latchStep py i2 hi hy
  have eq : latchEvents x = latchEvents y := by
    exact latch_public (by rw [px,py,same]) ax.active.live ay.active.live
  rw [← eq] at r2
  refine ⟨_,_,_,?_,p.append r1,q.append r2,au,aw,cx.trans cu.regs,cy.trans cw.regs,
    ix.trans iu,iy.trans iw,cu.pc,cw.pc,hu,hw,cu.idx,cw.idx⟩
  rw [List.length_append]
  apply Nat.add_le_add limit
  exact (by decide : 2 ≤ 3)

#print axioms Engine.iteration

end Crypto.BlsMillerLoop.X86_64
