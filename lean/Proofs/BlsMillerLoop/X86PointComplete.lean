import Proofs.BlsMillerLoop.X86PointCall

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

def rowSweep (add : Bool) := if add then Sweep.addition else Sweep.double

theorem point_complete {other : Cpu} {auth' : Authority} (a : Active start auth b k s) (d : Active other auth' b k t) (same : start.rip = other.rip)
    (g : Calls start auth b k s) (j : Calls other auth' b k t)
    (h : PointData start auth b k m s) (l : PointData other auth' b k n t)
    (pa : Pointers b s) (pd : Pointers b t)
    (ra : OnRow b left.length s) (rd : OnRow b left.length t)
    (pos : s.rip = start.rip + BitVec.ofNat 64 (rowSweep add).repeatAt)
    (pos' : t.rip = other.rip + BitVec.ofNat 64 (rowSweep add).repeatAt)
    (hs : Walk b (memory s) add left (r::right) f) (ht : Walk b (memory t) add left (r::right) f) :
    ∃ u w, ∃ es : List Event, es.length ≤ pointCost add + 3 ∧
      Path start auth s es u ∧ Path other auth' t es w ∧
      (Active start auth b k u ∧ Carried s u ∧ Impact b k (memory s) (memory u) ∧
        u.rip = start.rip + BitVec.ofNat 64 (lineSite add).beginAt ∧ Pending b (memory u) add left right r f) ∧
      (Active other auth' b k w ∧ Carried t w ∧ Impact b k (memory t) (memory w) ∧
        w.rip = other.rip + BitVec.ofNat 64 (lineSite add).beginAt ∧ Pending b (memory w) add left right r f) := by
  have atL : s.rip = start.rip + BitVec.ofNat 64 (pointSite add).beginAt := by
    rw [pos];cases add <;> rfl
  have atR : t.rip = other.rip + BitVec.ofNat 64 (pointSite add).beginAt := by
    rw [pos'];cases add <;> rfl
  obtain ⟨u,w,events,limit,r1,r2,⟨au,cu,iu,pu,hu⟩,aw,cw,iw,pw,hw⟩ :=
    point_call a d same g j h l pa pd ra rd atL atR hs ht
  exact ⟨u,w,events,Nat.le.step (Nat.le.step (Nat.le.step limit)),r1,r2,
    ⟨au,cu,iu,by rw [pu];cases add <;> rfl,hu⟩,
    aw,cw,iw,by rw [pw];cases add <;> rfl,hw⟩

#print axioms point_complete

end Crypto.BlsMillerLoop.X86_64
