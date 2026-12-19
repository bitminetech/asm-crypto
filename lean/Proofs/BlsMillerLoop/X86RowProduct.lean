import Proofs.BlsMillerLoop.X86PointComplete
import Proofs.BlsMillerLoop.X86LineComplete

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

def productCost (add : Bool) := pointCost add + 3 + lineCost

theorem row_product {other : Cpu} {auth' : Authority} (a : Active start auth b k s) (d : Active other auth' b k t) (same : start.rip = other.rip)
    (g : Calls start auth b k s) (j : Calls other auth' b k t)
    (h : PointData start auth b k m s) (l : PointData other auth' b k n t)
    (sq : FieldData start auth b k m s) (sq' : FieldData other auth' b k n t)
    (pa : Pointers b s) (pd : Pointers b t)
    (ra : OnRow b left.length s) (rd : OnRow b left.length t)
    (pos : s.rip = start.rip + BitVec.ofNat 64 (rowSweep add).repeatAt)
    (pos' : t.rip = other.rip + BitVec.ofNat 64 (rowSweep add).repeatAt)
    (hs : Walk b (memory s) add left (r::right) f) (ht : Walk b (memory t) add left (r::right) f) :
    ∃ u w, ∃ es : List Event, es.length ≤ productCost add ∧
      Path start auth s es u ∧ Path other auth' t es w ∧
      Active start auth b k u ∧ Active other auth' b k w ∧
      Carried s u ∧ Carried t w ∧
      Impact b k (memory s) (memory u) ∧ Impact b k (memory t) (memory w) ∧
      u.rip = start.rip + BitVec.ofNat 64 (rowSweep add).bumpAt ∧
      w.rip = other.rip + BitVec.ofNat 64 (rowSweep add).bumpAt ∧
      Walk b (memory u) add (left ++ [r]) right f ∧
      Walk b (memory w) add (left ++ [r]) right f := by
  obtain ⟨x,y,front,limit,p1,p2,⟨ax,cx,ix,px,hx⟩,ay,cy,iy,py,hy⟩ :=
    point_complete a d same g j h l pa pd ra rd pos pos' hs ht
  obtain ⟨u,w,tail,small,r1,r2,au,aw,cu,cw,iu,iw,pu,pw,hu,hw⟩ :=
    line_complete ax ay same (g.after p1) (j.after p2)
      (sq.after p1 ix.outside) (sq'.after p2 iy.outside) (cx.pointers pa) (cy.pointers pd)
      px py hs.length hx hy hs ht
  refine ⟨u,w,_,?_,p1.append r1,p2.append r2,au,aw,cx.trans cu,cy.trans cw,
    ix.trans iu,iy.trans iw,?_,?_,hu,hw⟩
  · rw [List.length_append];exact Nat.add_le_add limit small
  · rw [pu];cases add <;> rfl
  · rw [pw];cases add <;> rfl

#print axioms row_product

end Crypto.BlsMillerLoop.X86_64
