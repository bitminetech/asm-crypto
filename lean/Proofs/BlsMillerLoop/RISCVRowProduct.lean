import Proofs.BlsMillerLoop.RISCVPointComplete
import Proofs.BlsMillerLoop.RISCVLineComplete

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

def productCost (add : Bool) := pointCost add + 3 + lineCost

theorem row_product {other : CPU} (a : Active start b k s) (d : Active other b k t) (same : start.pc = other.pc)
    (g : Calls start b k s) (j : Calls other b k t)
    (h : PointData start b k m s) (l : PointData other b k n t)
    (sq : FieldData start b k m s) (sq' : FieldData other b k n t)
    (pa : Pointers b s) (pd : Pointers b t)
    (ra : OnRow b left.length s) (rd : OnRow b left.length t)
    (pos : s.pc = start.pc + BitVec.ofNat 64 (rowSweep add).repeatAt)
    (pos' : t.pc = other.pc + BitVec.ofNat 64 (rowSweep add).repeatAt)
    (mode : Mode add s) (mode' : Mode add t)
    (hs : Walk b (memory s) add left (r::right) f) (ht : Walk b (memory t) add left (r::right) f) :
    ∃ u w, ∃ es : Trace, es.length ≤ productCost add ∧
      Path start s es u ∧ Path other t es w ∧
      Active start b k u ∧ Active other b k w ∧
      Carried s u ∧ Carried t w ∧
      Impact b k (memory s) (memory u) ∧ Impact b k (memory t) (memory w) ∧
      u.pc = start.pc + BitVec.ofNat 64 (rowSweep add).bumpAt ∧
      w.pc = other.pc + BitVec.ofNat 64 (rowSweep add).bumpAt ∧
      Walk b (memory u) add (left ++ [r]) right f ∧
      Walk b (memory w) add (left ++ [r]) right f := by
  obtain ⟨x,y,front,limit,p1,p2,⟨ax,cx,ix,px,hx⟩,ay,cy,iy,py,hy⟩ :=
    point_complete a d same g j h l pa pd ra rd pos pos' mode mode' hs ht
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

end Crypto.BlsMillerLoop.RISCV64
