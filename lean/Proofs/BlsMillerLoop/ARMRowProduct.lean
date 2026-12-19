import Proofs.BlsMillerLoop.ARMPointComplete
import Proofs.BlsMillerLoop.ARMLineComplete

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.ARM64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.BlsMillerLoop.Image
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.Poly1305.ARM64 (addImm)
open Crypto.BlsFp12Conjugate.ARM64 (pairSource pairTarget)
open Arm64 (Instr)
open Crypto.Poly1305.ARM64 (checkStraightLine)
open Crypto.BlsFp12CyclotomicPow.ARM64 (pairCopy zeroPair)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.BlsFp12Conjugate (copyWords copiedRegion)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_canWrite)
open Crypto.BlsMiller (Allows)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (decodeAt)
open Crypto.ARM64.Imported (instructionObservation)
open Arm64 (ConditionHolds)
open Crypto.ARM64.Imported (InstructionObservation allPerm_true_iff)
open EthLib.Cryptography.Bls (Fp12)
variable {base : Word} {s t : Arm64.State} {es : List InstructionObservation} {b : Buffers} {k : Stack}
  {phase : Sweep} {i : Nat} {xs : List Pair}
variable {m n : Arm64.Memory} {site : Site} {v : BlsMillerLoop.State}
  {f : Fp12} {left right : List Row} {r : Row} {add : Bool}

def productCost (add : Bool) := pointCost add + 3 + lineCost

theorem row_product (a : Active base b k s) (d : Active base b k t)
    (g : Calls base b k s) (j : Calls base b k t)
    (h : PointData base b k m s) (l : PointData base b k n t)
    (sq : FieldData base b k m s) (sq' : FieldData base b k n t)
    (pa : Pointers b s) (pd : Pointers b t)
    (ra : OnRow b left.length s) (rd : OnRow b left.length t)
    (pos : s.pc = base + BitVec.ofNat 64 (rowSweep add).repeatAt)
    (pos' : t.pc = base + BitVec.ofNat 64 (rowSweep add).repeatAt)
    (hs : Walk b (memory s) add left (r::right) f) (ht : Walk b (memory t) add left (r::right) f) :
    ∃ u w, ∃ es : List InstructionObservation, es.length ≤ productCost add ∧
      Path base s es u ∧ Path base t es w ∧
      Active base b k u ∧ Active base b k w ∧
      Carried s u ∧ Carried t w ∧
      Impact b k (memory s) (memory u) ∧ Impact b k (memory t) (memory w) ∧
      u.pc = base + BitVec.ofNat 64 (rowSweep add).bumpAt ∧
      w.pc = base + BitVec.ofNat 64 (rowSweep add).bumpAt ∧
      Walk b (memory u) add (left ++ [r]) right f ∧
      Walk b (memory w) add (left ++ [r]) right f := by
  obtain ⟨x,y,front,limit,p1,p2,⟨ax,cx,ix,px,hx⟩,ay,cy,iy,py,hy⟩ :=
    point_complete a d g j h l pa pd ra rd pos pos' hs ht
  obtain ⟨u,w,tail,small,r1,r2,au,aw,cu,cw,iu,iw,pu,pw,hu,hw⟩ :=
    line_complete ax ay (g.after p1) (j.after p2)
      (sq.after p1 ix.outside) (sq'.after p2 iy.outside) (cx.pointers pa) (cy.pointers pd)
      px py hs.length hx hy hs ht
  refine ⟨u,w,_,?_,p1.append r1,p2.append r2,au,aw,cx.trans cu,cy.trans cw,
    ix.trans iu,iy.trans iw,?_,?_,hu,hw⟩
  · rw [List.length_append];exact Nat.add_le_add limit small
  · rw [pu];cases add <;> rfl
  · rw [pw];cases add <;> rfl

#print axioms row_product

end Crypto.BlsMillerLoop.ARM64
