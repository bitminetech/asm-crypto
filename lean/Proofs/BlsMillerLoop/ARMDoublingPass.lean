import Proofs.BlsMillerLoop.ARMRunPass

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

def doublingCost (n : Nat) := 2 + squareCost + passCost false n

theorem Engine.doubling (a : Engine base b k m s) (d : Engine base b k n t)
    (pos : s.pc = base + 404#64) (pos' : t.pc = base + 404#64)
    (idx : Index i s) (idx' : Index i t) (hi : i ≤ 62)
    (vs : Holds b (memory s) v) (vt : Holds b (memory t) v) :
    ∃ u w, ∃ es : List InstructionObservation, es.length ≤ doublingCost b.count ∧
      Path base s es u ∧ Path base t es w ∧
      Engine base b k m u ∧ Engine base b k n w ∧
      Fixed s u ∧ Fixed t w ∧
      PassFrame b k (memory s) (memory u) ∧ PassFrame b k (memory t) (memory w) ∧
      u.pc = base + 528#64 ∧
      w.pc = base + 528#64 ∧
      Holds b (memory u) (pass false (if i = 62 then v else square v)) ∧ Holds b (memory w) (pass false (if i = 62 then v else square v)) ∧
      Index i u ∧ Index i w := by
  obtain ⟨x,y,front,limit,p,q,ax,ay,cx,cy,ix,iy,px,py,hx,hy⟩ :=
    round_square a.active d.active a.calls d.calls a.fields d.fields
      a.args.toPointers d.args.toPointers pos pos' idx idx' hi vs vt
  have first := a.after ax p cx.pass.fixed ix.passFrame
  have second := d.after ay q cy.pass.fixed iy.passFrame

  obtain ⟨u,w,tail,small,r1,r2,au,aw,cu,cw,iu,iw,pu,pw,hu,hw⟩ :=
    first.sweep (add := false) second px py hx hy
  refine ⟨u,w,_,?_,p.append r1,q.append r2,au,aw,
    (cx.pass.trans cu).fixed,(cy.pass.trans cw).fixed,
    ix.passFrame.trans iu,iy.passFrame.trans iw,
    pu,pw,hu,hw,idx.keep (cx.pass.trans cu),idx'.keep (cy.pass.trans cw)⟩
  rw [List.length_append]
  exact Nat.add_le_add limit small

#print axioms Engine.doubling

end Crypto.BlsMillerLoop.ARM64
