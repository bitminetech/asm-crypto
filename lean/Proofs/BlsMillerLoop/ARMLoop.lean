import Proofs.BlsMillerLoop.ARMSetupLoop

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

def loopCost (n : Nat) := initCost n + 63 * roundCost n

theorem Engine.loop (a : Engine base b k m s) (d : Engine base b k n t)
    (h : Seeding base b k xs 0 s) (g : Seeding base b k xs 0 t)
    (pool : ParamData base b k m s) (pool' : ParamData base b k n t) :
    ∃ u w, ∃ es : List InstructionObservation, es.length ≤ loopCost b.count ∧
      Path base s es u ∧ Path base t es w ∧
      Engine base b k m u ∧ Engine base b k n w ∧
      Fixed s u ∧ Fixed t w ∧
      PassFrame b k (memory s) (memory u) ∧ PassFrame b k (memory t) (memory w) ∧
      u.pc = base + 628#64 ∧
      w.pc = base + 628#64 ∧
      Holds b (memory u) (evaluate xs) ∧ Holds b (memory w) (evaluate xs) := by
  obtain ⟨x,y,front,limit,p,q,ax,ay,cx,cy,ix,iy,px,py,hx,hy,i1,i2⟩ :=
    a.setup d h g pool pool'
  obtain ⟨u,w,tail,small,r1,r2,au,aw,cu,cw,iu,iw,pu,pw,hu,hw⟩ :=
    ax.runAll ay px py i1 i2 hx hy
  refine ⟨u,w,_,?_,p.append r1,q.append r2,au,aw,cx.trans cu,cy.trans cw,
    ix.trans iu,iy.trans iw,pu,pw,hu,hw⟩
  rw [List.length_append]
  exact Nat.add_le_add limit small

#print axioms Engine.loop

end Crypto.BlsMillerLoop.ARM64
