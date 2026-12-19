import Proofs.BlsMillerLoop.ARMPointCall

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

def rowSweep (add : Bool) := if add then Sweep.addition else Sweep.double

theorem point_complete (a : Active base b k s) (d : Active base b k t)
    (g : Calls base b k s) (j : Calls base b k t)
    (h : PointData base b k m s) (l : PointData base b k n t)
    (pa : Pointers b s) (pd : Pointers b t)
    (ra : OnRow b left.length s) (rd : OnRow b left.length t)
    (pos : s.pc = base + BitVec.ofNat 64 (rowSweep add).repeatAt)
    (pos' : t.pc = base + BitVec.ofNat 64 (rowSweep add).repeatAt)
    (hs : Walk b (memory s) add left (r::right) f) (ht : Walk b (memory t) add left (r::right) f) :
    ∃ u w, ∃ es : List InstructionObservation, es.length ≤ pointCost add + 3 ∧
      Path base s es u ∧ Path base t es w ∧
      (Active base b k u ∧ Carried s u ∧ Impact b k (memory s) (memory u) ∧
        u.pc = base + BitVec.ofNat 64 (lineSite add).beginAt ∧ Pending b (memory u) add left right r f) ∧
      (Active base b k w ∧ Carried t w ∧ Impact b k (memory t) (memory w) ∧
        w.pc = base + BitVec.ofNat 64 (lineSite add).beginAt ∧ Pending b (memory w) add left right r f) := by
  have atL : s.pc = base + BitVec.ofNat 64 (pointSite add).beginAt := by
    rw [pos];cases add <;> rfl
  have atR : t.pc = base + BitVec.ofNat 64 (pointSite add).beginAt := by
    rw [pos'];cases add <;> rfl
  obtain ⟨u,w,events,limit,r1,r2,⟨au,cu,iu,pu,hu⟩,aw,cw,iw,pw,hw⟩ :=
    point_call a d g j h l pa pd ra rd atL atR hs ht
  exact ⟨u,w,events,Nat.le.step (Nat.le.step (Nat.le.step limit)),r1,r2,
    ⟨au,cu,iu,by rw [pu];cases add <;> rfl,hu⟩,
    aw,cw,iw,by rw [pw];cases add <;> rfl,hw⟩

#print axioms point_complete

end Crypto.BlsMillerLoop.ARM64
