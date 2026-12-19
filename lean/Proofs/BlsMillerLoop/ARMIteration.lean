import Proofs.BlsMillerLoop.ARMLatchStep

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

def roundCost (n : Nat) := bodyCost n + 3

theorem Engine.iteration (a : Engine base b k m s) (d : Engine base b k n t)
    (pos : s.pc = base + 404#64) (pos' : t.pc = base + 404#64)
    (idx : Index i s) (idx' : Index i t) (hi : i ≤ 62) (vs : Holds b (memory s) v) (vt : Holds b (memory t) v) :
    ∃ u w, ∃ es : List InstructionObservation, es.length ≤ roundCost b.count ∧
      Path base s es u ∧ Path base t es w ∧
      Engine base b k m u ∧ Engine base b k n w ∧
      Fixed s u ∧ Fixed t w ∧
      PassFrame b k (memory s) (memory u) ∧ PassFrame b k (memory t) (memory w) ∧
      u.pc = base + BitVec.ofNat 64 (resumePC i) ∧
      w.pc = base + BitVec.ofNat 64 (resumePC i) ∧
      Holds b (memory u) (round i v) ∧ Holds b (memory w) (round i v) ∧
      (i ≠ 0 → Index (i-1) u) ∧ (i ≠ 0 → Index (i-1) w) := by
  obtain ⟨x,y,front,limit,p,q,ax,ay,cx,cy,ix,iy,px,py,hx,hy,i1,i2⟩ :=
    a.body d pos pos' idx idx' hi vs vt
  obtain ⟨r1,au,cu,iu,hu⟩ := ax.latchStep px i1 hi hx
  obtain ⟨r2,aw,cw,iw,hw⟩ := ay.latchStep py i2 hi hy
  have eq : latchEvents x = latchEvents y := by
    rw [latch_trace,latch_trace y,cu.pc,cw.pc,cu.stack,cw.stack,px,py,ax.active.top,ay.active.top]
  rw [← eq] at r2
  refine ⟨_,_,_,?_,p.append r1,q.append r2,au,aw,cx.trans cu.regs,cy.trans cw.regs,
    ix.trans iu,iy.trans iw,cu.pc,cw.pc,hu,hw,cu.idx,cw.idx⟩
  rw [List.length_append]
  apply Nat.add_le_add limit
  exact (by decide : 2 ≤ 3)

#print axioms Engine.iteration

end Crypto.BlsMillerLoop.ARM64
