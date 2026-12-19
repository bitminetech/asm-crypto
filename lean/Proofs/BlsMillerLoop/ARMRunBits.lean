import Proofs.BlsMillerLoop.ARMIteration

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

theorem Engine.runBits (a : Engine base b k m s) (d : Engine base b k n t)
    (pos : s.pc = base + 404#64) (pos' : t.pc = base + 404#64)
    (idx : Index i s) (idx' : Index i t) (hi : i ≤ 62) (vs : Holds b (memory s) v) (vt : Holds b (memory t) v) :
    ∃ u w, ∃ es : List InstructionObservation, es.length ≤ (i+1) * roundCost b.count ∧
      Path base s es u ∧ Path base t es w ∧
      Engine base b k m u ∧ Engine base b k n w ∧
      Fixed s u ∧ Fixed t w ∧
      PassFrame b k (memory s) (memory u) ∧ PassFrame b k (memory t) (memory w) ∧
      u.pc = base + 628#64 ∧
      w.pc = base + 628#64 ∧
      Holds b (memory u) (finishRounds i v) ∧ Holds b (memory w) (finishRounds i v) := by
  induction i generalizing s t v with
  | zero =>
    obtain ⟨u,w,events,limit,p,q,au,aw,cu,cw,iu,iw,pu,pw,hu,hw,_,_⟩ :=
      a.iteration d pos pos' idx idx' hi vs vt
    rw [finish_zero_round,Nat.one_mul]
    exact ⟨u,w,events,limit,p,q,au,aw,cu,cw,iu,iw,pu,pw,hu,hw⟩
  | succ i ih =>
    obtain ⟨x,y,front,limit,p,q,ax,ay,cx,cy,ix,iy,px,py,hx,hy,i1,i2⟩ :=
      a.iteration d pos pos' idx idx' hi vs vt
    have pc1 : x.pc = base + 404#64 := by rw [px,resumePC,if_neg (Nat.succ_ne_zero _)]
    have pc2 : y.pc = base + 404#64 := by rw [py,resumePC,if_neg (Nat.succ_ne_zero _)]
    obtain ⟨u,w,tail,small,r1,r2,au,aw,cu,cw,iu,iw,pu,pw,hu,hw⟩ :=
      ih ax ay pc1 pc2 (i1 (Nat.succ_ne_zero _)) (i2 (Nat.succ_ne_zero _)) (by omega) hx hy
    rw [finish_step hi]
    refine ⟨u,w,_,?_,p.append r1,q.append r2,au,aw,cx.trans cu,cy.trans cw,
      ix.trans iu,iy.trans iw,pu,pw,hu,hw⟩
    rw [List.length_append,Nat.succ_mul,Nat.add_comm _ (roundCost b.count)]
    exact Nat.add_le_add limit small

theorem Engine.runAll (a : Engine base b k m s) (d : Engine base b k n t)
    (pos : s.pc = base + 404#64) (pos' : t.pc = base + 404#64)
    (idx : Index 62 s) (idx' : Index 62 t)
    (vs : Holds b (memory s) (BlsMillerLoop.start xs))
    (vt : Holds b (memory t) (BlsMillerLoop.start xs)) :
    ∃ u w, ∃ es : List InstructionObservation, es.length ≤ 63 * roundCost b.count ∧
      Path base s es u ∧ Path base t es w ∧
      Engine base b k m u ∧ Engine base b k n w ∧
      Fixed s u ∧ Fixed t w ∧
      PassFrame b k (memory s) (memory u) ∧ PassFrame b k (memory t) (memory w) ∧
      u.pc = base + 628#64 ∧
      w.pc = base + 628#64 ∧
      Holds b (memory u) (evaluate xs) ∧ Holds b (memory w) (evaluate xs) := by
  rw [← finish_start]
  exact a.runBits d pos pos' idx idx' (Nat.le_refl _) vs vt

#print axioms Engine.runBits
#print axioms Engine.runAll

end Crypto.BlsMillerLoop.ARM64
