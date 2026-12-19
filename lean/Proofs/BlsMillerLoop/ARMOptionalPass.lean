import Proofs.BlsMillerLoop.ARMChoose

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

def optionalCost (n : Nat) := 2 + passCost true n + 1

theorem Engine.optional (a : Engine base b k m s) (d : Engine base b k n t)
    (pos : s.pc = base + 528#64) (pos' : t.pc = base + 528#64)
    (idx : Index i s) (idx' : Index i t) (hi : i ≤ 62)
    (vs : Holds b (memory s) v) (vt : Holds b (memory t) v) :
    ∃ u w, ∃ es : List InstructionObservation, es.length ≤ optionalCost b.count ∧
      Path base s es u ∧ Path base t es w ∧
      Engine base b k m u ∧ Engine base b k n w ∧
      Fixed s u ∧ Fixed t w ∧
      PassFrame b k (memory s) (memory u) ∧ PassFrame b k (memory t) (memory w) ∧
      u.pc = base + 620#64 ∧
      w.pc = base + 620#64 ∧
      Holds b (memory u) (if bit i then pass true v else v) ∧ Holds b (memory w) (if bit i then pass true v else v) ∧
      Index i u ∧ Index i w := by
  obtain ⟨p,h,c,o,x⟩ := a.choose pos idx hi vs
  obtain ⟨q,g,e,j,y⟩ := d.choose pos' idx' hi vt
  have obs : decisionEvents s = decisionEvents t := by
    rw [decision_trace,decision_trace t,c.pc,e.pc,c.stack,e.stack,
      pos,pos',a.active.top,d.active.top]
  rw [← obs] at q
  have len : (decisionEvents s).length = 2 := rfl
  cases take : bit i
  · have pu : (decision s).pc = base + 620#64 := by rw [c.pc,optionPC,take];rfl
    have pw : (decision t).pc = base + 620#64 := by rw [e.pc,optionPC,take];rfl
    refine ⟨_,_,_,?_,p,q,h,g,c.regs,e.regs,o,j,pu,pw,x,y,c.idx,e.idx⟩
    rw [len,optionalCost];omega
  · have pu : (decision s).pc = base + BitVec.ofNat 64 (passStart true) := by
      rw [c.pc,optionPC,take];rfl
    have pw : (decision t).pc = base + BitVec.ofNat 64 (passStart true) := by
      rw [e.pc,optionPC,take];rfl
    obtain ⟨u,w,events,limit,r1,r2,au,aw,cu,cw,iu,iw,pc1,pc2,hu,hw⟩ :=
      h.sweep g pu pw x y
    refine ⟨_,_,_,?_,p.append r1,q.append r2,au,aw,
      c.regs.trans cu.fixed,e.regs.trans cw.fixed,o.trans iu,j.trans iw,
      pc1,pc2,hu,hw,c.idx.keep cu,e.idx.keep cw⟩
    rw [List.length_append,len,optionalCost]
    omega

#print axioms Engine.optional

end Crypto.BlsMillerLoop.ARM64
