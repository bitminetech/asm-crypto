import Proofs.BlsMillerLoop.ARMBeginScan
import Proofs.BlsMillerLoop.ARMRestartPublic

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

def passCost (add : Bool) (n : Nat) := 2 + n * rowCost add

theorem Engine.sweep (a : Engine base b k m s) (d : Engine base b k n t)
    (pos : s.pc = base + BitVec.ofNat 64 (passStart add))
    (pos' : t.pc = base + BitVec.ofNat 64 (passStart add))
    (vs : Holds b (memory s) v) (vt : Holds b (memory t) v) :
    ∃ u w, ∃ es : List InstructionObservation, es.length ≤ passCost add b.count ∧
      Path base s es u ∧ Path base t es w ∧
      Engine base b k m u ∧ Engine base b k n w ∧
      InPass s u ∧ InPass t w ∧
      PassFrame b k (memory s) (memory u) ∧ PassFrame b k (memory t) (memory w) ∧
      u.pc = base + BitVec.ofNat 64 (rowSweep add).leaveAt ∧
      w.pc = base + BitVec.ofNat 64 (rowSweep add).leaveAt ∧
      Holds b (memory u) (pass add v) ∧ Holds b (memory w) (pass add v) := by
  obtain ⟨p,h,c,o⟩ := a.beginScan pos vs
  obtain ⟨q,g,e,j⟩ := d.beginScan pos' vt
  have pc : s.pc = t.pc := by rw [pos,pos']
  have obs := restart_public pc (a.active.top.trans d.active.top.symm)
  rw [← obs] at q
  obtain ⟨u,w,events,limit,r1,r2,au,aw,cu,cw,iu,iw⟩ := h.all g
  obtain ⟨pu,hu⟩ := au.finish
  obtain ⟨pw,hw⟩ := aw.finish
  refine ⟨u,w,_,?_,p.append r1,q.append r2,au.engine,aw.engine,c.trans cu,e.trans cw,
    o.trans iu,j.trans iw,pu,pw,hu,hw⟩
  rw [List.length_append,restart_length,passCost,← vs.count]
  exact Nat.add_le_add_left limit _

#print axioms Engine.sweep

end Crypto.BlsMillerLoop.ARM64
