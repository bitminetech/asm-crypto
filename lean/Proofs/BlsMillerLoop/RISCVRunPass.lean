import Proofs.BlsMillerLoop.RISCVBeginScan
import Proofs.BlsMillerLoop.RISCVRestartPublic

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

def passCost (add : Bool) (n : Nat) := 2 + n * rowCost add

theorem Engine.sweep {other : CPU} (a : Engine start b k m s) (d : Engine other b k n t) (same : start.pc = other.pc)
    (pos : s.pc = start.pc + BitVec.ofNat 64 (passStart add))
    (pos' : t.pc = other.pc + BitVec.ofNat 64 (passStart add))
    (vs : Holds b (memory s) v) (vt : Holds b (memory t) v) (mode : Mode add s) (otherMode : Mode add t) :
    ∃ u w, ∃ es : Trace, es.length ≤ passCost add b.count ∧
      Path start s es u ∧ Path other t es w ∧
      Engine start b k m u ∧ Engine other b k n w ∧
      InPass s u ∧ InPass t w ∧
      PassFrame b k (memory s) (memory u) ∧ PassFrame b k (memory t) (memory w) ∧
      u.pc = start.pc + BitVec.ofNat 64 (rowSweep add).leaveAt ∧
      w.pc = other.pc + BitVec.ofNat 64 (rowSweep add).leaveAt ∧
      Holds b (memory u) (pass add v) ∧ Holds b (memory w) (pass add v)
      ∧ Mode add u ∧ Mode add w := by
  obtain ⟨p,h,c,o⟩ := a.beginScan pos vs mode
  obtain ⟨q,g,e,j⟩ := d.beginScan pos' vt otherMode
  have pc : s.pc = t.pc := by rw [pos,pos',same]
  have obs := restart_public pc
  rw [← obs] at q
  obtain ⟨u,w,events,limit,r1,r2,au,aw,cu,cw,iu,iw⟩ := h.all g same
  obtain ⟨pu,hu⟩ := au.finish
  obtain ⟨pw,hw⟩ := aw.finish
  refine ⟨u,w,_,?_,p.append r1,q.append r2,au.engine,aw.engine,c.trans cu,e.trans cw,
    o.trans iu,j.trans iw,pu,pw,hu,hw,au.mode,aw.mode⟩
  rw [List.length_append,restart_length,passCost,← vs.count]
  exact Nat.add_le_add_left limit _

#print axioms Engine.sweep

end Crypto.BlsMillerLoop.RISCV64
