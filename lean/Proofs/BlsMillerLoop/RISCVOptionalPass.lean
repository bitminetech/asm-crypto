import Proofs.BlsMillerLoop.RISCVAfterAdd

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

def optionalCost (n : Nat) := 4 + passCost true n + 1

theorem Engine.optional {other : CPU} (a : Engine start b k m s) (d : Engine other b k n t) (same : start.pc = other.pc)
    (pos : s.pc = start.pc + 330#64) (pos' : t.pc = other.pc + 330#64)
    (idx : Index i s) (idx' : Index i t) (hi : i ≤ 62) (mode : Mode false s) (mode' : Mode false t)
    (vs : Holds b (memory s) v) (vt : Holds b (memory t) v) :
    ∃ u w, ∃ es : Trace, es.length ≤ optionalCost b.count ∧
      Path start s es u ∧ Path other t es w ∧
      Engine start b k m u ∧ Engine other b k n w ∧
      Fixed s u ∧ Fixed t w ∧
      PassFrame b k (memory s) (memory u) ∧ PassFrame b k (memory t) (memory w) ∧
      u.pc = start.pc + 346#64 ∧
      w.pc = other.pc + 346#64 ∧
      Holds b (memory u) (if bit i then pass true v else v) ∧ Holds b (memory w) (if bit i then pass true v else v) ∧
      Index i u ∧ Index i w := by
  obtain ⟨p,h,c,o,x⟩ := a.choose pos idx hi vs mode
  obtain ⟨q,g,e,j,y⟩ := d.choose pos' idx' hi vt mode'
  have obs : decisionEvents s = decisionEvents t := by
    rw [decision_events s mode,decision_events t mode',pos,pos',same]
  rw [← obs] at q
  have len : (decisionEvents s).length = 4 := rfl
  cases take : bit i
  · have pu : (decision s).pc = start.pc + 346#64 := by rw [c.pc,optionPC,take];rfl
    have pw : (decision t).pc = other.pc + 346#64 := by rw [e.pc,optionPC,take];rfl
    refine ⟨_,_,_,?_,p,q,h,g,c.regs,e.regs,o,j,pu,pw,x,y,c.idx,e.idx⟩
    rw [len,optionalCost];omega
  · have pu : (decision s).pc = start.pc + BitVec.ofNat 64 (passStart true) := by
      rw [c.pc,optionPC,take];rfl
    have pw : (decision t).pc = other.pc + BitVec.ofNat 64 (passStart true) := by
      rw [e.pc,optionPC,take];rfl
    obtain ⟨u,w,events,limit,r1,r2,au,aw,cu,cw,iu,iw,pc1,pc2,hu,hw,mu,mw⟩ :=
      h.sweep g same pu pw x y (take ▸ c.mode) (take ▸ e.mode)
    obtain ⟨r3,a1,c1,f1,pu',hu'⟩ := au.afterAdd pc1 mu hu
    obtain ⟨r4,a2,c2,f2,pw',hw'⟩ := aw.afterAdd pc2 mw hw
    rw [← same] at r4
    refine ⟨_,_,_,?_,(p.append r1).append r3,(q.append r2).append r4,a1,a2,
      c.regs.trans (cu.trans c1).fixed,e.regs.trans (cw.trans c2).fixed,
      (o.trans iu).trans f1,(j.trans iw).trans f2,pu',pw',hu',hw',
      c.idx.keep (cu.trans c1),e.idx.keep (cw.trans c2)⟩
    rw [List.length_append,List.length_append,len,List.length_singleton,optionalCost]
    omega

#print axioms Engine.optional

end Crypto.BlsMillerLoop.RISCV64
