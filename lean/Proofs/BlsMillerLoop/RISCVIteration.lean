import Proofs.BlsMillerLoop.RISCVLatchStep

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

def roundCost (n : Nat) := bodyCost n + 3

theorem Engine.iteration {other : CPU} (a : Engine start b k m s) (d : Engine other b k n t) (same : start.pc = other.pc)
    (pos : s.pc = start.pc + 200#64) (pos' : t.pc = other.pc + 200#64)
    (idx : Index i s) (idx' : Index i t) (hi : i ≤ 62) (vs : Holds b (memory s) v) (vt : Holds b (memory t) v) :
    ∃ u w, ∃ es : Trace, es.length ≤ roundCost b.count ∧
      Path start s es u ∧ Path other t es w ∧
      Engine start b k m u ∧ Engine other b k n w ∧
      Fixed s u ∧ Fixed t w ∧
      PassFrame b k (memory s) (memory u) ∧ PassFrame b k (memory t) (memory w) ∧
      u.pc = start.pc + BitVec.ofNat 64 (resumePC i) ∧
      w.pc = other.pc + BitVec.ofNat 64 (resumePC i) ∧
      Holds b (memory u) (round i v) ∧ Holds b (memory w) (round i v) ∧
      (i ≠ 0 → Index (i-1) u) ∧ (i ≠ 0 → Index (i-1) w) := by
  obtain ⟨x,y,front,limit,p,q,ax,ay,cx,cy,ix,iy,px,py,hx,hy,i1,i2⟩ :=
    a.body d same pos pos' idx idx' hi vs vt
  obtain ⟨r1,au,cu,iu,hu⟩ := ax.latchStep px i1 hi hx
  obtain ⟨r2,aw,cw,iw,hw⟩ := ay.latchStep py i2 hi hy
  have eq : latchEvents i x = latchEvents i y := by
    rw [latch_trace i1 hi,latch_trace i2 hi,px,py,same]
  rw [← eq] at r2
  refine ⟨_,_,_,?_,p.append r1,q.append r2,au,aw,cx.trans cu.regs,cy.trans cw.regs,
    ix.trans iu,iy.trans iw,cu.pc,cw.pc,hu,hw,cu.idx,cw.idx⟩
  rw [List.length_append]
  apply Nat.add_le_add limit
  rw [latch_trace i1 hi];by_cases h : i = 0 <;> simp [h]

#print axioms Engine.iteration

end Crypto.BlsMillerLoop.RISCV64
