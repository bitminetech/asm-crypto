import Proofs.BlsMillerLoop.RISCVOptionalPass
import Proofs.BlsMillerLoop.Induction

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

def bodyCost (n : Nat) := doublingCost n + optionalCost n

theorem Engine.body {other : CPU} (a : Engine start b k m s) (d : Engine other b k n t) (same : start.pc = other.pc)
    (pos : s.pc = start.pc + 200#64) (pos' : t.pc = other.pc + 200#64)
    (idx : Index i s) (idx' : Index i t) (hi : i ≤ 62)
    (vs : Holds b (memory s) v) (vt : Holds b (memory t) v) :
    ∃ u w, ∃ es : Trace, es.length ≤ bodyCost b.count ∧
      Path start s es u ∧ Path other t es w ∧
      Engine start b k m u ∧ Engine other b k n w ∧
      Fixed s u ∧ Fixed t w ∧
      PassFrame b k (memory s) (memory u) ∧ PassFrame b k (memory t) (memory w) ∧
      u.pc = start.pc + 346#64 ∧
      w.pc = other.pc + 346#64 ∧
      Holds b (memory u) (round i v) ∧ Holds b (memory w) (round i v) ∧
      Index i u ∧ Index i w := by
  obtain ⟨x,y,front,limit,p,q,ax,ay,cx,cy,ix,iy,px,py,hx,hy,idx1,idx2,mx,my⟩ :=
    a.doubling d same pos pos' idx idx' hi vs vt
  obtain ⟨u,w,tail,small,r1,r2,au,aw,cu,cw,iu,iw,pu,pw,hu,hw,i1,i2⟩ :=
    ax.optional ay same px py idx1 idx2 hi mx my hx hy
  refine ⟨u,w,_,?_,p.append r1,q.append r2,au,aw,cx.trans cu,cy.trans cw,
    ix.trans iu,iy.trans iw,pu,pw,hu,hw,i1,i2⟩
  rw [List.length_append]
  exact Nat.add_le_add limit small

#print axioms Engine.body

end Crypto.BlsMillerLoop.RISCV64
