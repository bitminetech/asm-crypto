import Proofs.BlsMillerLoop.RISCVReset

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

def doublingCost (n : Nat) := 2 + squareCost + 1 + passCost false n

theorem Engine.doubling {other : CPU} (a : Engine start b k m s) (d : Engine other b k n t) (same : start.pc = other.pc)
    (pos : s.pc = start.pc + 200#64) (pos' : t.pc = other.pc + 200#64)
    (idx : Index i s) (idx' : Index i t) (hi : i ≤ 62)
    (vs : Holds b (memory s) v) (vt : Holds b (memory t) v) :
    ∃ u w, ∃ es : Trace, es.length ≤ doublingCost b.count ∧
      Path start s es u ∧ Path other t es w ∧
      Engine start b k m u ∧ Engine other b k n w ∧
      Fixed s u ∧ Fixed t w ∧
      PassFrame b k (memory s) (memory u) ∧ PassFrame b k (memory t) (memory w) ∧
      u.pc = start.pc + 330#64 ∧
      w.pc = other.pc + 330#64 ∧
      Holds b (memory u) (pass false (if i = 62 then v else square v)) ∧ Holds b (memory w) (pass false (if i = 62 then v else square v)) ∧
      Index i u ∧ Index i w ∧ Mode false u ∧ Mode false w := by
  obtain ⟨x,y,front,limit,p,q,ax,ay,cx,cy,ix,iy,px,py,hx,hy⟩ :=
    round_square a.active d.active same a.calls d.calls a.fields d.fields
      a.args.toPointers d.args.toPointers pos pos' idx idx' hi vs vt
  have first := a.after ax p cx.pass.fixed ix.passFrame
  have second := d.after ay q cy.pass.fixed iy.passFrame

  obtain ⟨p1,a1,c1,f1,pc1,idx1,h1,m1⟩ := first.resetMode px (idx.keep cx.pass) hx
  obtain ⟨q1,d1,c2,f2,pc2,idx2,h2,m2⟩ := second.resetMode py (idx'.keep cy.pass) hy
  have obs := reset_public (s := x) (t := y) (by rw [px,py,same])
  rw [← obs] at q1
  obtain ⟨u,w,tail,small,r1,r2,au,aw,cu,cw,iu,iw,pu,pw,hu,hw,mu,mw⟩ :=
    a1.sweep d1 same pc1 pc2 h1 h2 m1 m2
  refine ⟨u,w,_,?_,(p.append p1).append r1,(q.append q1).append r2,au,aw,
    (cx.pass.fixed.trans c1).trans cu.fixed,(cy.pass.fixed.trans c2).trans cw.fixed,
    (ix.passFrame.trans f1).trans iu,(iy.passFrame.trans f2).trans iw,
    pu,pw,hu,hw,idx1.keep cu,idx2.keep cw,mu,mw⟩
  rw [List.length_append,List.length_append]
  exact Nat.add_le_add (Nat.add_le_add_right limit 1) small

#print axioms Engine.doubling

end Crypto.BlsMillerLoop.RISCV64
