import Proofs.BlsMillerLoop.X86RunPass

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.X86_64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.BlsMillerLoop.Image
open X86
open Crypto.BlsFp12Conjugate.X86_64 (src dst)
open Crypto.ChaCha20.X86_64 (fromReg execute)
open Crypto.BlsFp12CyclotomicPow.X86_64 (clear)
open Crypto.BlsFp12CyclotomicPow.X86_64 (copyOneWord zeroWord observations Grants)
open Crypto.Baseline (Authority)
open Crypto.BlsFp12Conjugate (copyWords copiedRegion)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_canWrite)
open Crypto.BlsMiller (Allows)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsG2Double.X86_64 (FeatureProfile)

open Crypto.Keccak256 (byteLength)
open Crypto.BlsFp12CyclotomicPow.X86_64 (observed)
open Crypto.X86_64 (Event)
open Crypto.ARM64.Imported (read8_of_cell)
variable [FeatureProfile]
open EthLib.Cryptography.Bls (Fp12)
open Crypto.BlsFp6Mul.X86_64 (restrict)
variable {start : Cpu} {auth : Authority} {s t : X86.Cpu} {es : List Event} {b : Buffers} {k : Stack}
  {phase : Sweep} {i : Nat} {xs : List Pair}
variable {m n : Arm64.Memory} {site : Site} {v : BlsMillerLoop.State}
  {f : Fp12} {left right : List Row} {r : Row} {add : Bool}

def doublingCost (n : Nat) := 2 + squareCost + passCost false n

theorem Engine.doubling {other : Cpu} {auth' : Authority} (a : Engine start auth b k m s) (d : Engine other auth' b k n t) (same : start.rip = other.rip)
    (pos : s.rip = start.rip + 1038#64) (pos' : t.rip = other.rip + 1038#64)
    (idx : Index i s) (idx' : Index i t) (hi : i ≤ 62) (safe : canonical (start.rip + 1079#64) = true)
    (vs : Holds b (memory s) v) (vt : Holds b (memory t) v) :
    ∃ u w, ∃ es : List Event, es.length ≤ doublingCost b.count ∧
      Path start auth s es u ∧ Path other auth' t es w ∧
      Engine start auth b k m u ∧ Engine other auth' b k n w ∧
      Fixed s u ∧ Fixed t w ∧
      PassFrame b k (memory s) (memory u) ∧ PassFrame b k (memory t) (memory w) ∧
      u.rip = start.rip + 1167#64 ∧
      w.rip = other.rip + 1167#64 ∧
      Holds b (memory u) (pass false (if i = 62 then v else square v)) ∧ Holds b (memory w) (pass false (if i = 62 then v else square v)) ∧
      Index i u ∧ Index i w := by
  obtain ⟨x,y,front,limit,p,q,ax,ay,cx,cy,ix,iy,px,py,hx,hy⟩ :=
    round_square a.active d.active same a.calls d.calls a.fields d.fields
      a.args.toPointers d.args.toPointers pos pos' idx idx' hi safe vs vt
  have first := a.after ax p cx.pass.fixed ix.passFrame
  have second := d.after ay q cy.pass.fixed iy.passFrame

  obtain ⟨u,w,tail,small,r1,r2,au,aw,cu,cw,iu,iw,pu,pw,hu,hw⟩ :=
    first.sweep (add := false) second same px py hx hy
  refine ⟨u,w,_,?_,p.append r1,q.append r2,au,aw,
    (cx.pass.trans cu).fixed,(cy.pass.trans cw).fixed,
    ix.passFrame.trans iu,iy.passFrame.trans iw,
    pu,pw,hu,hw,idx.keep (cx.pass.trans cu),idx'.keep (cy.pass.trans cw)⟩
  rw [List.length_append]
  exact Nat.add_le_add limit small

#print axioms Engine.doubling

end Crypto.BlsMillerLoop.X86_64
