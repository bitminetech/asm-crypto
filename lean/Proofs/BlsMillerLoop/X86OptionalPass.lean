import Proofs.BlsMillerLoop.X86Choose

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

def optionalCost (n : Nat) := 5 + passCost true n + 1

theorem Engine.optional {other : Cpu} {auth' : Authority} (a : Engine start auth b k m s) (d : Engine other auth' b k n t) (same : start.rip = other.rip)
    (pool : ParamData start auth b k m) (pool' : ParamData other auth' b k n)
    (pos : s.rip = start.rip + 1167#64) (pos' : t.rip = other.rip + 1167#64)
    (idx : Index i s) (idx' : Index i t) (hi : i ≤ 62)
    (vs : Holds b (memory s) v) (vt : Holds b (memory t) v) :
    ∃ u w, ∃ es : List Event, es.length ≤ optionalCost b.count ∧
      Path start auth s es u ∧ Path other auth' t es w ∧
      Engine start auth b k m u ∧ Engine other auth' b k n w ∧
      Fixed s u ∧ Fixed t w ∧
      PassFrame b k (memory s) (memory u) ∧ PassFrame b k (memory t) (memory w) ∧
      u.rip = start.rip + 1275#64 ∧
      w.rip = other.rip + 1275#64 ∧
      Holds b (memory u) (if bit i then pass true v else v) ∧ Holds b (memory w) (if bit i then pass true v else v) ∧
      Index i u ∧ Index i w := by
  obtain ⟨p,h,c,o,x⟩ := a.choose pool pos idx hi vs
  obtain ⟨q,g,e,j,y⟩ := d.choose pool' pos' idx' hi vt
  rw [← same] at q
  have len : (decisionEvents start.rip).length = 5 := rfl
  cases take : bit i
  · have pu : (decision s).rip = start.rip + 1275#64 := by rw [c.pc,optionPC,take];rfl
    have pw : (decision t).rip = other.rip + 1275#64 := by rw [e.pc,optionPC,take];rfl
    refine ⟨_,_,_,?_,p,q,h,g,c.regs,e.regs,o,j,pu,pw,x,y,c.idx,e.idx⟩
    rw [len,optionalCost];omega
  · have pu : (decision s).rip = start.rip + BitVec.ofNat 64 (passStart true) := by
      rw [c.pc,optionPC,take];rfl
    have pw : (decision t).rip = other.rip + BitVec.ofNat 64 (passStart true) := by
      rw [e.pc,optionPC,take];rfl
    obtain ⟨u,w,events,limit,r1,r2,au,aw,cu,cw,iu,iw,pc1,pc2,hu,hw⟩ :=
      h.sweep g same pu pw x y
    refine ⟨_,_,_,?_,p.append r1,q.append r2,au,aw,
      c.regs.trans cu.fixed,e.regs.trans cw.fixed,o.trans iu,j.trans iw,
      pc1,pc2,hu,hw,c.idx.keep cu,e.idx.keep cw⟩
    rw [List.length_append,len,optionalCost]
    omega

#print axioms Engine.optional

end Crypto.BlsMillerLoop.X86_64
