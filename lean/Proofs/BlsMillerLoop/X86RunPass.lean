import Proofs.BlsMillerLoop.X86BeginScan
import Proofs.BlsMillerLoop.X86RestartPublic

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

def passCost (add : Bool) (n : Nat) := 2 + n * rowCost add

theorem Engine.sweep {other : Cpu} {auth' : Authority} (a : Engine start auth b k m s) (d : Engine other auth' b k n t) (same : start.rip = other.rip)
    (pos : s.rip = start.rip + BitVec.ofNat 64 (passStart add))
    (pos' : t.rip = other.rip + BitVec.ofNat 64 (passStart add))
    (vs : Holds b (memory s) v) (vt : Holds b (memory t) v) :
    ∃ u w, ∃ es : List Event, es.length ≤ passCost add b.count ∧
      Path start auth s es u ∧ Path other auth' t es w ∧
      Engine start auth b k m u ∧ Engine other auth' b k n w ∧
      InPass s u ∧ InPass t w ∧
      PassFrame b k (memory s) (memory u) ∧ PassFrame b k (memory t) (memory w) ∧
      u.rip = start.rip + BitVec.ofNat 64 (rowSweep add).leaveAt ∧
      w.rip = other.rip + BitVec.ofNat 64 (rowSweep add).leaveAt ∧
      Holds b (memory u) (pass add v) ∧ Holds b (memory w) (pass add v) := by
  obtain ⟨p,h,c,o⟩ := a.beginScan pos vs
  obtain ⟨q,g,e,j⟩ := d.beginScan pos' vt
  have pc : s.rip = t.rip := by rw [pos,pos',same]
  have obs := restart_public pc (a.active.top.trans d.active.top.symm) a.active.live d.active.live
  rw [← obs] at q
  obtain ⟨u,w,events,limit,r1,r2,au,aw,cu,cw,iu,iw⟩ := h.all g same
  obtain ⟨pu,hu⟩ := au.finish
  obtain ⟨pw,hw⟩ := aw.finish
  refine ⟨u,w,_,?_,p.append r1,q.append r2,au.engine,aw.engine,c.trans cu,e.trans cw,
    o.trans iu,j.trans iw,pu,pw,hu,hw⟩
  rw [List.length_append,restart_length,passCost,← vs.count]
  exact Nat.add_le_add_left limit _

#print axioms Engine.sweep

end Crypto.BlsMillerLoop.X86_64
