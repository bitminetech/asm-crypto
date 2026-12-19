import Proofs.BlsMillerLoop.X86FieldCall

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

theorem square_run {other : Cpu} {auth' : Authority} (a : Active start auth b k s) (d : Active other auth' b k t) (same : start.rip = other.rip)
    (g : Calls start auth b k s) (j : Calls other auth' b k t)
    (h : FieldData start auth b k m s) (l : FieldData other auth' b k n t)
    (pa : Pointers b s) (pd : Pointers b t)
    (pos : s.rip = start.rip + BitVec.ofNat 64 Site.square.beginAt)
    (pos' : t.rip = other.rip + BitVec.ofNat 64 Site.square.beginAt)
    (hs : Holds b (memory s) v) (ht : Holds b (memory t) v) :
    ∃ u w, ∃ es : List Event, es.length ≤ BlsFp12Square.X86_64.instructionBound ∧
      Path start auth s (Site.square.trace start.rip s) (Site.square.child start.rip s) ∧
      Path other auth' t (Site.square.trace start.rip s) (Site.square.child other.rip t) ∧
      Path start auth (Site.square.child start.rip s) es u ∧ Path other auth' (Site.square.child other.rip t) es w ∧
      Launched start auth b k Site.square s ∧ Launched other auth' b k Site.square t ∧
      SquareArgs b (Site.square.child start.rip s) ∧ SquareArgs b (Site.square.child other.rip t) ∧
      Holds b (memory (Site.square.child start.rip s)) v ∧ Holds b (memory (Site.square.child other.rip t)) v ∧
      FieldResult b k (Site.square.child start.rip s) u true ∧ FieldResult b k (Site.square.child other.rip t) w true := by
  obtain ⟨x,p,leftVal⟩ := a.squareCall g pa pos hs
  obtain ⟨y,q,rightVal⟩ := d.squareCall j pd pos' ht
  obtain ⟨link,rightPath⟩ := x.communication y a d pos pos' same
  have entryL : (Site.square.child start.rip s).rip = squareBase start.rip := by rfl
  have entryR : (Site.square.child other.rip t).rip = squareBase other.rip := by rfl
  obtain ⟨c,ec,ac⟩ := (x.fields h).squareEntry x.ready p entryL leftVal.acc
  have second : ∃ c : BlsFp12Square.X86_64.Invocation (squareBase start.rip), c.cpu = (Site.square.child other.rip t) ∧ c.authority = restrict auth' (BlsFp12Square.X86_64.scope (Site.square.child other.rip t)) := by
    rw [same]
    exact (y.fields l).squareEntry y.ready q entryR rightVal.acc
  obtain ⟨e,ee,ae⟩ := second
  have room : 2344 ≤ k.depth := h.room
  obtain ⟨u,w,events,limit,r1,r2,res1,res2⟩ :=
    p.paired (start := start) (other := other) (auth := auth) (rights := auth') q a.access.frame a.fits room
      x.ready.top y.ready.top link c e rfl same.symm ac ae ec ee
  exact ⟨u,w,events,limit,x.path,rightPath,r1,r2,x,y,p,q,leftVal,rightVal,res1,res2⟩

#print axioms square_run

end Crypto.BlsMillerLoop.X86_64
