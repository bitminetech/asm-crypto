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

theorem line_run {other : Cpu} {auth' : Authority} (a : Active start auth b k s) (d : Active other auth' b k t) (same : start.rip = other.rip)
    (g : Calls start auth b k s) (j : Calls other auth' b k t)
    (h : FieldData start auth b k m s) (l : FieldData other auth' b k n t)
    (pa : Pointers b s) (pd : Pointers b t)
    (pos : s.rip = start.rip + BitVec.ofNat 64 (lineSite add).beginAt)
    (pos' : t.rip = other.rip + BitVec.ofNat 64 (lineSite add).beginAt)
    (len : left.length + (right.length+1) = b.count)
    (hs : Pending b (memory s) add left right r f) (ht : Pending b (memory t) add left right r f) :
    ∃ u w, ∃ es : List Event, es.length ≤ BlsFp12MulLineStandard.X86_64.instructionBound ∧
      Path start auth s ((lineSite add).trace start.rip s) ((lineSite add).child start.rip s) ∧
      Path other auth' t ((lineSite add).trace start.rip s) ((lineSite add).child other.rip t) ∧
      Path start auth ((lineSite add).child start.rip s) es u ∧ Path other auth' ((lineSite add).child other.rip t) es w ∧
      Launched start auth b k (lineSite add) s ∧ Launched other auth' b k (lineSite add) t ∧
      MultiplyArgs b ((lineSite add).child start.rip s) ∧ MultiplyArgs b ((lineSite add).child other.rip t) ∧
      Pending b (memory ((lineSite add).child start.rip s)) add left right r f ∧ Pending b (memory ((lineSite add).child other.rip t)) add left right r f ∧
      FieldResult b k ((lineSite add).child start.rip s) u false ∧ FieldResult b k ((lineSite add).child other.rip t) w false := by
  obtain ⟨x,p,leftVal⟩ := a.lineCall g pa pos len hs
  obtain ⟨y,q,rightVal⟩ := d.lineCall j pd pos' len ht
  obtain ⟨link,rightPath⟩ := x.communication y a d pos pos' same
  have entryL : ((lineSite add).child start.rip s).rip = lineBase start.rip := by cases add <;> rfl
  have entryR : ((lineSite add).child other.rip t).rip = lineBase other.rip := by cases add <;> rfl
  obtain ⟨c,ec,ac⟩ := (x.fields h).lineEntry x.ready p entryL leftVal
  have second : ∃ c : BlsFp12MulLineStandard.X86_64.Invocation (lineBase start.rip), c.cpu = ((lineSite add).child other.rip t) ∧ c.authority = restrict auth' (BlsFp12MulLineStandard.X86_64.scope ((lineSite add).child other.rip t)) := by
    rw [same]
    exact (y.fields l).lineEntry y.ready q entryR rightVal
  obtain ⟨e,ee,ae⟩ := second
  have room : 1704 ≤ k.depth := by have := h.room;omega
  obtain ⟨u,w,events,limit,r1,r2,res1,res2⟩ :=
    p.paired (start := start) (other := other) (auth := auth) (rights := auth') q a.access.frame a.fits room
      x.ready.top y.ready.top link c e rfl same.symm ac ae ec ee
  exact ⟨u,w,events,limit,x.path,rightPath,r1,r2,x,y,p,q,leftVal,rightVal,res1,res2⟩

#print axioms line_run

end Crypto.BlsMillerLoop.X86_64
