import Proofs.BlsMillerLoop.RISCVFieldCall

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

theorem square_run {other : CPU} (a : Active start b k s) (d : Active other b k t) (same : start.pc = other.pc)
    (g : Calls start b k s) (j : Calls other b k t)
    (h : FieldData start b k m s) (l : FieldData other b k n t)
    (pa : Pointers b s) (pd : Pointers b t)
    (pos : s.pc = start.pc + BitVec.ofNat 64 Site.square.beginAt)
    (pos' : t.pc = other.pc + BitVec.ofNat 64 Site.square.beginAt)
    (hs : Holds b (memory s) v) (ht : Holds b (memory t) v) :
    ∃ u w, ∃ es : Trace, es.length ≤ BlsFp12Square.RISCV64.instructionBound ∧
      Path start s (Site.square.trace s) (Site.square.child start.pc s) ∧
      Path other t (Site.square.trace s) (Site.square.child other.pc t) ∧
      Path start (Site.square.child start.pc s) es u ∧ Path other (Site.square.child other.pc t) es w ∧
      Launched start b k Site.square s ∧ Launched other b k Site.square t ∧
      SquareArgs b (Site.square.child start.pc s) ∧ SquareArgs b (Site.square.child other.pc t) ∧
      Holds b (memory (Site.square.child start.pc s)) v ∧ Holds b (memory (Site.square.child other.pc t)) v ∧
      FieldResult b k (Site.square.child start.pc s) u true ∧ FieldResult b k (Site.square.child other.pc t) w true := by
  obtain ⟨x,p,leftVal⟩ := a.squareCall g pa pos hs
  obtain ⟨y,q,rightVal⟩ := d.squareCall j pd pos' ht
  obtain ⟨link,rightPath⟩ := x.communication y a d pos pos' same
  have entryL : (Site.square.child start.pc s).pc = squareBase start.pc := by rfl
  have entryR : (Site.square.child other.pc t).pc = squareBase other.pc := by rfl
  obtain ⟨c,ec⟩ := (x.fields h).squareEntry x.ready p entryL leftVal.acc
  have second : ∃ c : BlsFp12Square.RISCV64.Invocation (squareBase start.pc), c.cpu = squareView (Site.square.child other.pc t) := by
    rw [same]
    exact (y.fields l).squareEntry y.ready q entryR rightVal.acc
  obtain ⟨e,ee⟩ := second
  have room : 2528 ≤ k.depth := h.room
  obtain ⟨u,w,events,limit,r1,r2,res1,res2⟩ :=
    p.paired (start := start) (other := other) q a.access.frame a.fits room
      x.ready.top y.ready.top link c e rfl same.symm ec ee
  exact ⟨u,w,events,limit,x.path,rightPath,r1,r2,x,y,p,q,leftVal,rightVal,res1,res2⟩

#print axioms square_run

end Crypto.BlsMillerLoop.RISCV64
