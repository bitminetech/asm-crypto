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

theorem line_run {other : CPU} (a : Active start b k s) (d : Active other b k t) (same : start.pc = other.pc)
    (g : Calls start b k s) (j : Calls other b k t)
    (h : FieldData start b k m s) (l : FieldData other b k n t)
    (pa : Pointers b s) (pd : Pointers b t)
    (pos : s.pc = start.pc + BitVec.ofNat 64 (lineSite add).beginAt)
    (pos' : t.pc = other.pc + BitVec.ofNat 64 (lineSite add).beginAt)
    (len : left.length + (right.length+1) = b.count)
    (hs : Pending b (memory s) add left right r f) (ht : Pending b (memory t) add left right r f) :
    ∃ u w, ∃ es : Trace, es.length ≤ BlsFp12MulLineStandard.RISCV64.instructionBound ∧
      Path start s ((lineSite add).trace s) ((lineSite add).child start.pc s) ∧
      Path other t ((lineSite add).trace s) ((lineSite add).child other.pc t) ∧
      Path start ((lineSite add).child start.pc s) es u ∧ Path other ((lineSite add).child other.pc t) es w ∧
      Launched start b k (lineSite add) s ∧ Launched other b k (lineSite add) t ∧
      MultiplyArgs b ((lineSite add).child start.pc s) ∧ MultiplyArgs b ((lineSite add).child other.pc t) ∧
      Pending b (memory ((lineSite add).child start.pc s)) add left right r f ∧ Pending b (memory ((lineSite add).child other.pc t)) add left right r f ∧
      FieldResult b k ((lineSite add).child start.pc s) u false ∧ FieldResult b k ((lineSite add).child other.pc t) w false := by
  obtain ⟨x,p,leftVal⟩ := a.lineCall g pa pos len hs
  obtain ⟨y,q,rightVal⟩ := d.lineCall j pd pos' len ht
  obtain ⟨link,rightPath⟩ := x.communication y a d pos pos' same
  have entryL : ((lineSite add).child start.pc s).pc = lineBase start.pc := by cases add <;> rfl
  have entryR : ((lineSite add).child other.pc t).pc = lineBase other.pc := by cases add <;> rfl
  obtain ⟨c,ec⟩ := (x.fields h).lineEntry x.ready p entryL leftVal
  have second : ∃ c : BlsFp12MulLineStandard.RISCV64.Invocation (lineBase start.pc), c.cpu = lineView ((lineSite add).child other.pc t) := by
    rw [same]
    exact (y.fields l).lineEntry y.ready q entryR rightVal
  obtain ⟨e,ee⟩ := second
  have room : 1840 ≤ k.depth := by have := h.room;omega
  obtain ⟨u,w,events,limit,r1,r2,res1,res2⟩ :=
    p.paired (start := start) (other := other) q a.access.frame a.fits room
      x.ready.top y.ready.top link c e rfl same.symm ec ee
  exact ⟨u,w,events,limit,x.path,rightPath,r1,r2,x,y,p,q,leftVal,rightVal,res1,res2⟩

#print axioms line_run

end Crypto.BlsMillerLoop.RISCV64
