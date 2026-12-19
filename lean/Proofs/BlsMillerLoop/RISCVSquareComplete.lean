import Proofs.BlsMillerLoop.RISCVSquareRun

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

def squareCost := 5 + BlsFp12Square.RISCV64.instructionBound + 435

theorem square_complete {other : CPU} (a : Active start b k s) (d : Active other b k t) (same : start.pc = other.pc)
    (g : Calls start b k s) (j : Calls other b k t)
    (h : FieldData start b k m s) (l : FieldData other b k n t)
    (pa : Pointers b s) (pd : Pointers b t)
    (pos : s.pc = start.pc + BitVec.ofNat 64 Site.square.beginAt)
    (pos' : t.pc = other.pc + BitVec.ofNat 64 Site.square.beginAt)
    (hs : Holds b (memory s) v) (ht : Holds b (memory t) v) :
    ∃ u w, ∃ es : Trace, es.length ≤ squareCost ∧
      Path start s es u ∧ Path other t es w ∧
      Active start b k u ∧ Active other b k w ∧
      Carried s u ∧ Carried t w ∧
      Impact b k (memory s) (memory u) ∧ Impact b k (memory t) (memory w) ∧
      u.pc = start.pc + BitVec.ofNat 64 242 ∧ w.pc = other.pc + BitVec.ofNat 64 242 ∧
      Holds b (memory u) (square v) ∧ Holds b (memory w) (square v) := by
  obtain ⟨u,w,events,limit,front,front',run,run',x,y,p,q,leftVal,rightVal,res,res'⟩ :=
    square_run a d same g j h l pa pd pos pos' hs ht
  obtain ⟨au,cu,iu,pu⟩ := x.rejoin a res.returned run res.effect.toImpact
  obtain ⟨aw,cw,iw,pw⟩ := y.rejoin d res'.returned run' res'.effect.toImpact
  have posU : u.pc = start.pc + BitVec.ofNat 64 (copySite true) := by
    rw [pu]
    rfl
  have posW : w.pc = other.pc + BitVec.ofNat 64 (copySite true) := by
    rw [pw]
    rfl
  obtain ⟨tail,small,back,back',z,z'⟩ :=
    au.copy_pair aw same (cu.pointers pa) (cw.pointers pd) true posU posW
  have first := res.squared p leftVal a.access.frame a.fits z.result
  have second := res'.squared q rightVal d.access.frame d.fits z'.result
  refine ⟨_,_,_,?_,(front.append run).append back,(front'.append run').append back',
    z.active,z'.active,cu.trans z.kept,cw.trans z'.kept,iu.trans z.impact,iw.trans z'.impact,
    z.pos,z'.pos,first.2,second.2⟩
  · rw [List.length_append,List.length_append]
    exact Nat.add_le_add (Nat.add_le_add (Site.square.limit s) limit) small

#print axioms square_complete

end Crypto.BlsMillerLoop.RISCV64
