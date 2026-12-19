import Proofs.BlsMillerLoop.RISCVLineRun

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

def lineCost := 5 + BlsFp12MulLineStandard.RISCV64.instructionBound + 435

theorem line_complete {other : CPU} (a : Active start b k s) (d : Active other b k t) (same : start.pc = other.pc)
    (g : Calls start b k s) (j : Calls other b k t)
    (h : FieldData start b k m s) (l : FieldData other b k n t)
    (pa : Pointers b s) (pd : Pointers b t)
    (pos : s.pc = start.pc + BitVec.ofNat 64 (lineSite add).beginAt)
    (pos' : t.pc = other.pc + BitVec.ofNat 64 (lineSite add).beginAt)
    (len : left.length + (right.length+1) = b.count)
    (hs : Pending b (memory s) add left right r f) (ht : Pending b (memory t) add left right r f)
    {beforeL beforeR : Arm64.Memory}
    (oldL : Walk b beforeL add left (r::right) f)
    (oldR : Walk b beforeR add left (r::right) f) :
    ∃ u w, ∃ es : Trace, es.length ≤ lineCost ∧
      Path start s es u ∧ Path other t es w ∧
      Active start b k u ∧ Active other b k w ∧
      Carried s u ∧ Carried t w ∧
      Impact b k (memory s) (memory u) ∧ Impact b k (memory t) (memory w) ∧
      u.pc = start.pc + BitVec.ofNat 64 (if add then Sweep.addition.bumpAt else Sweep.double.bumpAt) ∧ w.pc = other.pc + BitVec.ofNat 64 (if add then Sweep.addition.bumpAt else Sweep.double.bumpAt) ∧
      Walk b (memory u) add (left ++ [r]) right f ∧ Walk b (memory w) add (left ++ [r]) right f := by
  obtain ⟨u,w,events,limit,front,front',run,run',x,y,p,q,leftVal,rightVal,res,res'⟩ :=
    line_run a d same g j h l pa pd pos pos' len hs ht
  obtain ⟨au,cu,iu,pu⟩ := x.rejoin a res.returned run res.effect.toImpact
  obtain ⟨aw,cw,iw,pw⟩ := y.rejoin d res'.returned run' res'.effect.toImpact
  have posU : u.pc = start.pc + BitVec.ofNat 64 (copySite false) := by
    rw [pu]
    cases add <;> rfl
  have posW : w.pc = other.pc + BitVec.ofNat 64 (copySite false) := by
    rw [pw]
    cases add <;> rfl
  obtain ⟨tail,small,back,back',z,z'⟩ :=
    au.copy_pair aw same (cu.pointers pa) (cw.pointers pd) false posU posW
  have first := res.multiplied p oldL leftVal a.access.frame a.fits z.result
  have second := res'.multiplied q oldR rightVal d.access.frame d.fits z'.result
  refine ⟨_,_,_,?_,(front.append run).append back,(front'.append run').append back',
    z.active,z'.active,cu.trans z.kept,cw.trans z'.kept,iu.trans z.impact,iw.trans z'.impact,
    ?_,?_,first.2,second.2⟩
  · rw [List.length_append,List.length_append]
    exact Nat.add_le_add (Nat.add_le_add ((lineSite add).limit s) limit) small
  · rw [z.pos]
    cases add <;> rfl
  · rw [z'.pos]
    cases add <;> rfl

#print axioms line_complete

end Crypto.BlsMillerLoop.RISCV64
