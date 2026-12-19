import Proofs.BlsMillerLoop.X86LineRun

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

def lineCost := 5 + BlsFp12MulLineStandard.X86_64.instructionBound + 361

theorem line_complete {other : Cpu} {auth' : Authority} (a : Active start auth b k s) (d : Active other auth' b k t) (same : start.rip = other.rip)
    (g : Calls start auth b k s) (j : Calls other auth' b k t)
    (h : FieldData start auth b k m s) (l : FieldData other auth' b k n t)
    (pa : Pointers b s) (pd : Pointers b t)
    (pos : s.rip = start.rip + BitVec.ofNat 64 (lineSite add).beginAt)
    (pos' : t.rip = other.rip + BitVec.ofNat 64 (lineSite add).beginAt)
    (len : left.length + (right.length+1) = b.count)
    (hs : Pending b (memory s) add left right r f) (ht : Pending b (memory t) add left right r f)
    {beforeL beforeR : Arm64.Memory}
    (oldL : Walk b beforeL add left (r::right) f)
    (oldR : Walk b beforeR add left (r::right) f) :
    ∃ u w, ∃ es : List Event, es.length ≤ lineCost ∧
      Path start auth s es u ∧ Path other auth' t es w ∧
      Active start auth b k u ∧ Active other auth' b k w ∧
      Carried s u ∧ Carried t w ∧
      Impact b k (memory s) (memory u) ∧ Impact b k (memory t) (memory w) ∧
      u.rip = start.rip + BitVec.ofNat 64 (if add then Sweep.addition.bumpAt else Sweep.double.bumpAt) ∧ w.rip = other.rip + BitVec.ofNat 64 (if add then Sweep.addition.bumpAt else Sweep.double.bumpAt) ∧
      Walk b (memory u) add (left ++ [r]) right f ∧ Walk b (memory w) add (left ++ [r]) right f := by
  obtain ⟨u,w,events,limit,front,front',run,run',x,y,p,q,leftVal,rightVal,res,res'⟩ :=
    line_run a d same g j h l pa pd pos pos' len hs ht
  obtain ⟨au,cu,iu,pu⟩ := x.rejoin a res.returned run res.effect.toImpact
  obtain ⟨aw,cw,iw,pw⟩ := y.rejoin d res'.returned run' res'.effect.toImpact
  have posU : u.rip = start.rip + BitVec.ofNat 64 (copySite false add) := by
    rw [pu]
    cases add <;> rfl
  have posW : w.rip = other.rip + BitVec.ofNat 64 (copySite false add) := by
    rw [pw]
    cases add <;> rfl
  obtain ⟨tail,small,back,back',z,z'⟩ :=
    au.copy_pair aw same (cu.pointers pa) (cw.pointers pd) false add posU posW
  have first := res.multiplied p oldL leftVal a.access.frame a.fits z.result
  have second := res'.multiplied q oldR rightVal d.access.frame d.fits z'.result
  refine ⟨_,_,_,?_,(front.append run).append back,(front'.append run').append back',
    z.active,z'.active,cu.trans z.kept,cw.trans z'.kept,iu.trans z.impact,iw.trans z'.impact,
    ?_,?_,first.2,second.2⟩
  · rw [List.length_append,List.length_append]
    exact Nat.add_le_add (Nat.add_le_add ((lineSite add).limit start.rip s) limit) small
  · rw [z.pos]
    cases add <;> rfl
  · rw [z'.pos]
    cases add <;> rfl

#print axioms line_complete

end Crypto.BlsMillerLoop.X86_64
