import Proofs.BlsMillerLoop.X86Scan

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

def rowCost (add : Bool) := productCost add + 3

theorem Scan.together {other : Cpu} {auth' : Authority} (a : Scan start auth b k m add left (r::right) f s)
    (d : Scan other auth' b k n add left (r::right) f t) (same : start.rip = other.rip) :
    ∃ u w, ∃ es : List Event, es.length ≤ rowCost add ∧
      Path start auth s es u ∧ Path other auth' t es w ∧
      Scan start auth b k m add (left ++ [r]) right f u ∧
      Scan other auth' b k n add (left ++ [r]) right f w ∧
      InPass s u ∧ InPass t w ∧
      PassFrame b k (memory s) (memory u) ∧ PassFrame b k (memory t) (memory w) := by
  obtain ⟨u,w,events,limit,r1,r2,au,aw,cu,cw,iu,iw,pu,pw,hu,hw⟩ :=
    row_product a.engine.active d.engine.active same a.engine.calls d.engine.calls
      a.engine.point d.engine.point a.engine.fields d.engine.fields
      a.engine.args.toPointers d.engine.args.toPointers a.row d.row a.beginAt d.beginAt
      a.value d.value
  obtain ⟨run,_,next,kept,frame⟩ := a.next r1 au cu iu pu hu
  obtain ⟨run',_,next',kept',frame'⟩ := d.next r2 aw cw iw pw hw
  have pc : u.rip = w.rip := by rw [pu,pw,same]
  have obs := (rowSweep add).public pc (au.top.trans aw.top.symm) au.live aw.live
  rw [← obs] at run'
  refine ⟨_,_,_,?_,run,run',next,next',kept,kept',frame,frame'⟩
  rw [List.length_append,Sweep.length]
  exact Nat.add_le_add_right limit _

theorem Scan.all {other : Cpu} {auth' : Authority} (a : Scan start auth b k m add left right f s)
    (d : Scan other auth' b k n add left right f t) (same : start.rip = other.rip) :
    ∃ u w, ∃ es : List Event, es.length ≤ right.length * rowCost add ∧
      Path start auth s es u ∧ Path other auth' t es w ∧
      Scan start auth b k m add (left ++ right) [] f u ∧
      Scan other auth' b k n add (left ++ right) [] f w ∧
      InPass s u ∧ InPass t w ∧
      PassFrame b k (memory s) (memory u) ∧ PassFrame b k (memory t) (memory w) := by
  induction right generalizing left s t with
  | nil =>
    rw [List.append_nil]
    exact ⟨s,t,[],Nat.zero_le _,.nil s,.nil t,a,d,
      by constructor <;> rfl,by constructor <;> rfl,
      (Impact.refl _ _ _).passFrame,(Impact.refl _ _ _).passFrame⟩
  | cons r right ih =>
    obtain ⟨x,y,front,len,p,q,a1,d1,c1,c2,f1,f2⟩ := a.together d same
    obtain ⟨u,w,tail,small,z,v,a2,d2,c3,c4,f3,f4⟩ := ih a1 d1
    rw [List.append_assoc,List.singleton_append] at a2 d2
    refine ⟨u,w,_,?_,p.append z,q.append v,a2,d2,c1.trans c3,c2.trans c4,
      f1.trans f3,f2.trans f4⟩
    rw [List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm _ (rowCost add)]
    exact Nat.add_le_add len small

theorem Scan.finish (a : Scan start auth b k m add left [] f s) :
    s.rip = start.rip + BitVec.ofNat 64 (rowSweep add).leaveAt ∧
    Holds b (memory s) (pass add ⟨left,f⟩) := by
  have done : left.length = b.count := by simpa using a.value.length
  exact ⟨by rw [a.pos,scanPC,done,if_neg (Nat.lt_irrefl _)],a.value.complete⟩

#print axioms Scan.together
#print axioms Scan.all
#print axioms Scan.finish

end Crypto.BlsMillerLoop.X86_64
