import Proofs.BlsMillerLoop.ARMScan

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.ARM64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.BlsMillerLoop.Image
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.Poly1305.ARM64 (addImm)
open Crypto.BlsFp12Conjugate.ARM64 (pairSource pairTarget)
open Arm64 (Instr)
open Crypto.Poly1305.ARM64 (checkStraightLine)
open Crypto.BlsFp12CyclotomicPow.ARM64 (pairCopy zeroPair)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.BlsFp12Conjugate (copyWords copiedRegion)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_canWrite)
open Crypto.BlsMiller (Allows)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (decodeAt)
open Crypto.ARM64.Imported (instructionObservation)
open Arm64 (ConditionHolds)
open Crypto.ARM64.Imported (InstructionObservation allPerm_true_iff)
open EthLib.Cryptography.Bls (Fp12)
variable {base : Word} {s t : Arm64.State} {es : List InstructionObservation} {b : Buffers} {k : Stack}
  {phase : Sweep} {i : Nat} {xs : List Pair}
variable {m n : Arm64.Memory} {site : Site} {v : BlsMillerLoop.State}
  {f : Fp12} {left right : List Row} {r : Row} {add : Bool}

def rowCost (add : Bool) := productCost add + 3

theorem Scan.together (a : Scan base b k m add left (r::right) f s)
    (d : Scan base b k n add left (r::right) f t) :
    ∃ u w, ∃ es : List InstructionObservation, es.length ≤ rowCost add ∧
      Path base s es u ∧ Path base t es w ∧
      Scan base b k m add (left ++ [r]) right f u ∧
      Scan base b k n add (left ++ [r]) right f w ∧
      InPass s u ∧ InPass t w ∧
      PassFrame b k (memory s) (memory u) ∧ PassFrame b k (memory t) (memory w) := by
  obtain ⟨u,w,events,limit,r1,r2,au,aw,cu,cw,iu,iw,pu,pw,hu,hw⟩ :=
    row_product a.engine.active d.engine.active a.engine.calls d.engine.calls
      a.engine.point d.engine.point a.engine.fields d.engine.fields
      a.engine.args.toPointers d.engine.args.toPointers a.row d.row a.beginAt d.beginAt
      a.value d.value
  obtain ⟨run,adv,next,kept,frame⟩ := a.next r1 au cu iu pu hu
  obtain ⟨run',adv',next',kept',frame'⟩ := d.next r2 aw cw iw pw hw
  have pc : u.pc = w.pc := by rw [pu,pw]
  have obs := (rowSweep add).public pc (au.top.trans aw.top.symm) adv adv'
  rw [← obs] at run'
  refine ⟨_,_,_,?_,run,run',next,next',kept,kept',frame,frame'⟩
  rw [List.length_append,Sweep.length]
  exact Nat.add_le_add_right limit _

theorem Scan.all (a : Scan base b k m add left right f s)
    (d : Scan base b k n add left right f t) :
    ∃ u w, ∃ es : List InstructionObservation, es.length ≤ right.length * rowCost add ∧
      Path base s es u ∧ Path base t es w ∧
      Scan base b k m add (left ++ right) [] f u ∧
      Scan base b k n add (left ++ right) [] f w ∧
      InPass s u ∧ InPass t w ∧
      PassFrame b k (memory s) (memory u) ∧ PassFrame b k (memory t) (memory w) := by
  induction right generalizing left s t with
  | nil =>
    rw [List.append_nil]
    exact ⟨s,t,[],Nat.zero_le _,.nil s a.engine.active.live,.nil t d.engine.active.live,a,d,
      by constructor <;> rfl,by constructor <;> rfl,
      (Impact.refl _ _ _).passFrame,(Impact.refl _ _ _).passFrame⟩
  | cons r right ih =>
    obtain ⟨x,y,front,len,p,q,a1,d1,c1,c2,f1,f2⟩ := a.together d
    obtain ⟨u,w,tail,small,z,v,a2,d2,c3,c4,f3,f4⟩ := ih a1 d1
    rw [List.append_assoc,List.singleton_append] at a2 d2
    refine ⟨u,w,_,?_,p.append z,q.append v,a2,d2,c1.trans c3,c2.trans c4,
      f1.trans f3,f2.trans f4⟩
    rw [List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm _ (rowCost add)]
    exact Nat.add_le_add len small

theorem Scan.finish (a : Scan base b k m add left [] f s) :
    s.pc = base + BitVec.ofNat 64 (rowSweep add).leaveAt ∧
    Holds b (memory s) (pass add ⟨left,f⟩) := by
  have done : left.length = b.count := by simpa using a.value.length
  exact ⟨by rw [a.pos,scanPC,done,if_neg (Nat.lt_irrefl _)],a.value.complete⟩

#print axioms Scan.together
#print axioms Scan.all
#print axioms Scan.finish

end Crypto.BlsMillerLoop.ARM64
