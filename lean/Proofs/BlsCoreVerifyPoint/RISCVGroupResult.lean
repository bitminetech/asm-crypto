import Proofs.BlsG2InSubgroup.Curve
import Proofs.BlsCoreVerifyPoint.RISCVPredicate
import Proofs.BlsCoreVerifyPoint.RISCVGroupNative

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsCoreVerifyPoint.RISCV64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsCoreVerifyPoint.RISCV64.Wrapper (updated writeDest writeNext writeOffset writtenValue)
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : CPU} {base : Addr} {k : Stack}

open Crypto.RISCV64 (Access)
open Crypto.Poly1305.RISCV64 (CodeGrants reservedStack savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsHashToG2Point.RISCV64.Stages (retained_access)
open Crypto.BlsCoreVerifyPoint.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : CPU}

open Crypto.HMACSHA256 (stackRegion regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.BlsMillerLoop (aligned_plus flip)
open Crypto.BlsG2Double (pointRegion)
open Crypto.BlsG2InSubgroup (Callee Buffers locations workRegion)
open Crypto.BlsFp12Conjugate (slice)
open Crypto.BlsG2InSubgroup.RISCV64 (loc slot flagRegion usage frame low)

open Crypto.RISCV64.SailPort
open Crypto.BlsG2Mul.Standard.RISCV64 (Suffix)
open Crypto.BlsG2InSubgroup.RISCV64 (Resources scopeAt Program subgroupStatic subgroupPools target Tables)

open Crypto.BlsG2InSubgroup.RISCV64 (Same Complete native_pair stepsBound inputPoint Physical Retired)
open Crypto.BlsG2InSubgroup (test bit)

variable {e : List (List Access)}

theorem GroupRun.child (run : GroupRun (groupBase base) s e t)
    (h : Landing l msg (stack a) base .group s) :
    Child (stack a) 3488 (flag (stack a)) (memory s) (memory t) := by
  obtain ⟨_,_,_,_,_,_,history⟩ := run.run
  refine ⟨by change 3488 ≤ 3952;decide,⟨funext history.path.perm,history.path.readable⟩,?_⟩
  intro p notFrame notFlag
  have f : ¬(stackRegion (s.reg 2#5) 3488).Contains p := by rw [h.sp];exact notFrame
  have g : ¬(⟨s.reg 11#5,8⟩ : Region).Contains p := by rw [h.actual.2];exact notFlag
  exact run.frame p (fun z => z.elim f g)

def predicateWord (l : Layout) (a : CPU) : Addr :=
  match BlsG2Uncompress.reference (wire l (memory a)) with
  | none => 0
  | some pt => bit (EthLib.Cryptography.Bls.G2.inSubgroup (BlsG2Double.decode pt))

structure Tested (l : Layout) (msg : Input l.hash l.msg) (base : Addr) (a s : CPU) : Prop where
  progress : Progress l msg base a s 64
  value : (memory s).read64 (stack a).body = predicateWord l a
  reject : (memory s).read64 (stack a).body = 0 → Result l (BlsG1Double.readPoint (memory a) l.point) (wire l (memory a)) (memory s)
  accept : (memory s).read64 (stack a).body ≠ 0 → Checked l (wire l (memory a)) (memory s)

theorem Arrived.tested (p : Entry l msg dst base a) (h : Arrived l msg base a s .group)
    (ok : Parsed l (wire l (memory a)) (memory s))
    (run : GroupRun (groupBase base) s e t) (ans : GroupAnswer s t) :
    Tested l msg base a t := by
  obtain ⟨back,pc⟩ := h.landing.resume ans.returned
  have value := ans.reply
  rw [h.landing.actual.1,h.landing.actual.2] at value
  have reply := value.trans (congrArg bit (BlsG2InSubgroup.reference_agrees _ ok.curve))
  obtain ⟨trail,bad,good⟩ := subgroup_decision
    (a := BlsG1Double.readPoint (memory a) l.point) p.inputs.space (by change 16 ≤ 128;decide)
    (run.child h.landing) ok (fun _ => reply)
  exact ⟨⟨back,pc,h.trail.trans trail⟩,by rw [predicateWord,ok.point];exact reply,bad,good⟩

#print axioms GroupRun.child
#print axioms Arrived.tested

end Crypto.BlsCoreVerifyPoint.RISCV64.Stages
