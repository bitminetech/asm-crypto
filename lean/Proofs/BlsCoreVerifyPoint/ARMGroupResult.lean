import Proofs.BlsG2InSubgroup.Curve
import Proofs.BlsCoreVerifyPoint.ARMPredicate
import Proofs.BlsCoreVerifyPoint.ARMGroupNative

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsCoreVerifyPoint.ARM64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsCoreVerifyPoint.ARM64.Wrapper (updated writeDest writeNext writeOffset writtenValue)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : State} {base : Address} {k : Stack}

open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsHashToG2Point.ARM64.Stages (retained_write_all)
open Crypto.BlsCoreVerifyPoint.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : State}

open Crypto.HMACSHA256 (stackRegion regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.BlsMillerLoop (aligned_plus flip)
open Crypto.BlsG2Double (pointRegion)
open Crypto.BlsG2InSubgroup (Callee Buffers locations workRegion)
open Crypto.BlsFp12Conjugate (slice)
open Crypto.BlsG2InSubgroup.ARM64 (loc slot flagRegion usage frame low)

open Crypto.BlsG2InSubgroup.ARM64 (Resources scopeAt imageRegion constants LinkedTables)

open Crypto.BlsG2InSubgroup.ARM64 (Same Complete native_pair stepsBound inputPoint clipped)
open Crypto.BlsG2InSubgroup (test bit)
open Crypto.ARM64.Imported (observedAccessEvent)
open Crypto.Baseline (CallAccess)
open Crypto.BlsG2Mul.ARM64 (read_view)
open Crypto.BlsFp12Mul.ARM64 (view view_mem view_reg view_sp restore_linked_path)
open Crypto.BlsFp6Mul.RISCV64 (restricted_read64)
open Crypto.BlsHashToG2Point.ARM64.Stages (linked_retained)

variable {e : List InstructionObservation}

theorem GroupRun.child (run : GroupRun (groupBase base) s e t)
    (h : Landing l msg (stack a) base .group s) :
    Child (stack a) 3488 (flag (stack a)) (memory s) (memory t) := by
  refine ⟨by change 3488 ≤ 3856;decide,linked_retained run.run,?_⟩
  intro p notFrame notFlag
  have f : ¬(stackRegion (s.sp) 3488).Contains p := by rw [h.sp];exact notFrame
  have g : ¬(⟨s.readReg64 .x1,8⟩ : Region).Contains p := by rw [h.actual.2];exact notFlag
  exact run.frame p (fun z => z.elim f g)

def predicateWord (l : Layout) (a : State) : Address :=
  match BlsG2Uncompress.reference (wire l (memory a)) with
  | none => 0
  | some pt => bit (EthLib.Cryptography.Bls.G2.inSubgroup (BlsG2Double.decode pt))

structure Tested (l : Layout) (msg : Input l.hash l.msg) (base : Address) (a s : State) : Prop where
  progress : Progress l msg base a s 84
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
    (a := BlsG1Double.readPoint (memory a) l.point) p.inputs.space (by change 16 ≤ 112;decide)
    (run.child h.landing) ok (fun _ => reply)
  exact ⟨⟨back,pc,h.trail.trans trail⟩,by rw [predicateWord,ok.point];exact reply,bad,good⟩

#print axioms GroupRun.child
#print axioms Arrived.tested

end Crypto.BlsCoreVerifyPoint.ARM64.Stages
