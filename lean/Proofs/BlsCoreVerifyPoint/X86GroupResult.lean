import Proofs.BlsG2InSubgroup.Curve
import Proofs.BlsCoreVerifyPoint.X86Predicate
import Proofs.BlsCoreVerifyPoint.X86GroupNative

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsCoreVerifyPoint.X86_64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsCoreVerifyPoint.X86_64.Wrapper (updated writeDest writeNext writeOffset writtenValue)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : Cpu} {base : Val} {k : Stack}

open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.BlsCoreVerifyPoint.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : Cpu} {fast : Bool} {auth right : Authority}

open Crypto.HMACSHA256 (stackRegion regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.BlsMillerLoop (aligned_plus flip)
open Crypto.BlsG2Double (pointRegion)
open Crypto.BlsG2InSubgroup (Callee Buffers locations workRegion)
open Crypto.BlsFp12Conjugate (slice)
open Crypto.BlsG2InSubgroup.X86_64 (loc slot flagRegion usage entrySaved childLink activeStack)

open Crypto.BlsG2Double.X86_64 (FeatureProfile)
open Crypto.BlsG2Mul.Standard.X86_64 (CanRead)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsG2InSubgroup (Site)
open Crypto.BlsG2InSubgroup.X86_64 (Resources scopeAt target atIndex instructions entryLink link image subgroupStatic Tables)

open Crypto.BlsG2InSubgroup.X86_64 (Same Complete native_pair stepsBound inputPoint Walk)
open Crypto.BlsG2InSubgroup (test bit)
open Crypto.BlsHashToG2Point.X86_64.Stages (byte_retained)

variable {e : List Event}

theorem GroupRun.child (run : GroupRun fast (groupBase fast base) auth s e t)
    (h : Landing l msg (stack a) fast base .group s) :
    Child (stack a) 3608 (flag (stack a)) (memory s) (memory t) := by
  refine ⟨by change 3608 ≤ 3688;decide,byte_retained _ _,?_⟩
  intro p notFrame notFlag
  have f : ¬(stackRegion (s.regs.get .rsp) 3608).Contains p := by rw [h.sp];exact notFrame
  have g : ¬(⟨s.regs.get .rsi,8⟩ : Region).Contains p := by rw [h.actual.2];exact notFlag
  change some (none,t.mem.read p) = some (none,s.mem.read p)
  rw [run.frame p (fun z => z.elim f g)]

def predicateWord (l : Layout) (a : Cpu) : Val :=
  match BlsG2Uncompress.reference (wire l (memory a)) with
  | none => 0
  | some pt => bit (EthLib.Cryptography.Bls.G2.inSubgroup (BlsG2Double.decode pt))

structure Tested (l : Layout) (msg : Input l.hash l.msg) (base : Val) (a s : Cpu) : Prop where
  progress : Progress l msg base a s 76
  value : (memory s).read64 (stack a).body = predicateWord l a
  reject : (memory s).read64 (stack a).body = 0 → Result l (BlsG1Double.readPoint (memory a) l.point) (wire l (memory a)) (memory s)
  accept : (memory s).read64 (stack a).body ≠ 0 → Checked l (wire l (memory a)) (memory s)

theorem Arrived.tested (p : Entry l msg dst base fast auth a) (h : Arrived l msg fast base a s .group)
    (ok : Parsed l (wire l (memory a)) (memory s))
    (run : GroupRun fast (groupBase fast base) auth s e t) (ans : GroupAnswer s t) :
    Tested l msg base a t := by
  obtain ⟨back,pc⟩ := h.landing.resume ans.returned
  have value := ans.reply
  rw [h.landing.actual.1,h.landing.actual.2] at value
  have reply := value.trans (congrArg bit (BlsG2InSubgroup.reference_agrees _ ok.curve))
  obtain ⟨trail,bad,good⟩ := subgroup_decision
    (a := BlsG1Double.readPoint (memory a) l.point) p.inputs.space (by change 16 ≤ 72;decide)
    (run.child h.landing) ok (fun _ => reply)
  exact ⟨⟨back,pc,h.trail.trans trail⟩,by rw [predicateWord,ok.point];exact reply,bad,good⟩

#print axioms GroupRun.child
#print axioms Arrived.tested

end Crypto.BlsCoreVerifyPoint.X86_64.Stages
