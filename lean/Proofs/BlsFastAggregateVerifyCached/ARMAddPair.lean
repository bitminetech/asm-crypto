import Proofs.BlsFastAggregateVerifyCached.ARMAddImage
import Proofs.BlsFastAggregateVerifyCached.ARMAdded
import Proofs.BlsFastAggregateVerifyCached.ARMChildReturn

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.ARM64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : State} {base : Address} {k : Stack}

open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsHashToG2Point.ARM64.Stages (retained_write_all)
open Crypto.BlsFastAggregateVerifyCached.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : State}

attribute [local irreducible] start checked


open EthLib.Cryptography.Bls (G1 Fp)
open Wrapper (hinted)
variable {fast : Bool}

variable {keys : KeyTable} {c d : Cache} {n i j : Nat} {tail : List Nat} {point : G1 Fp}

open Crypto.BlsG1Double (pointRegion onCurve)
open Crypto.BlsAggregateKeys (Operands exact_point)
open Crypto.BlsG1AddAffine (inputRegion)
open Crypto.BlsG1AddAffine.ARM64 (layout stackRegion)
open Crypto.BlsG1AddAffine.ARM64.Ambient (Call)
variable {q : G1 Fp} (v : Space l (stack a) msg dst) (hi : l.table.reads i)
  (curve : onCurve point) (ok : G1.keyValidatePoint (keys i) = .ok q)
  (z : Adding l msg base fast a n i j keys c point q s t)

open Crypto.BlsG1AddAffine.ARM64 (SamePublic scopeAt stepsBound)
open Crypto.BlsG1AddAffine.ARM64.Ambient (NativeRun paired_native)
open Crypto.BlsHashToG2Point.ARM64.Stages (linked_retained)

include z curve ok in
theorem add_same {x y : State} (other : Adding l msg base fast b n i j keys d point q x y)
    (same : a.sp = b.sp) : SamePublic t y := by
  have eq : stack a = stack b := by simp only [stack,same]
  have sp := z.childStack.trans ((congrArg Stack.child eq).trans other.childStack.symm)
  have first := z.first.trans ((congrArg Stack.body eq).trans other.first.symm)
  have second := z.second.trans other.second.symm
  have dest := z.output.trans ((congrArg (fun k => (temporary k).base) eq).trans other.output.symm)
  have lops := add_operands curve ok z
  have rops := add_operands curve ok other
  have fst := (exact_point lops.first).trans (exact_point rops.first).symm
  have snd := lops.second.trans rops.second.symm

  refine ⟨?_,sp,z.entry.link.trans other.entry.link.symm,fst,snd⟩
  unfold layout
  rw [first,second,dest,sp]

include v hi curve ok in
theorem add_after {call : Call (adder base)} {u : State} {events}
    (pre : Adding l msg base fast a n i j keys c point q s call.cpu) (walk : NativeRun call events u) :
    Added l msg base fast a n i j keys c point q u := by
  have r := walk.result
  have areas := add_layout v hi pre
  have value := r.value.trans (add_operands curve ok pre).sum
  rw [areas.out] at value
  have child : Child (stack a) (memory call.cpu) (memory u) := by
    apply Child.of_depth (len := 1328) (by change 1328 ≤ 3968;decide) v.room (linked_retained walk.path)
    intro p away outside
    apply walk.frame
    intro hit
    rcases hit with hit | hit
    · rw [areas.out] at hit
      exact outside hit
    · rw [stackRegion,pre.childStack] at hit
      exact away hit

  have platform : BlsCoreVerify.ARM64.Stages.Fixed fast call.cpu u :=
    ⟨r.platform.1,BlsXmd.ARM64.vector_registers r.platform.2.1,fun _ => r.platform.2.1,
      r.platform.2.2.1,r.platform.2.2.2⟩
  exact ⟨r.caller.returns.trans pre.entry.link,
    pre.resident.child v pre.entry r.caller platform pre.saved child,
    child.preserve v pre.data,value⟩

include v hi curve ok z in
theorem add_pair {x y : State} (w : Space l (stack b) msg dst)
    (other : Adding l msg base fast b n i j keys d point q x y)
    (same : a.sp = b.sp)
    (aligned : a.spAligned = true) (code : base.toNat % 4 = 0)
    (lhs : AddImage (adder base) t)
    (rhs : AddImage (adder base) y) :
    ∃ e u f, e.length ≤ stepsBound ∧
      Crypto.BlsG1AddAffine.ARM64.LinkedExecution (adder base) t e u ∧
      Crypto.BlsG1AddAffine.ARM64.LinkedExecution (adder base) y e f ∧
      Added l msg base fast a n i j keys c point q u ∧
      Added l msg base fast b n i j keys d point q f := by
  obtain ⟨left,hx⟩ := add_call v hi curve ok z aligned code lhs
  obtain ⟨second,hy⟩ := add_call w hi curve ok other (by simpa only [Arm64.State.spAligned,same] using aligned) code rhs
  subst t y
  obtain ⟨u,f,e,m,r,len⟩ := paired_native left second (add_same curve ok z other same)
  exact ⟨e,u,f,len,m.path,r.path,add_after v hi curve ok z m,add_after w hi curve ok other r⟩

#print axioms add_same
#print axioms add_after
#print axioms add_pair

end Crypto.BlsFastAggregateVerifyCached.ARM64.Stages
