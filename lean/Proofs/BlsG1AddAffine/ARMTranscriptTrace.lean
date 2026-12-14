import Proofs.BlsG1Double.ARMStandardTranscriptTrace
import Proofs.BlsG1AddAffine.ARMSerial
import Proofs.BlsG1AddAffine.ARMFrameTrace
import Proofs.BlsG1AddAffine.ARMLocalTrace

set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 6500000

namespace Crypto.BlsG1AddAffine.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (Replay)
open Crypto.BlsG1Double (readPoint pointValue)
open Crypto.BlsG1Double.ARM64 (observed)
open Crypto.AES128CTR.ARM64 (PublicRegisters call_observation_public)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

structure SamePublic (s t : State) : Prop where
  layoutEq : layout s = layout t
  stack : s.sp = t.sp
  link : s.readReg64 .lr = t.readReg64 .lr
  first : readPoint s.mem (layout s).first = readPoint t.mem (layout t).first
  second : readAffine s.mem (layout s).second = readAffine t.mem (layout t).second

private theorem public_input {s t : State} (same : SamePublic s t) :
    pointValue s.mem (layout s).first = pointValue t.mem (layout t).first := by
  rw [BlsG1Double.point_value,BlsG1Double.point_value,same.first]

private theorem public_infinity {s t : State} (same : SamePublic s t) :
    infinityCheck s = infinityCheck t := by
  exact congrArg (fun p : Nat × Nat × Nat => p.2.2 == 0) (public_input same)

private theorem public_projection {s t : State} (same : SamePublic s t) (y : Bool) :
    projectionCheck s y = projectionCheck t y := by
  have points : projectionValues (layout s) s.mem = projectionValues (layout t) t.mem := by
    unfold projectionValues
    rw [same.first,same.second]
  cases y
  · have x := congrArg Prod.fst (public_input same)
    change BlsFp2Mul.fieldValue s.mem (layout s).first = BlsFp2Mul.fieldValue t.mem (layout t).first at x
    unfold projectionCheck inputValue inputSlot
    simp [inputRegion,source,BlsFp12Conjugate.slice,BitVec.add_zero,x,points]
  · have y := congrArg (fun p : Nat × Nat × Nat => p.2.1) (public_input same)
    change BlsFp2Mul.fieldValue s.mem ((layout s).first+48#64) =
      BlsFp2Mul.fieldValue t.mem ((layout t).first+48#64) at y
    change (BlsFp2Mul.fieldValue s.mem ((layout s).first+48#64) == (projectionValues (layout s) s.mem).2) =
      (BlsFp2Mul.fieldValue t.mem ((layout t).first+48#64) == (projectionValues (layout t) t.mem).2)
    rw [y,points]

private theorem end_public {base : Word} {i j s t : State} {off : Nat}
    (same : SamePublic i j) (a : AtWrapper base i s off) (b : AtWrapper base j t off) :
    s.pc = t.pc ∧ s.sp = t.sp :=
  let agreement := same_pointers same.layoutEq a b
  ⟨agreement.pc,agreement.stack⟩

private theorem double_public {base : Word} {i j s t a b : State} {left right : List InstructionObservation}
    (same : SamePublic i j) (p : AtWrapper base i s 440) (q : AtWrapper base j t 440)
    (first : DoubleTrace base i s a left) (second : DoubleTrace base j t b right) : left = right := by
  obtain ⟨argsL, childL, tailL, retL, outL, invokedL, seenL, arriveL, viewL, ranL, jumpL, pcL, spL, rfl⟩ := first.fragments
  obtain ⟨argsR, childR, tailR, retR, outR, invokedR, seenR, arriveR, viewR, ranR, jumpR, pcR, spR, rfl⟩ := second.fragments
  have agreement := same_pointers same.layoutEq p q
  have argEq : decodedEvents doubleArgs s = decodedEvents doubleArgs t := by
    simp (config := {decide := true}) [doubleArgs,decodedEvents,instructionObservation,dataAccesses,
      Crypto.BlsFp12Conjugate.ARM64.move,Arm64.execInstWithSvc,Arm64.execLogicalShift,Arm64.evalLogical,
      State.readReg,State.writeReg,State.writeReg64,State.advancePC,agreement.pc,agreement.stack]
  have exactLeft := double_arguments s
  have exactRight := double_arguments t
  have callPC : (doubleArguments s).pc = (doubleArguments t).pc := by rw [exactLeft.pc,exactRight.pc,agreement.pc]
  have callSP : (doubleArguments s).sp = (doubleArguments t).sp := by rw [exactLeft.sp,exactRight.sp,agreement.stack]
  have argumentTrace : argsL = argsR := by
    rw [seenL,seenR,argEq]
    exact congrArg (fun e => decodedEvents doubleArgs t ++ [e]) (call_observation_public _ callPC callSP)
  have childPublic : BlsG1Double.Standard.ARM64.SamePublic invokedL.cpu invokedR.cpu := by
    rw [viewL,viewR]
    refine ⟨?_,?_,?_,?_⟩
    · exact arriveL.dst.trans ((congrArg Layout.destination same.layoutEq).trans arriveR.dst.symm)
    · exact arriveL.src.trans ((congrArg Layout.first same.layoutEq).trans arriveR.src.symm)
    · exact arriveL.pointers.work.trans ((congrArg Layout.work same.layoutEq).trans arriveR.pointers.work.symm)
    · exact arriveL.lr.trans arriveR.lr.symm
  have child := BlsG1Double.Standard.ARM64.transcript_public invokedL invokedR childPublic ranL ranR
  have finish : tailL = tailR := by
    rw [observed jumpL,observed jumpR]
    simp [decodedEvents,instructionObservation,dataAccesses,Arm64.execInstWithSvc,State.setPC,pcL,pcR,spL,spR,agreement.stack]
  rw [argumentTrace,child,finish]

private theorem after_x_public {base : Word} {i j s t a b : State} {left right : List InstructionObservation}
    (same : SamePublic i j)
    (first : AfterX base i s a left) (second : AfterX base j t b right) : left = right := by
  have x := public_projection same false
  have y := public_projection same true
  cases first <;> cases second
  all_goals try contradiction
  case generic.generic _ _ _ noX entryL workL readyL copyL _ _ _ noY entryR workR readyR copyR =>
    rw [plan_events same.layoutEq workL workR,
      (local_events copyL copyR (same_pointers same.layoutEq readyL readyR) (fun h => by cases h)
        local_code_checked.2.2.2.2.2.1).1]
  case doubles.doubles _ _ _ yesX yesY beforeL brL readyL callL _ _ _ moreX moreY beforeR brR readyR callR =>
    obtain ⟨pc,sp⟩ := end_public same readyL readyR
    have branch := conditional_events brL brR (same_pointers same.layoutEq beforeL beforeR)
      local_code_checked.2.2.1 rfl pc sp
    rw [branch,double_public same readyL readyR callL callR]
  case inverse.inverse _ _ _ yesX noY beforeL brL readyL flL _ _ _ moreX moreY beforeR brR readyR flR =>
    obtain ⟨pc,sp⟩ := end_public same readyL readyR
    have branch := conditional_events brL brR (same_pointers same.layoutEq beforeL beforeR)
      local_code_checked.2.2.1 rfl pc sp
    rw [branch]
    exact congrArg (_ ++ ·) ((local_events flL flR (same_pointers same.layoutEq readyL readyR) (fun h => by cases h)
      local_code_checked.2.2.2.2.1).1)
  all_goals exfalso; simp_all

private theorem tail_ready {base : Word} {i s out : State} {events : List InstructionObservation}
    (acts : BodyTail base i s out events) :
    AtWrapper base i s (if infinityCheck i then 96 else 192) := by
  cases acts with
  | affine h ready _ => rwa [if_pos h]
  | finite h ready _ _ _ _ => rwa [if_neg (by rw [h]; decide)]

private theorem after_x_ready {base : Word} {i s out : State} {events : List InstructionObservation}
    (acts : AfterX base i s out events) :
    AtWrapper base i s (if projectionCheck i false then 348 else 548) := by
  cases acts with
  | generic h ready _ _ _ => rwa [if_neg (by rw [h]; decide)]
  | doubles h _ ready _ _ _ | inverse h _ ready _ _ _ => rwa [if_pos h]

private theorem tail_public {base : Word} {i j s t a b : State} {e f : List InstructionObservation}
    (same : SamePublic i j) (left : BodyTail base i s a e) (right : BodyTail base j t b f) : e = f := by
  have zero := public_infinity same
  cases left <;> cases right
  case affine.affine zL readyL emitL zR readyR emitR =>
    exact (local_events emitL emitR (same_pointers same.layoutEq readyL readyR) (fun h => by cases h)
      local_code_checked.2.2.2.1).1
  case finite.finite _ _ _ _ _ zL atStartL pL beforeL brL endL _ _ _ _ _ zR atStartR pR beforeR brR endR =>
    have one := after_x_ready endL
    have two := after_x_ready endR
    rw [← public_projection same false] at two
    obtain ⟨pc,sp⟩ := end_public same one two
    rw [plan_events same.layoutEq pL pR, conditional_events brL brR (same_pointers same.layoutEq beforeL beforeR)
      local_code_checked.2.1 rfl pc sp, after_x_public same endL endR]
  all_goals exfalso; simp_all

theorem transcript_public {base : Word} (a b : Invocation base) (same : SamePublic a.cpu b.cpu)
    {s t : State} {left right : List InstructionObservation}
    (one : Transcript a s left) (two : Transcript b t right) : left = right := by
  obtain ⟨preA,bodyA,releaseA,allA,canA,doneA,rfl⟩ := one.fragments
  obtain ⟨preB,bodyB,releaseB,allB,canB,doneB,rfl⟩ := two.fragments
  obtain ⟨capA,firstA,headA,scanA,tailA,startA,readyA,readA,emitA,rfl⟩ := allA.fragments
  obtain ⟨capB,firstB,headB,scanB,tailB,startB,readyB,readB,emitB,rfl⟩ := allB.fragments
  have first := tail_ready emitA
  have next := tail_ready emitB
  rw [← public_infinity same] at next
  obtain ⟨pc,sp⟩ := end_public same first next
  rw [observed startA,observed startB,capture_trace a,capture_trace b,same.stack,
    conditional_events readA readB (same_pointers same.layoutEq readyA readyB) local_code_checked.1 rfl pc sp,
    tail_public same emitA emitB,observed doneA,observed doneB,return_trace a canA,return_trace b canB,
    same.layoutEq,same.link]

end Crypto.BlsG1AddAffine.ARM64
