import Proofs.Secp256k1PointMul.ARMControlTrace
import Proofs.Secp256k1PointMul.ARMLoop
import Proofs.Secp256k1PointAdd.ARMTrace
import Proofs.Secp256k1PointDouble.ARMTrace

namespace Crypto.Secp256k1.PointMul.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation instructionObservation dataAccesses runDecoded)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (emptyEvents nextEvent call_state)

set_option maxRecDepth 19000
set_option maxHeartbeats 13000000

theorem Child.event_pair (c : Child) {s t : State} (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    c.events s = c.events t := by
  cases c <;> simp (config := {decide := true}) [Child.events, Child.arguments, Child.jump, Child.offset,
    Child.callOffset, PointMulImage.ARM64.addSite, PointMulImage.ARM64.doubleSite, PointMulImage.ARM64.addTarget,
    PointMulImage.ARM64.doubleTarget, decodedEvents, instructionObservation, dataAccesses, runDecoded,
    Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.State.readReg,
    Arm64.State.writeReg, Arm64.State.advancePC, Arm64.State.writeReg64, Arm64.State.setPC, pc, sp]

structure LoopPublic (s t : State) : Prop where
  stack : s.sp = t.sp
  scalar : s.readReg64 .x20 = t.readReg64 .x20
  output : s.readReg64 .x19 = t.readReg64 .x19

theorem CycleTranscript.paired {base : BitVec 64} {s t outS outT : State} {left right : List InstructionObservation} {n : Nat}
    (pub : LoopPublic s t) (leftTrace : CycleTranscript base s outS left n)
    (rightTrace : CycleTranscript base t outT right n) :
    left = right ∧ LoopPublic outS outT := by
  obtain ⟨dS, aS, evDS, evAS, bodyDS, bodyAS, dPathS, aPathS, dRetS, aRetS, dTraceS, aTraceS,
    eDS, eAS, outEqS, traceEqS⟩ := leftTrace.splitEvents
  obtain ⟨dT, aT, evDT, evAT, bodyDT, bodyAT, dPathT, aPathT, dRetT, aRetT, dTraceT, aTraceT,
    eDT, eAT, outEqT, traceEqT⟩ := rightTrace.splitEvents
  have sDouble := Child.double.prepared (base := base) (s := s) leftTrace.pc
  have tDouble := Child.double.prepared (base := base) (s := t) rightTrace.pc
  have dFacts : PointDouble.ARM64.SameEntry (Child.double.entered s) (Child.double.entered t) :=
    ⟨sDouble.pc.trans tDouble.pc.symm, sDouble.stack.trans (pub.stack.trans tDouble.stack.symm),
     sDouble.first.trans ((congrArg (fun v => v + 0#64) pub.stack).trans tDouble.first.symm),
     sDouble.output.trans ((congrArg (fun v => v + 96#64) pub.stack).trans tDouble.output.symm),
     sDouble.link.trans tDouble.link.symm⟩
  have dPair := PointDouble.ARM64.transcript_public (leftTrace.work.enter_double leftTrace.pc)
    (rightTrace.work.enter_double rightTrace.pc) dFacts dTraceS dTraceT
  have dWorkS := dRetS.kept_work leftTrace.work dPathS
  have dWorkT := dRetT.kept_work rightTrace.work dPathT
  have dSP := dRetS.registers.stack.trans (pub.stack.trans dRetT.registers.stack.symm)
  have dPC := dRetS.pc.trans dRetT.pc.symm
  have sAdd := Child.add.prepared (base := base) (s := dS) dRetS.pc
  have tAdd := Child.add.prepared (base := base) (s := dT) dRetT.pc
  have aFacts : PointAdd.ARM64.SameEntry (Child.add.entered dS) (Child.add.entered dT) :=
    ⟨sAdd.pc.trans tAdd.pc.symm, sAdd.stack.trans (dSP.trans tAdd.stack.symm),
      sAdd.first.trans ((congrArg (fun v => v + 96#64) dSP).trans tAdd.first.symm),
      (sAdd.second rfl).trans ((congrArg (fun v => v + 192#64) dSP).trans (tAdd.second rfl).symm),
      sAdd.output.trans ((congrArg (fun v => v + 0#64) dSP).trans tAdd.output.symm),
      sAdd.link.trans tAdd.link.symm⟩
  have aPair := PointAdd.ARM64.transcript_public (dWorkS.enter_add dRetS.pc)
    (dWorkT.enter_add dRetT.pc) aFacts aTraceS aTraceT
  have aWorkS := aRetS.kept_work dWorkS aPathS
  have aWorkT := aRetT.kept_work dWorkT aPathT
  have scalarDS := (leftTrace.scalar.kept dPathS dRetS.registers (dRetS.outside_work leftTrace.work)).1
  have scalarDT := (rightTrace.scalar.kept dPathT dRetT.registers (dRetT.outside_work rightTrace.work)).1
  have scalarAS := (scalarDS.kept aPathS aRetS.registers (aRetS.outside_work dWorkS)).1
  have scalarAT := (scalarDT.kept aPathT aRetT.registers (aRetT.outside_work dWorkT)).1
  have spAS := aRetS.registers.stack.trans dRetS.registers.stack
  have spAT := aRetT.registers.stack.trans dRetT.registers.stack
  have ixAS := aRetS.registers.counter.trans (dRetS.registers.counter.trans leftTrace.index)
  have ixAT := aRetT.registers.counter.trans (dRetT.registers.counter.trans rightTrace.index)
  have ptrAS := aRetS.registers.scalar.trans dRetS.registers.scalar
  have ptrAT := aRetT.registers.scalar.trans dRetT.registers.scalar
  let i : Fin 256 := ⟨n, leftTrace.bound⟩
  have selection := selectRound_pair i aWorkS aWorkT scalarAS scalarAT aRetS.pc aRetT.pc
    (spAS.trans (pub.stack.trans spAT.symm)) (ptrAS.trans (pub.scalar.trans ptrAT.symm)) ixAS ixAT
  have aFinishS := (select_round aWorkS scalarAS i aRetS.pc ixAS).2
  have aFinishT := (select_round aWorkT scalarAT i aRetT.pc ixAT).2
  constructor
  · rw [traceEqS, traceEqT, eDS, eAS, eDT, eAT, dPair, aPair, selection,
      Child.double.event_pair (leftTrace.pc.trans rightTrace.pc.symm) pub.stack,
      Child.add.event_pair dPC dSP]
  · rw [outEqS, outEqT]
    exact ⟨aFinishS.stack.trans (spAS.trans (pub.stack.trans (aFinishT.stack.trans spAT).symm)),
      aFinishS.scalar.trans (ptrAS.trans (pub.scalar.trans (aFinishT.scalar.trans ptrAT).symm)),
      aFinishS.output.trans (aRetS.registers.output.trans (dRetS.registers.output.trans
        (pub.output.trans (aFinishT.output.trans (aRetT.registers.output.trans dRetT.registers.output)).symm)))⟩

theorem LoopTranscript.paired {base : BitVec 64} {n : Nat} {s t outS outT : State}
    {left right : List InstructionObservation} (pub : LoopPublic s t)
    (lhs : LoopTranscript base n s outS left) (rhs : LoopTranscript base n t outT right) :
    left = right ∧ LoopPublic outS outT := by
  induction lhs generalizing t outT right with
  | done => cases rhs; exact ⟨rfl, pub⟩
  | step lnow llater ih =>
    cases rhs with
    | step rnow rlater =>
      obtain ⟨first, more⟩ := lnow.paired pub rnow
      obtain ⟨last, finish⟩ := ih more rlater
      exact ⟨congrArg₂ List.append first last, finish⟩

end Crypto.Secp256k1.PointMul.ARM64
