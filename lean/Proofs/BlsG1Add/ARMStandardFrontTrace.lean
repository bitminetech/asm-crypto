import Proofs.BlsG1Add.ARMStandardFront
import Proofs.BlsG1Add.ARMStandardStageTrace
import Proofs.BlsG1Double.ARMStandardTranscriptTrace
import Proofs.BlsG1Double.ARMTranscriptTrace

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 7000000
set_option linter.unusedSimpArgs false

namespace Crypto.BlsG1Add.Standard.ARM64

open Crypto.BlsG1Add
open Crypto.BlsG1Add.ARM64
open Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (Replay addImm subImm reserveLocals reserve_locals call_state)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append save_code_events enter_code enteredState
  frameEnterEvents saveCode)
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.BlsG1Double.ARM64 (observation observed)
open Crypto.AES128CTR.ARM64 (call_observation_public)
open Crypto.BlsFp12Mul.ARM64 (view_reg view_sp)

structure SamePublic (s t : Arm64.State) : Prop where
  first : s.readReg64 .x0 = t.readReg64 .x0
  second : s.readReg64 .x1 = t.readReg64 .x1
  dst : s.readReg64 .x2 = t.readReg64 .x2
  stack : s.sp = t.sp
  link : s.readReg64 .lr = t.readReg64 .lr

theorem SamePublic.layout {s t : Arm64.State} (same : SamePublic s t) : layout s = layout t := by
  simp only [Crypto.BlsG1Add.ARM64.layout, same.first, same.second, same.dst, same.stack]

private theorem capture_aligned (sp : Word) (align : sp &&& 15#64 = 0#64) :
    (sp-96#64) &&& 15#64 = 0#64 := by
  exact aligned_sub sp 96#64 align (by decide +kernel)

private theorem reserve_event (s : Arm64.State) :
    instructionObservation (subImm .sp .sp 720) s = ⟨s.pc,s.pc+4#64,s.sp,s.sp-720#64,[]⟩ := by
  simp [instructionObservation, dataAccesses, subImm, Arm64.execInstWithSvc, Arm64.execAddSubImm,
    Arm64.evalAddSub, Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.writeReg64,
    Arm64.State.advancePC]
  exact addWithCarry64_sub s.sp 720#64

def captureEvents (pc sp : Word) : List InstructionObservation :=
  frameEnterEvents pc sp 96#64 ++
  [⟨pc+28#64,pc+32#64,sp-96#64,sp-816#64,[]⟩,
    observation (pc+32#64) (sp-816#64) [], observation (pc+36#64) (sp-816#64) [],
    observation (pc+40#64) (sp-816#64) []]

private theorem moves_events (s : Arm64.State) :
    decodedEvents [move .x19 .x0, move .x20 .x1, move .x21 .x2] s =
      [observation s.pc s.sp [], observation (s.pc+4#64) s.sp [],
        observation (s.pc+8#64) s.sp []] := by
  simp (config := {decide := true}) [observation, decodedEvents, instructionObservation, dataAccesses, move,
    Arm64.execInstWithSvc, Arm64.execLogicalShift, Arm64.evalLogical, Arm64.State.readReg,
    Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC, BitVec.add_assoc]

theorem capture_trace {base : Word} (c : Invocation base) : decodedEvents capture c.cpu = captureEvents base c.cpu.sp := by
  have frameAligned := capture_aligned _ (beq_iff_eq.mp c.aligned)
  have codeEq : capture = saveCode 96#64 ++ [subImm .sp .sp 720, move .x19 .x0, move .x20 .x1, move .x21 .x2] := rfl
  rw [codeEq, decodedEvents_append, save_code_events _ _ c.aligned frameAligned (frame_writable c),
    enter_code _ _ c.aligned frameAligned (frame_writable c)]
  let q := enteredState c.cpu 96#64
  change frameEnterEvents c.cpu.pc c.cpu.sp 96#64 ++
    (instructionObservation (subImm .sp .sp 720) q ::
      decodedEvents [move .x19 .x0, move .x20 .x1, move .x21 .x2] (execute (subImm .sp .sp 720) q)) = _
  have pc : q.pc = base+28#64 := congrArg (·+28#64) c.pc
  have sp : q.sp = c.cpu.sp-96#64 := rfl
  have newSP : (reserveLocals q 720).sp = c.cpu.sp-816#64 := by
    change c.cpu.sp-96#64-720#64 = c.cpu.sp-816#64
    bv_omega
  have newPC : (reserveLocals q 720).pc = base+32#64 := by
    change q.pc+4#64 = _
    rw [pc, BitVec.add_assoc]; rfl
  rw [reserve_event, reserve_locals, moves_events, newPC, newSP, pc, sp, c.pc, captureEvents]
  simp only [BitVec.sub_sub, BitVec.add_assoc, show 28#64+4#64 = 32#64 by rfl,
    show 32#64+4#64 = 36#64 by rfl, show 32#64+8#64 = 40#64 by rfl, show 96#64+720#64 = 816#64 by rfl]


private theorem double_arg_trace (s : Arm64.State) : decodedEvents doubleArgs s =
    [observation s.pc s.sp [], observation (s.pc+4#64) s.sp []] := by
  simp (config := {decide := true}) [doubleArgs, decodedEvents, observation, instructionObservation,
    dataAccesses, addImm, move, Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub,
    Arm64.execLogicalShift, Arm64.evalLogical, Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.writeReg64,
    Arm64.State.advancePC, BitVec.add_assoc]

private theorem select_arg_trace (s : Arm64.State) : decodedEvents selectArgs s =
    [observation s.pc s.sp [], observation (s.pc+4#64) s.sp [],
      observation (s.pc+8#64) s.sp []] := by
  simp (config := {decide := true}) [selectArgs, decodedEvents, observation, instructionObservation,
    dataAccesses, addImm, move, Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub,
    Arm64.execLogicalShift, Arm64.evalLogical, Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.writeReg64,
    Arm64.State.advancePC, BitVec.add_assoc]

private theorem double_call_public {base : Word} {a b s t : Arm64.State}
    (same : layout a = layout b) (left : AtWrapper base a s 508) (right : AtWrapper base b t 508) :
    decodedEvents doubleArgs s ++ [instructionObservation doubleCall (doubleArguments s)] =
      decodedEvents doubleArgs t ++ [instructionObservation doubleCall (doubleArguments t)] := by
  have pc := left.pc.trans right.pc.symm
  have sp := left.pointers.work.trans ((congrArg Layout.work same).trans right.pointers.work.symm)
  have q := double_arguments s
  have r := double_arguments t
  rw [double_arg_trace, double_arg_trace, pc, sp]
  rw [doubleCall, call_observation_public _ (q.pc.trans ((congrArg (·+8#64) pc).trans r.pc.symm))
    (q.sp.trans (sp.trans r.sp.symm))]

private theorem select_call_public {base : Word} {a b s t : Arm64.State}
    (same : layout a = layout b) (left : AtWrapper base a s 520) (right : AtWrapper base b t 520) :
    (decodedEvents selectArgs s ++ [instructionObservation selectCall (selectorArgs s)]) ++
        decodedEvents selectorEntryCode (selectReached s) =
      (decodedEvents selectArgs t ++ [instructionObservation selectCall (selectorArgs t)]) ++
        decodedEvents selectorEntryCode (selectReached t) := by
  have pc := left.pc.trans right.pc.symm
  have sp := left.pointers.work.trans ((congrArg Layout.work same).trans right.pointers.work.symm)
  have q := selector_argument_facts s
  have r := selector_argument_facts t
  have argumentsPC := q.pc.trans ((congrArg (·+12#64) pc).trans r.pc.symm)
  have argumentSp := q.sp.trans (sp.trans r.sp.symm)
  have headerEvents := selector_entry_public
    (s := selectReached s) (t := selectReached t)
    (by unfold selectReached selectCall; rw [call_state,call_state]; change _ + _ = _ + _; rw [argumentsPC])
    (by unfold selectReached selectCall; rw [call_state,call_state]; exact argumentSp)
  rw [headerEvents,select_arg_trace,select_arg_trace,pc,sp]
  rw [selectCall, call_observation_public _ argumentsPC argumentSp]

theorem front_public {base : Word} (a b : Invocation base) (same : SamePublic a.cpu b.cpu)
    {e f : List InstructionObservation} (left : FrontTranscript base a.cpu e)
    (right : FrontTranscript base b.cpu f) : e = f := by
  obtain ⟨ta, da, enteredA, ca, wa, dca, dea, sca, childA, smallA, capA, planA, startA, endA,
    _, placeA, viewA, runA, startTraceA, endTraceA, rfl⟩ := left.fragments
  obtain ⟨tb, db, enteredB, cb, wb, dcb, deb, scb, childB, smallB, capB, planB, startB, endB,
    _, placeB, viewB, runB, startTraceB, endTraceB, rfl⟩ := right.fragments
  have first : ca = cb := by
    rw [capA.decoded_events, capB.decoded_events, capture_trace a, capture_trace b, same.stack]
  have plan := plan_events same.layout planA planB
  have childPublic : BlsG1Double.Standard.ARM64.SamePublic childA.cpu childB.cpu := by
    rw [viewA, viewB]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [view_reg, placeA.dst, placeB.dst, same.layout]
    · simp only [view_reg, placeA.src, placeB.src, same.layout]
    · simp only [view_sp, placeA.pointers.work, placeB.pointers.work, same.layout]
    · simp only [view_reg, placeA.lr, placeB.lr]
  have middle := BlsG1Double.Standard.ARM64.transcript_public childA childB childPublic runA runB
  rw [first, plan, middle, startTraceA, startTraceB, endTraceA, endTraceB,
    double_call_public same.layout startA startB, select_call_public same.layout endA endB]

end Crypto.BlsG1Add.Standard.ARM64
