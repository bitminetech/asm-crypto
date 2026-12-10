import Proofs.BlsFp2SignBit.ARMStandardComplete
import Proofs.HMACSHA256.ARM64FrameTrace

namespace Crypto.BlsFp2SignBit.ARM64.StandardCall

open Arm64 (State Instr)
open Crypto.ARM64.Imported
open Crypto.AES128CTR.ARM64 (call_observation_public)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append saveCode frameEnterEvents
  save_code_events enter_code enteredState restoreCode restoreState restore_code_events frameReturnEvents return_code)
open Crypto.Poly1305.ARM64 (stepEvents nextEvent)

variable {base : Word}

def SamePublic (a b : Invocation base) : Prop :=
  a.cpu.sp = b.cpu.sp ∧ a.cpu.readReg64 .x0 = b.cpu.readReg64 .x0 ∧
    a.cpu.readReg64 .x1 = b.cpu.readReg64 .x1 ∧ a.cpu.readReg64 .lr = b.cpu.readReg64 .lr

private def firstArgs : List Instr :=
  [copy .x19 .x1, copy .x20 .x0, .addSubImm .W64 .ADD .x0 .x20 0 false,
    .addSubImm .W64 .ADD .x1 .sp 96 false]

private theorem args_observed (s : State) : decodedEvents firstArgs s = stepEvents s.pc s.sp [[], [], [], []] := by
  simp [firstArgs, copy, decodedEvents, stepEvents, nextEvent, instructionObservation, dataAccesses,
    Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.execLogicalShift, Arm64.evalAddSub,
    Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64, State.readReg, State.writeReg,
    State.readReg64, State.writeReg64, State.setPC, State.advancePC, BitVec.add_assoc]

private theorem first_trace (c : Invocation base) : decodedEvents beforeFirst c.cpu =
    frameEnterEvents base c.cpu.sp 112#64 ++ stepEvents (base + 28#64) (c.cpu.sp - 112#64) [[], [], [], []] := by
  rw [show beforeFirst = saveCode 112#64 ++ firstArgs from rfl, decodedEvents_append,
    save_code_events _ _ c.stackAligned c.frame_aligned c.frame_write,
    enter_code _ _ c.stackAligned c.frame_aligned c.frame_write, args_observed]
  have pos : (enteredState c.cpu 112#64).pc = c.cpu.pc + 28#64 := rfl
  have stack : (enteredState c.cpu 112#64).sp = c.cpu.sp - 112#64 := rfl
  rw [pos, stack, c.pc]

private theorem second_trace (s : State) : decodedEvents beforeSecond s = stepEvents s.pc s.sp [[], []] := by
  simp [beforeSecond, decodedEvents, stepEvents, nextEvent, instructionObservation, dataAccesses,
    Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub, State.readReg, State.writeReg,
    State.readReg64, State.writeReg64, State.setPC, State.advancePC, BitVec.add_assoc]

private theorem child_agreement {a b : Invocation base} (same : SamePublic a b) (upper : Bool) {s t : State}
    (x : ChildPoint a upper s) (y : ChildPoint b upper t) :
    Crypto.BlsFpSignBit.ARM64.StandardCall.SamePublic x.invocation y.invocation := by
  change s.sp = t.sp ∧ (Crypto.BlsFpSignBit.ARM64.StandardCall.inputRegion s).base =
    (Crypto.BlsFpSignBit.ARM64.StandardCall.inputRegion t).base ∧ (Crypto.BlsFpSignBit.ARM64.StandardCall.outputRegion s).base =
      (Crypto.BlsFpSignBit.ARM64.StandardCall.outputRegion t).base ∧ s.readReg64 .lr = t.readReg64 .lr
  rw [x.stack, y.stack, same.1, x.input_region, y.input_region, coefficient_geometry, coefficient_geometry,
    same.2.1, x.output_region, y.output_region, sign_slot_geometry, sign_slot_geometry, same.1, x.link, y.link]
  exact ⟨rfl, rfl, rfl, rfl⟩

private theorem resume_middle {c : Invocation base} {a b d e : List InstructionObservation} {mid last : State}
    (r : Route c a b d e mid last) : mid.pc = base + 48#64 := r.lowerResult.returns.trans r.firstGate.link

private theorem middle_stack {c : Invocation base} {a b d e : List InstructionObservation} {mid last : State}
    (r : Route c a b d e mid last) : mid.sp = c.cpu.sp - 112#64 := r.lowerResult.abi.stack.trans r.firstGate.stack

set_option maxHeartbeats 3000000 in
private theorem restore_trace {c : Invocation base} {a b d e f h : List InstructionObservation} {mid last : State}
    (p : FullPath c a b d e f h mid last) :
    h = [⟨base + 124#64, base + 128#64, c.cpu.sp - 112#64, c.cpu.sp - 112#64, []⟩] ++
      frameReturnEvents (base + 128#64) (c.cpu.sp - 112#64) 112#64 (c.cpu.readReg64 .lr) := by
  have effect := select_effect last p.grants
  have stack := effect.stack.trans p.route.stack
  have aligned : (selected last).spAligned = true := by
    unfold State.spAligned
    rw [stack, c.frame_aligned]
    rfl
  have rd (i : Fin 12) : (selected last).mem.canRead ((selected last).sp + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [stack]
    exact locals_read (p.route.linked.append p.select) _ _ (by have := i.isLt; omega)
  have position : (selected last).pc = base + 124#64 := by
    rw [effect.pc, p.route.resumes, BitVec.add_assoc]
    rfl
  let post := selected last
  let mark := Crypto.BlsFpSignBit.ARM64.StandardCall.marked post
  have markAligned : mark.spAligned = true := aligned
  have markRead : ∀ i : Fin 12, mark.mem.canRead (mark.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true := rd
  have stop : finished last = restoreState mark 112#64 := by
    unfold finished returnCode
    rw [Crypto.Poly1305.ARM64.run_append, Crypto.BlsFpSignBit.ARM64.StandardCall.marked_effect]
    exact return_code _ _ markAligned markRead
  have returns : mark.mem.read64 (mark.sp + 8#64) = c.cpu.readReg64 .lr := by
    exact (congrArg State.pc stop).symm.trans p.original.link
  have postPC : post.pc = base + 124#64 := position
  have postSP : post.sp = c.cpu.sp - 112#64 := stack
  have first : decodedEvents [.moveWide .W64 .MOVZ .x0 0 0] post =
      [⟨base + 124#64, base + 128#64, c.cpu.sp - 112#64, c.cpu.sp - 112#64, []⟩] := by
    simp [decodedEvents, stepEvents, nextEvent, instructionObservation, dataAccesses,
      Arm64.execInstWithSvc, Arm64.execMoveWide, State.writeReg64, State.setPC, State.advancePC,
      postPC, postSP, BitVec.add_assoc]
  rw [p.exitObserves]
  change decodedEvents ([.moveWide .W64 .MOVZ .x0 0 0] ++ restoreCode 112#64) post = _
  rw [decodedEvents_append, first, Crypto.BlsFpSignBit.ARM64.StandardCall.marked_effect,
    restore_code_events _ _ markAligned markRead]
  have markPC : mark.pc = base + 128#64 := by change post.pc + 4#64 = _; rw [postPC, BitVec.add_assoc]; rfl
  have markSP : mark.sp = c.cpu.sp - 112#64 := postSP
  rw [returns, markPC, markSP]

private theorem first_public {a b : Invocation base} (same : SamePublic a b) :
    decodedEvents beforeFirst a.cpu ++ [instructionObservation firstCall (readyFirst a.cpu)] =
      decodedEvents beforeFirst b.cpu ++ [instructionObservation firstCall (readyFirst b.cpu)] := by
  rw [first_trace a, first_trace b, same.1]
  have x := first_facts a.cpu
  have y := first_facts b.cpu
  have pc : (readyFirst a.cpu).pc = (readyFirst b.cpu).pc := by rw [x.pc, y.pc, a.pc, b.pc]
  have sp : (readyFirst a.cpu).sp = (readyFirst b.cpu).sp := by rw [x.stack, y.stack, same.1]
  have call : instructionObservation firstCall (readyFirst a.cpu) = instructionObservation firstCall (readyFirst b.cpu) :=
    call_observation_public (BitVec.ofInt 64 (arm64SignDelta - 44)) pc sp
  rw [call]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
theorem traces_equal {a b : Invocation base} (same : SamePublic a b)
    {a₁ b₁ d₁ e₁ f₁ h₁ a₂ b₂ d₂ e₂ f₂ h₂ : List InstructionObservation} {mid₁ last₁ mid₂ last₂ : State}
    (x : FullPath a a₁ b₁ d₁ e₁ f₁ h₁ mid₁ last₁) (y : FullPath b a₂ b₂ d₂ e₂ f₂ h₂ mid₂ last₂) :
    observations a₁ b₁ d₁ e₁ f₁ h₁ = observations a₂ b₂ d₂ e₂ f₂ h₂ := by
  have entry : a₁ = a₂ := by rw [x.route.firstObserves, y.route.firstObserves, first_public same]
  have one := x.route.lowerTrace.same_public (child_agreement same false x.route.firstGate y.route.firstGate) y.route.lowerTrace
  have two := x.route.upperTrace.same_public (child_agreement same true x.route.secondGate y.route.secondGate) y.route.upperTrace
  have pc : mid₁.pc = mid₂.pc := (resume_middle x.route).trans (resume_middle y.route).symm
  have sp : mid₁.sp = mid₂.sp := by rw [middle_stack x.route, middle_stack y.route, same.1]
  have stepPC : (readySecond mid₁).pc = (readySecond mid₂).pc := congrArg (· + 8#64) pc
  have stepSP : (readySecond mid₁).sp = (readySecond mid₂).sp := sp
  have between : d₁ = d₂ := by
    rw [x.route.secondObserves, y.route.secondObserves, second_trace mid₁, second_trace mid₂, pc, sp]
    have call : instructionObservation secondCall (readySecond mid₁) =
        instructionObservation secondCall (readySecond mid₂) :=
      call_observation_public (BitVec.ofInt 64 (arm64SignDelta - 56)) stepPC stepSP
    rw [call]
  have store : f₁ = f₂ := by
    rw [x.selectObserves, y.selectObserves, selects_observations last₁ x.grants, selects_observations last₂ y.grants,
      x.route.resumes, y.route.resumes, x.route.stack, y.route.stack, x.route.source, y.route.source,
      x.route.target, y.route.target, same.1, same.2.1, same.2.2.1]
  have exit : h₁ = h₂ := by rw [restore_trace x, restore_trace y, same.1, same.2.2.2]
  rw [entry, one, between, two, store, exit]

end Crypto.BlsFp2SignBit.ARM64.StandardCall
