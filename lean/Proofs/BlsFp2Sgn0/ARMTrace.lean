import Proofs.BlsFp2Sgn0.ARMComplete
import Proofs.BlsFp2Sgn0.ARMInstructionTrace
import Proofs.HMACSHA256.ARM64FrameTrace

namespace Crypto.BlsFp2Sgn0.ARM64

open Arm64 (State Instr)
open Crypto.ARM64.Imported
open Crypto.AES128CTR.ARM64 (call_observation_public)
open Crypto.BlsFpCanonical.ARM64.StandardCall (released release_effect release_aligned)
open Crypto.BlsFp2SignBit.ARM64 (keeps_writable)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append saveCode frameEnterEvents
  save_code_events enter_code enteredState restoreCode restore_code_events frameReturnEvents)
open Crypto.Poly1305.ARM64 (stepEvents nextEvent)

variable {base : Word}

def SamePublic (a b : Invocation base) : Prop :=
  a.cpu.sp = b.cpu.sp ∧ a.cpu.readReg64 .x1 = b.cpu.readReg64 .x1 ∧
    a.cpu.readReg64 .x0 = b.cpu.readReg64 .x0 ∧ a.cpu.readReg64 .lr = b.cpu.readReg64 .lr

private def stackEvent (pc before after : Word) : InstructionObservation :=
  ⟨pc, pc + 4#64, before, after, []⟩

private def allocateFrame : List Instr := [.addSubImm .W64 .SUB .sp .sp 48 false]

private def firstArguments : List Instr := [copy .x19 .x1, copy .x20 .x0] ++ arguments 0

private theorem args_observed (s : State) :
    decodedEvents firstArguments s = stepEvents s.pc s.sp [[], [], [], []] := by
  simp [firstArguments, arguments, copy, decodedEvents, stepEvents, nextEvent, instructionObservation,
    dataAccesses, Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.execLogicalShift, Arm64.evalAddSub,
    Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64, State.readReg, State.writeReg,
    State.readReg64, State.writeReg64, State.setPC, State.advancePC, BitVec.add_assoc]

private theorem first_trace (c : Invocation base) : decodedEvents beforeFirst c.cpu =
    frameEnterEvents base c.cpu.sp 96#64 ++
      ([stackEvent (base + 28#64) (c.cpu.sp - 96#64) (c.cpu.sp - 144#64)] ++
        stepEvents (base + 32#64) (c.cpu.sp - 144#64) [[], [], [], []]) := by
  rw [show beforeFirst = saveCode 96#64 ++ (allocateFrame ++ firstArguments) from rfl, decodedEvents_append,
    save_code_events _ _ c.stackAligned c.frame_aligned c.frame_write,
    enter_code _ _ c.stackAligned c.frame_aligned c.frame_write, decodedEvents_append, args_observed]
  rw [show runDecoded allocateFrame (enteredState c.cpu 96#64) = allocated (enteredState c.cpu 96#64) from
    Crypto.BlsFpCanonical.ARM64.StandardCall.allocate _]
  have allocTrace (u : State) : decodedEvents allocateFrame u = [stackEvent u.pc u.sp (u.sp - 48#64)] := by
    have effect := Crypto.BlsFpCanonical.ARM64.StandardCall.allocate u
    change Arm64.execInstWithSvc Arm64.noSyscalls (.addSubImm .W64 .SUB .sp .sp 48 false) u = allocated u at effect
    simp only [allocateFrame, decodedEvents, stackEvent, instructionObservation, dataAccesses, List.cons.injEq,
      InstructionObservation.mk.injEq, and_true, true_and]
    exact ⟨congrArg State.pc effect, congrArg State.sp effect⟩
  rw [allocTrace]
  change _ ++ ([stackEvent (c.cpu.pc + 28#64) (c.cpu.sp - 96#64) (c.cpu.sp - 96#64 - 48#64)] ++
    stepEvents (c.cpu.pc + 28#64 + 4#64) (c.cpu.sp - 96#64 - 48#64) [[], [], [], []]) = _
  rw [c.pc, BitVec.add_assoc, BitVec.sub_sub]
  rfl

private theorem child_agreement {a b : Invocation base} (same : SamePublic a b) (upper : Bool) {s t : State}
    (x : ChildPoint a upper s) (y : ChildPoint b upper t) :
    Crypto.BlsFpCanonical.ARM64.StandardCall.SamePublic x.invocation y.invocation := by
  change s.sp = t.sp ∧ (Crypto.BlsFpCanonical.ARM64.StandardCall.inputRegion s).base =
    (Crypto.BlsFpCanonical.ARM64.StandardCall.inputRegion t).base ∧ (Crypto.BlsFpCanonical.ARM64.StandardCall.outputRegion s).base =
      (Crypto.BlsFpCanonical.ARM64.StandardCall.outputRegion t).base ∧ s.readReg64 .lr = t.readReg64 .lr
  rw [x.stack, y.stack, same.1, x.input_region, y.input_region, coefficient_address, coefficient_address,
    same.2.2.1, x.output_region, y.output_region, scratch_address, scratch_address, same.1, x.link, y.link]
  exact ⟨rfl, rfl, rfl, rfl⟩

private theorem resume_middle {c : Invocation base} {a b d e : List InstructionObservation} {mid last : State}
    (r : Route c a b d e mid last) : mid.pc = base + 52#64 := r.lowerResult.returns.trans r.firstGate.link

private theorem middle_stack {c : Invocation base} {a b d e : List InstructionObservation} {mid last : State}
    (r : Route c a b d e mid last) : mid.sp = c.cpu.sp - 144#64 := r.lowerResult.abi.stack.trans r.firstGate.stack

private theorem result_trace {c : Invocation base} {a b d e f h : List InstructionObservation} {mid last : State}
    (p : FullPath c a b d e f h mid last) :
    f = resultEvents (base + 124#64) (c.cpu.sp - 144#64) (c.cpu.readReg64 .x1) := by
  have r := p.route
  have write : last.mem.canWrite (last.readReg64 .x19) 8 = true := by
    rw [r.target, keeps_writable r.linked]
    have out := caller_region_write _ _ c.outputValid c.writeOutput 0 8 (by change 0 + 8 ≤ 8; decide)
    simpa only [BitVec.add_zero] using out
  rw [p.selectObserves, emit_observes last (aligned_stack c last r.stack) (scratch_reads r.linked r.stack).first
    write, r.resumes, r.stack, r.target]

private theorem restore_trace {c : Invocation base} {a b d e f h : List InstructionObservation} {mid last : State}
    (p : FullPath c a b d e f h mid last) :
    h = [stackEvent (base + 140#64) (c.cpu.sp - 144#64) (c.cpu.sp - 96#64)] ++
      frameReturnEvents (base + 144#64) (c.cpu.sp - 96#64) 96#64 (c.cpu.readReg64 .lr) := by
  let s := emitted last
  have pc : s.pc = base + 140#64 := by
    rw [show s.pc = _ from p.route.emit.pc, p.route.resumes, BitVec.add_assoc]
    rfl
  have sp : s.sp = c.cpu.sp - 144#64 := p.route.emit.stack.trans p.route.stack
  have aligned : (released s).spAligned = true :=
    release_aligned _ (p.route.released_stack.trans (saved_address c.cpu)) c.frame_aligned
  rw [p.exitObserves, show epilogue = [.addSubImm .W64 .ADD .sp .sp 48 false] ++ restoreCode 96#64 from rfl,
    decodedEvents_append, release_effect, restore_code_events _ _ aligned p.route.frame_read]
  have ret := p.route.frame_contents 1
  have rest : (released s).sp = c.cpu.sp - 96#64 := p.route.released_stack.trans (saved_address c.cpu)
  have next : (released s).pc = base + 144#64 := by
    change s.pc + 4#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have releaseTrace : decodedEvents [.addSubImm .W64 .ADD .sp .sp 48 false] s =
      [stackEvent s.pc s.sp (released s).sp] := by
    have effect := release_effect s
    change Arm64.execInstWithSvc Arm64.noSyscalls (.addSubImm .W64 .ADD .sp .sp 48 false) s = released s at effect
    simp only [decodedEvents, stackEvent, instructionObservation, dataAccesses, List.cons.injEq,
      InstructionObservation.mk.injEq, and_true, true_and]
    exact ⟨congrArg State.pc effect, congrArg State.sp effect⟩
  rw [show emitted last = s from rfl, releaseTrace]
  change [stackEvent s.pc s.sp (released s).sp] ++ frameReturnEvents (released s).pc (released s).sp 96#64
    ((released s).mem.read64 ((released s).sp + 8#64)) = _
  rw [show (released s).mem.read64 ((released s).sp + 8#64) = c.cpu.readReg64 .lr from ret,
    pc, sp, next, rest]

private theorem first_public {a b : Invocation base} (same : SamePublic a b) :
    decodedEvents beforeFirst a.cpu ++ [instructionObservation firstCall (readyFirst a.cpu)] =
      decodedEvents beforeFirst b.cpu ++ [instructionObservation firstCall (readyFirst b.cpu)] := by
  rw [first_trace a, first_trace b, same.1]
  have x := first_facts a.cpu
  have y := first_facts b.cpu
  have pc : (readyFirst a.cpu).pc = (readyFirst b.cpu).pc := by rw [x.pc, y.pc, a.pc, b.pc]
  have sp : (readyFirst a.cpu).sp = (readyFirst b.cpu).sp := by rw [x.stack, y.stack, same.1]
  rw [show instructionObservation firstCall (readyFirst a.cpu) = instructionObservation firstCall (readyFirst b.cpu)
    from call_observation_public (BitVec.ofInt 64 (arm64CanonicalDelta - 48)) pc sp]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
theorem traces_equal {a b : Invocation base} (same : SamePublic a b)
    {a₁ b₁ d₁ e₁ f₁ h₁ a₂ b₂ d₂ e₂ f₂ h₂ : List InstructionObservation} {mid₁ last₁ mid₂ last₂ : State}
    (x : FullPath a a₁ b₁ d₁ e₁ f₁ h₁ mid₁ last₁) (y : FullPath b a₂ b₂ d₂ e₂ f₂ h₂ mid₂ last₂) :
    observations a₁ b₁ d₁ e₁ f₁ h₁ = observations a₂ b₂ d₂ e₂ f₂ h₂ := by
  have entry : a₁ = a₂ := by rw [x.route.firstObserves, y.route.firstObserves, first_public same]
  have lo := x.route.lowerTrace.same_public (child_agreement same false x.route.firstGate y.route.firstGate) y.route.lowerTrace
  have hi := x.route.upperTrace.same_public (child_agreement same true x.route.secondGate y.route.secondGate) y.route.upperTrace
  have pc : mid₁.pc = mid₂.pc := (resume_middle x.route).trans (resume_middle y.route).symm
  have sp : mid₁.sp = mid₂.sp := by rw [middle_stack x.route, middle_stack y.route, same.1]
  have gx := scratch_reads (x.route.first.append x.route.lower) (middle_stack x.route)
  have gy := scratch_reads (y.route.first.append y.route.lower) (middle_stack y.route)
  have ax := aligned_stack a mid₁ (middle_stack x.route)
  have ay := aligned_stack b mid₂ (middle_stack y.route)
  have px := prepare_effect mid₁ ax gx
  have py := prepare_effect mid₂ ay gy
  have branchPC : (prepared mid₁).pc = (prepared mid₂).pc := by rw [px.pc, py.pc, pc]
  have branchSP : (prepared mid₁).sp = (prepared mid₂).sp := by rw [px.stack, py.stack, sp]
  have between : d₁ = d₂ := by
    rw [x.route.secondObserves, y.route.secondObserves, middle_observes mid₁ ax gx,
      middle_observes mid₂ ay gy, pc, sp]
    rw [show instructionObservation secondCall (prepared mid₁) = instructionObservation secondCall (prepared mid₂)
      from call_observation_public (BitVec.ofInt 64 (arm64CanonicalDelta - 120)) branchPC branchSP]
  have store : f₁ = f₂ := by rw [result_trace x, result_trace y, same.1, same.2.1]
  have exit : h₁ = h₂ := by rw [restore_trace x, restore_trace y, same.1, same.2.2.2]
  rw [entry, lo, between, hi, store, exit]

end Crypto.BlsFp2Sgn0.ARM64
