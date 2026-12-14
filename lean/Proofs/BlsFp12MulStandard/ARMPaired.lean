import Proofs.BlsFp12MulStandard.ARMFinish

namespace Crypto.BlsFp12MulStandard.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Poly1305.ARM64 (callerEnter run_append reserveLocals)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append decodedEvents_length save_code_events
  enter_code enteredState frameEnterEvents frameMem)
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.BlsFp6Inverse.ARM64 (register_frame_of_saved)
open Crypto.BlsFp12Mul (element values)
open Crypto.BlsFp6Neg (readFp6)
open Crypto.AES128CTR.ARM64 (decoded_register_frame)

structure SamePublic (left right : State) : Prop where
  sp : left.sp = right.sp
  input : left.readReg64 .x0 = right.readReg64 .x0
  other : left.readReg64 .x1 = right.readReg64 .x1
  output : left.readReg64 .x2 = right.readReg64 .x2
  lr : left.readReg64 .lr = right.readReg64 .lr

theorem SamePublic.layout {s t : State} (same : SamePublic s t) : layout s = layout t := by
  unfold ARM64.layout frame
  rw [same.sp, same.input, same.other, same.output]

private theorem moves_events (s : State) :
    decodedEvents [move .x19 .x2, move .x20 .x0, move .x21 .x1] s = [quiet s.pc s.sp, quiet (s.pc + 4#64) s.sp, quiet (s.pc + 4#64 + 4#64) s.sp] := by
  simp (config := {decide := true}) [quiet, decodedEvents, instructionObservation, dataAccesses,
    move, Arm64.execInstWithSvc, Arm64.execLogicalShift, Arm64.evalLogical, State.readReg,
    State.writeReg, State.writeReg64, State.advancePC, BitVec.add_assoc]

private theorem reserve_observation (s : State) :
    instructionObservation (Crypto.Poly1305.ARM64.subImm .sp .sp 1152) s =
      ⟨s.pc, s.pc+4#64, s.sp, s.sp-1152#64, []⟩ := by
  simp [instructionObservation, dataAccesses, Crypto.Poly1305.ARM64.subImm, Arm64.execInstWithSvc,
    Arm64.execAddSubImm, Arm64.evalAddSub, State.readReg, State.writeReg, State.writeReg64,
    State.advancePC]
  exact addWithCarry64_sub s.sp 1152#64

def headEvents (pc sp : Address) : List InstructionObservation :=
  let work := sp - 1248#64
  frameEnterEvents pc sp 96#64 ++
    [⟨pc + 28#64, pc + 32#64, sp - 96#64, work, []⟩,
     quiet (pc + 32#64) work, quiet (pc + 36#64) work, quiet (pc + 40#64) work]

theorem capture_events {base : Address} (c : Invocation base) :
    decodedEvents enter c.cpu = headEvents base c.cpu.sp := by
  have aligned := Crypto.BlsFpToBytes.ARM64.stack_aligned_sub c.cpu.sp 96#64
    (eq_of_beq c.alignedSP) (by decide)
  rw [enter, callerEnter, List.append_assoc, decodedEvents_append,
    save_code_events _ _ c.alignedSP aligned (saved_write c),
    enter_code _ _ c.alignedSP aligned (saved_write c)]
  let q := enteredState c.cpu 96#64
  change frameEnterEvents c.cpu.pc c.cpu.sp 96#64 ++
    (instructionObservation (Crypto.Poly1305.ARM64.subImm .sp .sp 1152) q ::
      decodedEvents [move .x19 .x2, move .x20 .x0, move .x21 .x1]
        (Crypto.ChaCha20.ARM64.execute (Crypto.Poly1305.ARM64.subImm .sp .sp 1152) q)) = _
  rw [reserve_observation, Crypto.Poly1305.ARM64.reserve_locals, moves_events]
  have qPc : q.pc = base + 28#64 := congrArg (· + 28#64) c.pc
  have qSp : q.sp = c.cpu.sp - 96#64 := rfl
  have alloc : q.sp - 1152#64 = c.cpu.sp - 1248#64 := by rw [qSp, BitVec.sub_sub]; rfl
  have setupPc : (reserveLocals q 1152).pc = base + 32#64 := by
    change q.pc + 4#64 = _
    rw [qPc, BitVec.add_assoc]
    rfl
  have setupSp : (reserveLocals q 1152).sp = q.sp - 1152#64 := rfl
  rw [headEvents, c.pc, setupPc, setupSp, alloc, qPc, qSp]
  simp only [BitVec.add_assoc, show 28#64 + 4#64 = 32#64 from rfl, show 32#64 + 4#64 = 36#64 from rfl,
    show 36#64 + 4#64 = 40#64 from rfl]

def inputValue (s : State) := element s.mem ((layout s).base .input)
def otherValue (s : State) := element s.mem ((layout s).base .other)
def outputValue (origin out : State) := values out.mem ((layout origin).base .result)

private theorem captured_value {base : Address} (c : Invocation base) (cap : Captured c.cpu) :
    element (captured c.cpu).mem ((layout c.cpu).base .input) = inputValue c.cpu := by
  have low := captured_inputs c cap 0
  have high := captured_inputs c cap 1
  unfold coefficients Layout.address at low high
  rw [show BitVec.ofNat 64 (288 * (0 : Fin 2).val) = 0#64 from rfl, BitVec.add_zero] at low
  change readFp6 (captured c.cpu).mem (((layout c.cpu).base .input) + 288#64) =
    readFp6 c.cpu.mem (((layout c.cpu).base .input) + 288#64) at high
  unfold inputValue element
  rw [low, high]

private theorem captured_other {base : Address} (c : Invocation base) (cap : Captured c.cpu) :
    element (captured c.cpu).mem ((layout c.cpu).base .other) = otherValue c.cpu := by
  have low := captured_others c cap 0
  have high := captured_others c cap 1
  unfold coefficients Layout.address at low high
  rw [show BitVec.ofNat 64 (288 * (0 : Fin 2).val) = 0#64 from rfl, BitVec.add_zero] at low
  change readFp6 (captured c.cpu).mem (((layout c.cpu).base .other) + 288#64) =
    readFp6 c.cpu.mem (((layout c.cpu).base .other) + 288#64) at high
  unfold otherValue element
  rw [low, high]

structure SerialResult {base : Address} (c : Invocation base) (out : State) : Prop where
  value : outputValue c.cpu out = reference (inputValue c.cpu) (otherValue c.cpu)
  status : out.readReg64 .x0 = 0#64
  returns : out.pc = c.cpu.readReg64 .lr
  abi : ModeledCPUABI c.cpu out
  live : out.status = .Running
  outside : ∀ p, ¬((layout c.cpu).region .result).Contains p → ¬(frame c.cpu).Contains p →
    out.mem.cells p = c.cpu.mem.cells p

private theorem tail_result {base : Address} (c : Invocation base) {s : State} {trace}
    (cap : Captured c.cpu) (body : StagesResult base c.cpu (captured c.cpu) s stages trace)
    (tail : Finished c.cpu s) : SerialResult c (completed s) := by
  have referenceResult := Flow.output (valid_layout c)
    (show Flow (layout c.cpu) plan (captured c.cpu).mem s.mem from body.flow)
  have headFrame := decoded_register_frame (fun n => n == 18) enter c.cpu (by decide +kernel)
  have tailFrame := decoded_register_frame (fun n => n == 18) leave s (by decide +kernel)
  have stageFrame : Crypto.AES128CTR.ARM64.RegisterFrame (fun n => n == 18) (captured c.cpu) s := by
    refine ⟨?_, body.platform.2.1, body.platform.2.2.1, body.platform.2.2.2⟩
    intro r selected
    have exactReg : r = 18#5 := BitVec.eq_of_toNat_eq (beq_iff_eq.mp selected)
    subst r
    exact body.platform.1
  have platform := register_frame_of_saved ((headFrame.trans stageFrame).trans tailFrame) tail.savedWords
  refine ⟨?_, tail.status, tail.pc, ⟨?_, tail.sp, platform.vectors, platform.fpsr, platform.threadPointer⟩,
    tail.live, ?_⟩
  · unfold outputValue
    rw [tail.memory]
    exact referenceResult.trans (by rw [captured_value c cap, captured_other c cap])
  · funext i
    have covers : ∀ k : Fin 13,
        Crypto.BlsFp6Mul.ARM64.keepPlatform (BitVec.ofNat 5 (18 + k.val)).toNat = true ∨
        BitVec.ofNat 5 (18 + k.val) = 30#5 := by decide +kernel
    rcases covers i with selected | link
    · exact platform.regs _ selected
    · change (completed s).readReg64 (.gpr (BitVec.ofNat 5 (18 + i.val))) =
        c.cpu.readReg64 (.gpr (BitVec.ofNat 5 (18 + i.val)))
      rw [link]
      exact tail.savedWords ⟨1, by decide⟩
  · intro p out stack
    rw [tail.memory]
    exact (body.outside p (fun hit => stack (child_inside c p hit))
      (fun hit => stack (work_inside c p hit))
      (fun hit => stack (sums_inside c p hit)) out).trans
        (capture_outside c cap p (fun hit => stack (saved_inside c p hit)))

theorem stage_entry {base : Address} (c : Invocation base) :
    ∃ trace, LinkedExecution (imageAt base) c.cpu trace (captured c.cpu) ∧
      trace = headEvents base c.cpu.sp ∧ Cursor base c.cpu (captured c.cpu) 44 ∧
      Captured c.cpu ∧ CanonicalMemory (layout c.cpu) (captured c.cpu).mem [] := by
  have cap := capture_effect c
  obtain ⟨trace, seen, head⟩ := wrapper_fragment enter_checked
    (show c.cpu.pc = base + BitVec.ofNat 64 0 by simpa using c.pc)
    (c.loaded .wrapper) (cap.live.trans c.live)
  have ctx := (initial_context c).advance head (fun p member => capture_outside c cap p
    (fun collision => c.noConstantWrite p (.inr (saved_inside c p collision)) member))
  have next : Cursor base c.cpu (captured c.cpu) 44 :=
    ⟨by rw [cap.pc, c.pc], cap.live.trans c.live, cap.pointers, ctx⟩
  refine ⟨trace, head, seen.decoded_events.trans (capture_events c), next, cap, ?_⟩
  exact ⟨fun i => (captured_inputs c cap i).symm ▸ c.canonical i,
      fun i => (captured_others c cap i).symm ▸ c.canonicalOther i, fun _ never => by cases never⟩

private theorem exit_path {base : Address} (c : Invocation base) {s : State} {events}
    (cap : Captured c.cpu) (body : StagesResult base c.cpu (captured c.cpu) s stages events) :
    ∃ trace, LinkedExecution (imageAt base) s trace (completed s) ∧
      trace = exitEvents s.pc s.sp (c.cpu.readReg64 .lr) ∧ SerialResult c (completed s) := by
  have tail := finish c body.cursor (fun p held =>
    (body.outside p (saved_outside_child c p held) (saved_outside_work c p held)
      (saved_outside_sums c p held)
      (fun hit => c.outputStack p ⟨hit, saved_inside c p held⟩)).trans
        (congrArg (fun m : Arm64.Memory => m.cells p) cap.memory))
  obtain ⟨trace, seen, path⟩ := wrapper_fragment leave_checked body.cursor.pc
    (body.cursor.context.loaded .wrapper) tail.live
  exact ⟨trace, path, seen.decoded_events.trans tail.events, tail_result c cap body tail⟩

def instructionBound : Nat := 20 + stageBudget stages

set_option maxHeartbeats 10000000 in
theorem paired {base : Address} (c d : Invocation base) (same : SamePublic c.cpu d.cpu) :
    ∃ outL outR trace, trace.length ≤ instructionBound ∧
      LinkedExecution (imageAt base) c.cpu trace outL ∧ LinkedExecution (imageAt base) d.cpu trace outR ∧
      SerialResult c outL ∧ SerialResult d outR := by
  obtain ⟨a, headL, headObsL, stageL, capL, reducL⟩ := stage_entry c
  obtain ⟨b, headR, headObsR, stageR, capR, reducR⟩ := stage_entry d
  have sameHead : a = b := by rw [headObsL, headObsR, same.sp]
  obtain ⟨s, t, middle, budget, bodyL, bodyR⟩ := stages_pair c d same.layout stages 44 [] stageL stageR
    reducL reducR stages_checked (by decide +kernel) supported_plan
  obtain ⟨e, endL, endObsL, resultL⟩ := exit_path c capL bodyL
  obtain ⟨f, endR, endObsR, resultR⟩ := exit_path d capR bodyR
  have sameTail : e = f := by
    rw [endObsL, endObsR, bodyL.cursor.pc, bodyR.cursor.pc, bodyL.cursor.pointers.work,
      bodyR.cursor.pointers.work, same.sp, same.lr]
  refine ⟨completed s, completed t, a ++ (middle ++ e), ?_, headL.append (bodyL.path.append endL), ?_,
    resultL, resultR⟩
  · rw [headObsL, endObsL]
    have A : (headEvents base c.cpu.sp).length = 11 := rfl
    have B : (exitEvents s.pc s.sp (c.cpu.readReg64 .lr)).length = 9 := rfl
    simp only [List.length_append, A, B, instructionBound]
    omega
  · rw [sameHead, sameTail]
    exact headR.append (bodyR.path.append endR)

end Crypto.BlsFp12MulStandard.ARM64
