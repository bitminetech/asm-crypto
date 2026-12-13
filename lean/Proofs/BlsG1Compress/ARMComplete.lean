import Proofs.BlsG1Compress.ARMOutput
import Proofs.BlsFp6Inverse.ARMSavedFrame

namespace Crypto.BlsG1Compress.ARM64

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.AES128CTR.ARM64 (decoded_register_frame)
open Crypto.HMACSHA256 (regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_length frameMem read64_eq_of_cells savedRegister writeWords_word)

def afterEmit (s : State) : State := runDecoded emit s

def finishEvents (s : State) : List InstructionObservation :=
  decodedEvents emit s ++ decodedEvents finish (afterEmit s)

structure SerialResult (base : Address) (origin out : State) : Prop where
  value : (readWords out.mem (output origin).base).bytes = reference (point origin)
  status : out.readReg64 .x0 = 0#64
  returns : out.pc = origin.readReg64 .lr
  abi : ModeledCPUABI origin out
  live : out.status = .Running
  outside : ∀ p, ¬(frame origin).Contains p → ¬(output origin).Contains p → out.mem.cells p = origin.mem.cells p

structure TailResult (base : Address) (origin s : State) : Prop where
  run : LinkedExecution (imageAt base) s (finishEvents s) (returned (afterEmit s))
  result : SerialResult base origin (returned (afterEmit s))
  observable : finishEvents s = emitEvents s.pc s.sp (output origin).base ++
    returnEvents (s.pc + 24#64) s.sp (origin.readReg64 .lr)

private theorem emit_access {base : Address} (c : Invocation base) {s : State} (body : BodyResult base c.cpu s) :
    s.spAligned = true ∧ s.mem.canRead (s.sp + 96#64) 8 = true ∧
      s.mem.canRead (s.readReg64 .x19) 1 = true ∧ s.mem.canWrite (s.readReg64 .x19) 1 = true := by
  have align : s.spAligned = true := by
    rw [State.spAligned, body.cursor.stack,
      Crypto.BlsFpToBytes.ARM64.stack_aligned_sub _ _ (eq_of_beq c.alignedSP) (by decide)]
    decide
  have valid : (signArea c.cpu).Valid := regionSlice_valid _ _ _ (frame_valid c) (by change 1376+8 ≤ 1488; decide)
  have signInside (p : Address) (held : (signArea c.cpu).Contains p) : (frame c.cpu).Contains p :=
    regionSlice_inside _ _ _ (frame_valid c) (by change 1376+8 ≤ 1488; decide) p held
  have signRead := caller_region_read s.mem (signArea c.cpu) valid
    (fun p held => body.context.read p (c.readFrame p (signInside p held))) 0 8 (by change 0 + 8 ≤ 8; decide)
  rw [sign_area_eq] at signRead
  simp only [BitVec.add_zero] at signRead
  have starts : (output c.cpu).Contains (output c.cpu).base := by
    simpa only [BitVec.add_zero] using caller_region_contains_offset (output c.cpu) c.validOutput 0 (by change 0 < 48; decide)
  refine ⟨align, by rw [body.cursor.stack]; exact signRead, ?_, ?_⟩
  · rw [body.cursor.output]
    exact body.context.read _ (c.readOutput _ starts)
  · rw [body.cursor.output]
    exact body.context.write _ (c.writeOutput _ starts)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8500000 in
theorem tail_result {base : Address} (c : Invocation base) {s : State} (body : BodyResult base c.cpu s) :
    TailResult base c.cpu s := by
  obtain ⟨align, signRead, outputRead, outputWrite⟩ := emit_access c body
  have emitted := emit_effect s align signRead outputRead outputWrite
  obtain ⟨first, serialEmit, pathEmit⟩ := wrapper_segment emit_decodes body.cursor.pc
    (body.context.loaded .wrapper) (emitted.live.trans body.cursor.live)
  have outputBase : (output c.cpu).Contains (output c.cpu).base := by
    simpa only [BitVec.add_zero] using caller_region_contains_offset (output c.cpu) c.validOutput 0 (by change 0 < 48; decide)
  have storeOutside (p : Address) (outside : ¬(output c.cpu).Contains p) :
      (afterEmit s).mem.cells p = s.mem.cells p := by
    have distinct : p ≠ (output c.cpu).base := fun eq => outside (eq ▸ outputBase)
    change (runDecoded emit s).mem.cells p = _
    rw [emitted.memory, body.cursor.output]
    exact cells_write8_outside _ _ _ _ distinct
  have stable (p : Address) (held : (savedArea c.cpu).Contains p) :
      (afterEmit s).mem.cells p = (frameMem c.cpu 96#64).cells p :=
    (storeOutside p (fun h => c.stackOutput p ⟨h, saved_inside c p held⟩)).trans (body.calleeSave p held)
  have here : (afterEmit s).pc = base + BitVec.ofNat 64 152 := by
    change (runDecoded emit s).pc = _
    rw [emitted.pc, body.cursor.pc, BitVec.add_assoc]
    rfl
  have loaded := pathEmit.keeps_code (body.context.loaded .wrapper)
  have readGrant (i : Fin 12) :
      (afterEmit s).mem.canRead (c.cpu.sp - 96#64 + BitVec.ofNat 64 (8 * Fin.val i)) 8 = true := by
    rw [← show (savedArea c.cpu).base = c.cpu.sp - 96#64 from congrArg Region.base (saved_area_eq c.cpu)]
    exact caller_region_read _ _ (saved_valid c)
      (fun p held => Crypto.BlsFp2Inverse.ARM64.keeps_read pathEmit p 1
        (body.context.read p (c.readFrame p (saved_inside c p held)))) _ _ (by
      change 8 * Fin.val i + 8 ≤ 96
      have := i.isLt
      omega)
  have saved (i : Fin 12) : (afterEmit s).mem.read64 (c.cpu.sp - 96#64 + BitVec.ofNat 64 (8 * Fin.val i)) =
      c.cpu.readReg64 (savedRegister i.val) := by
    have val : (afterEmit s).mem.read64 (c.cpu.sp - 96#64 + BitVec.ofNat 64 (8 * Fin.val i)) =
        (frameMem c.cpu 96#64).read64 (c.cpu.sp - 96#64 + BitVec.ofNat 64 (8 * Fin.val i)) := by
      apply read64_eq_of_cells
      intro j
      apply stable
      rw [← show (savedArea c.cpu).base = c.cpu.sp - 96#64 from congrArg Region.base (saved_area_eq c.cpu),
        BitVec.add_assoc, ← BitVec.ofNat_add]
      exact caller_region_contains_offset _ (saved_valid c) _ (by
        change 8 * Fin.val i + Fin.val j < 96
        have := i.isLt
        have := j.isLt
        omega)
    rw [val, frameMem]
    exact writeWords_word _ _ _ 12 i.val i.isLt (by decide)
  have stack : (afterEmit s).sp = c.cpu.sp - 208#64 := emitted.stack.trans body.cursor.stack
  have live : (afterEmit s).status = .Running := emitted.live.trans body.cursor.live
  have tail := finish_effect c.cpu (afterEmit s) stack c.alignedSP live readGrant saved
  obtain ⟨last, serialTail, pathTail⟩ := wrapper_segment finish_decodes here loaded tail.live
  have stored : (readWords (afterEmit s).mem (output c.cpu).base).bytes = reference (point c.cpu) :=
    emitted_encoding c body emitted
  have platformStore : Platform s (afterEmit s) := decoded_register_frame _ _ _ (by decide +kernel)
  have platformTail : Platform (afterEmit s) (returned (afterEmit s)) := decoded_register_frame _ _ _ (by decide +kernel)
  have platform := Crypto.BlsFp6Inverse.ARM64.register_frame_of_saved
    ((body.platform.trans platformStore).trans platformTail) tail.saved
  refine ⟨?_, ⟨?_, tail.status, tail.pc, ⟨?_, tail.stack, platform.vectors, platform.fpsr, platform.threadPointer⟩,
      tail.live, ?_⟩, ?_⟩
  · unfold finishEvents
    rw [← Crypto.BlsG2Neg.ARM64.replay_observes serialEmit, ← Crypto.BlsG2Neg.ARM64.replay_observes serialTail]
    exact pathEmit.append pathTail
  · rw [tail.memory]
    exact stored
  · funext i
    have covers : ∀ k : Fin 13, Crypto.BlsFp6Mul.ARM64.keepPlatform (BitVec.ofNat 5 (18 + k.val)).toNat = true ∨
        BitVec.ofNat 5 (18 + k.val) = 30#5 := by decide +kernel
    rcases covers i with selected | link
    · exact platform.regs _ selected
    · change (returned (afterEmit s)).readReg64 (.gpr (BitVec.ofNat 5 (18 + i.val))) =
        c.cpu.readReg64 (.gpr (BitVec.ofNat 5 (18 + i.val)))
      rw [link]
      exact tail.saved ⟨1, by decide⟩
  · intro p outsideStack outsideOutput
    rw [tail.memory, storeOutside p outsideOutput]
    exact body.outside p outsideStack outsideOutput
  · unfold finishEvents
    have nextPC : (afterEmit s).pc = s.pc + 24#64 := emitted.pc
    have nextSP : (afterEmit s).sp = s.sp := emitted.stack
    rw [emit_trace _ align signRead outputRead outputWrite, tail.events, nextPC, nextSP, body.cursor.output]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 6000000 in
theorem completed_pair {base : Address} (a b : Invocation base) (same : SamePublic a.cpu b.cpu) :
    ∃ outA outB observed, observed.length ≤ 1087 + Crypto.BlsG1Affine.ARM64.instructionBound ∧
      LinkedExecution (imageAt base) a.cpu observed outA ∧ LinkedExecution (imageAt base) b.cpu observed outB ∧
      SerialResult base a.cpu outA ∧ SerialResult base b.cpu outB := by
  obtain ⟨s, t, start, bound, pathA, pathB, bodyA, bodyB⟩ := body_pair a b same
  have left := tail_result a bodyA
  have right := tail_result b bodyB
  have equivalent : finishEvents s = finishEvents t := by
    rw [left.observable, right.observable, bodyA.cursor.pc, bodyB.cursor.pc,
      bodyA.cursor.stack, bodyB.cursor.stack, same.stack, same.output, same.returnAddress]
  refine ⟨returned (afterEmit s), returned (afterEmit t), start ++ finishEvents s, ?_,
    pathA.append left.run, ?_, left.result, right.result⟩
  · simp only [List.length_append, finishEvents, decodedEvents_length]
    have emitLen : emit.length = 6 := by decide +kernel
    have finishLen : finish.length = 9 := by decide +kernel
    rw [emitLen, finishLen]
    omega
  · rw [equivalent]
    exact pathB.append right.run

end Crypto.BlsG1Compress.ARM64
