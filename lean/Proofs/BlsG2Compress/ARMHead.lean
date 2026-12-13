import Proofs.BlsG2Compress.ARMInvocation

namespace Crypto.BlsG2Compress.ARM64

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsG1Double.ARM64 (compare)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256 (regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append frameMem writeWords_canRead
  writeWords_outside enter_code enteredState frameEnterEvents save_code_events)
open Crypto.Poly1305.ARM64 (run_append callerEnter subImm reserveLocals reserve_locals)
open Crypto.BlsFp12Conjugate.ARM64 (move)

def afterHead (s : State) := runDecoded entry s

theorem saved_valid {base : Address} (c : Invocation base) : (savedArea c.cpu).Valid :=
  regionSlice_valid _ _ _ (frame_valid c) (by change 1760 + 96 ≤ 1856; decide)

theorem saved_inside {base : Address} (c : Invocation base) :
    ∀ p, (savedArea c.cpu).Contains p → (frame c.cpu).Contains p :=
  regionSlice_inside _ _ _ (frame_valid c) (by change 1760 + 96 ≤ 1856; decide)

private theorem saved_writes {base : Address} (c : Invocation base) (i : Fin 12) :
    c.cpu.mem.canWrite (c.cpu.sp - 96#64 + BitVec.ofNat 64 (8 * Fin.val i)) 8 = true := by
  have grant := caller_region_write c.cpu.mem (savedArea c.cpu) (saved_valid c)
    (fun p held => c.writeFrame p (saved_inside c p held)) (8 * Fin.val i) 8
    (by change 8 * Fin.val i + 8 ≤ 96; have := i.isLt; omega)
  rw [saved_area_eq] at grant
  exact grant

theorem capture_facts {base : Address} (c : Invocation base) : CaptureFacts c.cpu (captured c.cpu) :=
  capture_effect c.cpu c.alignedSP
    (Crypto.BlsFpToBytes.ARM64.StandardCall.stack_aligned_sub c.cpu.sp 96#64 (eq_of_beq c.alignedSP) (by decide)) (saved_writes c)

theorem captured_outside {base : Address} (c : Invocation base) {p : Address}
    (outside : ¬(savedArea c.cpu).Contains p) : (captured c.cpu).mem.cells p = c.cpu.mem.cells p := by
  have delta := caller_outside_delta _ (saved_valid c) p outside
  rw [saved_area_eq] at delta
  rw [(capture_facts c).memory, frameMem]
  exact writeWords_outside _ _ _ 12 p delta

theorem head_scan_reads {base : Address} (c : Invocation base) (i : Fin 12) :
    (captured c.cpu).mem.canRead
      ((captured c.cpu).readReg64 .x19 + 192#64 + BitVec.ofNat 64 (8 * Fin.val i)) 8 = true := by
  have cap := capture_facts c
  rw [cap.memory, cap.input, frameMem, BitVec.add_assoc, ← show BitVec.ofNat 64 192 = 192#64 from rfl,
    ← BitVec.ofNat_add]
  apply writeWords_canRead
  apply caller_region_read c.cpu.mem (input c.cpu) c.validInput c.readInput
  change 192 + 8 * Fin.val i + 8 ≤ 288
  have := i.isLt
  omega

theorem head_parts (s : State) : afterHead s = marked (captured s) := by
  unfold afterHead entry captured marked scanned
  rw [List.append_assoc, run_append, run_append]

structure HeadResult (base : Address) (s : State) : Prop where
  cursor : Cursor base s (afterHead s) 128
  memory : (afterHead s).mem = frameMem s 96#64
  infinity : (afterHead s).readReg64 .x21 = BitVec.ofNat 64
    (((readWords (captured s).mem (s.readReg64 .x0 + 192#64)).orReduce |||
      (readWords (captured s).mem (s.readReg64 .x0 + 240#64)).orReduce) == 0#64).toNat

theorem head_effect {base : Address} (c : Invocation base) : HeadResult base c.cpu := by
  let saved := captured c.cpu
  let folded := scanned saved
  let flags := execute compare folded
  have cap := capture_facts c
  have scanned := (scan_effect saved (head_scan_reads c)).1
  obtain ⟨cInput, cOutput, cStack, cMem, cPC, cLive⟩ := compare_effect folded
  obtain ⟨_, fInput, fOutput, fStack, fMem, fPC, fLive⟩ := flag_effect flags
  have value := scan_flag saved (head_scan_reads c)
  rw [cap.input] at value
  have step : afterHead c.cpu = execute infinityFlag flags := head_parts _
  have cursor : Cursor base c.cpu (afterHead c.cpu) 128 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [step]
    · rw [fPC, cPC, scanned.pc, cap.pc, c.atEntry, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]; rfl
    · exact fStack.trans (cStack.trans (scanned.stack.trans cap.stack))
    · exact fLive.trans (cLive.trans (scanned.live.trans (cap.live.trans c.live)))
    · exact fInput.trans (cInput.trans (scanned.input.trans cap.input))
    · exact fOutput.trans (cOutput.trans (scanned.output.trans cap.output))
  exact ⟨cursor, by rw [step, fMem, cMem, scanned.memory, cap.memory], by rw [head_parts]; exact value⟩

theorem linked_head {base : Address} (c : Invocation base) :
    LinkedExecution (imageAt base) c.cpu (decodedEvents entry c.cpu) (afterHead c.cpu) ∧
    Context base c.cpu (afterHead c.cpu) := by
  have start : c.cpu.pc = base + BitVec.ofNat 64 0 := by simpa using c.atEntry
  have result := head_effect c
  obtain ⟨events, replay, path⟩ := wrapper_segment entry_decodes start (c.loaded .wrapper) result.cursor.live
  have keeps (p : Address) (notSaved : ¬(savedArea c.cpu).Contains p) : (afterHead c.cpu).mem.cells p = c.cpu.mem.cells p := by
    rw [result.memory, ← (capture_facts c).memory]
    exact captured_outside c notSaved
  refine ⟨Crypto.BlsG2Neg.ARM64.replay_observes replay ▸ path, (initial_context c).advance path ?_ ?_⟩
  · intro p held
    exact keeps p (fun h => c.stackInput p ⟨held, saved_inside c p h⟩)
  · intro p held
    exact keeps p (fun h => c.noConstantWrite p (.inr (saved_inside c p h)) held)

private def quiet (pc sp : Address) : InstructionObservation := ⟨pc, pc + 4#64, sp, sp, []⟩

private theorem moves_events (s : State) :
    decodedEvents [move .x19 .x0, move .x20 .x1] s = [quiet s.pc s.sp, quiet (s.pc + 4#64) s.sp] := by
  simp (config := {decide := true}) [quiet, decodedEvents, instructionObservation, dataAccesses,
    move, Arm64.execInstWithSvc, Arm64.execLogicalShift, Arm64.evalLogical, State.readReg,
    State.writeReg, State.writeReg64, State.advancePC, BitVec.add_assoc]

private theorem reserve_observation (s : State) :
    instructionObservation (subImm .sp .sp 208) s = ⟨s.pc, s.pc + 4#64, s.sp, s.sp - 208#64, []⟩ := by
  simp [instructionObservation, dataAccesses, subImm, Arm64.execInstWithSvc, Arm64.execAddSubImm,
    Arm64.evalAddSub, State.readReg, State.writeReg, State.writeReg64, State.advancePC]
  exact addWithCarry64_sub s.sp 208#64

private def captureEvents (pc sp : Address) : List InstructionObservation :=
  let work := sp - 304#64
  frameEnterEvents pc sp 96#64 ++
    [⟨pc + 28#64, pc + 32#64, sp - 96#64, work, []⟩,
     quiet (pc + 32#64) work, quiet (pc + 36#64) work]

private theorem capture_trace {base : Address} (c : Invocation base) :
    decodedEvents capture c.cpu = captureEvents base c.cpu.sp := by
  have aligned := Crypto.BlsFpToBytes.ARM64.StandardCall.stack_aligned_sub c.cpu.sp 96#64
    (eq_of_beq c.alignedSP) (by decide)
  rw [capture, callerEnter, List.append_assoc, decodedEvents_append,
    save_code_events _ _ c.alignedSP aligned (saved_writes c),
    enter_code _ _ c.alignedSP aligned (saved_writes c)]
  let q := enteredState c.cpu 96#64
  change frameEnterEvents c.cpu.pc c.cpu.sp 96#64 ++
    (instructionObservation (subImm .sp .sp 208) q ::
      decodedEvents [move .x19 .x0, move .x20 .x1]
        (Crypto.ChaCha20.ARM64.execute (subImm .sp .sp 208) q)) = _
  rw [reserve_observation, reserve_locals, moves_events]
  have qPc : q.pc = base + 28#64 := congrArg (· + 28#64) c.atEntry
  have qSp : q.sp = c.cpu.sp - 96#64 := rfl
  have alloc : q.sp - 208#64 = c.cpu.sp - 304#64 := by rw [qSp, BitVec.sub_sub]; rfl
  have setupPc : (reserveLocals q 208).pc = base + 32#64 := by
    change q.pc + 4#64 = _
    rw [qPc, BitVec.add_assoc]
    rfl
  have setupSp : (reserveLocals q 208).sp = q.sp - 208#64 := rfl
  rw [captureEvents, c.atEntry, setupPc, setupSp, alloc, qPc, qSp]
  simp only [BitVec.add_assoc, show 28#64 + 4#64 = 32#64 from rfl, show 32#64 + 4#64 = 36#64 from rfl]

def headEvents (pc sp source : Address) : List InstructionObservation :=
  let work := sp - 304#64
  captureEvents pc sp ++
    [quiet (pc + 40#64) work, quiet (pc + 44#64) work] ++
    pairEvents (pc + 48#64) work (source + 192#64) 6 ++
    [quiet (pc + 120#64) work, quiet (pc + 124#64) work]

set_option maxRecDepth 15000 in
theorem head_trace {base : Address} (c : Invocation base) :
    decodedEvents entry c.cpu = headEvents base c.cpu.sp (input c.cpu).base := by
  have cap := capture_facts c
  have ⟨scannedFacts, trace⟩ := scan_effect (captured c.cpu) (head_scan_reads c)
  have ⟨_, _, stack, _, pc, _⟩ := compare_effect (scanned (captured c.cpu))
  unfold entry
  rw [List.append_assoc, decodedEvents_append, decodedEvents_append, capture_trace]
  change captureEvents base c.cpu.sp ++
    (decodedEvents scan (captured c.cpu) ++
      [instructionObservation compare (scanned (captured c.cpu)),
        instructionObservation infinityFlag (execute compare (scanned (captured c.cpu)))]) = _
  rw [trace, compare_observation, flag_observation, pc, stack, scannedFacts.pc, scannedFacts.stack,
    cap.pc, cap.stack, cap.input, c.atEntry]
  simp only [headEvents, input, quiet, observation, BitVec.add_assoc, List.append_assoc,
    show 40#64 + 4#64 = 44#64 from rfl, show 40#64 + 8#64 = 48#64 from rfl,
    show 40#64 + 80#64 = 120#64 from rfl, show 120#64 + 4#64 = 124#64 from rfl,
    show 4#64 + 4#64 = 8#64 from rfl, show 120#64 + 8#64 = 128#64 from rfl,
    show 124#64 + 4#64 = 128#64 from rfl]


end Crypto.BlsG2Compress.ARM64
