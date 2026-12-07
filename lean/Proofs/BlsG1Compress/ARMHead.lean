import Proofs.BlsG1Compress.ARMInvocation
import Proofs.BlsG1Double.ARMZeroTrace

namespace Crypto.BlsG1Compress.ARM64

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsFpMul.ARM64 (TableReads)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsG1Double.ARM64 (zeroTest zero_effect scanEvents zero_trace)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256 (regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append frameMem writeWords_canRead
  writeWords_outside enter_code enteredState frameEnterEvents save_code_events)
open Crypto.Poly1305.ARM64 (run_append callerEnter subImm reserveLocals reserve_locals)
open Crypto.BlsFp12Conjugate.ARM64 (move)

def afterHead (s : State) := runDecoded entry s

theorem saved_valid {base : Address} (c : Invocation base) : (savedArea c.cpu).Valid :=
  regionSlice_valid _ _ _ (frame_valid c) (by change 1392 + 96 ≤ 1488; decide)

theorem saved_inside {base : Address} (c : Invocation base) :
    ∀ p, (savedArea c.cpu).Contains p → (frame c.cpu).Contains p :=
  regionSlice_inside _ _ _ (frame_valid c) (by change 1392 + 96 ≤ 1488; decide)

private theorem saved_writes {base : Address} (c : Invocation base) (i : Fin 12) :
    c.cpu.mem.canWrite (c.cpu.sp - 96#64 + BitVec.ofNat 64 (8 * Fin.val i)) 8 = true := by
  have grant := caller_region_write c.cpu.mem (savedArea c.cpu) (saved_valid c)
    (fun p held => c.writeFrame p (saved_inside c p held)) (8 * Fin.val i) 8
    (by change 8 * Fin.val i + 8 ≤ 96; have := i.isLt; omega)
  rw [saved_area_eq] at grant
  exact grant

theorem capture_facts {base : Address} (c : Invocation base) : CaptureResult c.cpu (captured c.cpu) :=
  capture_effect c.cpu c.alignedSP
    (Crypto.BlsFpToBytes.ARM64.stack_aligned_sub c.cpu.sp 96#64 (eq_of_beq c.alignedSP) (by decide)) (saved_writes c)

theorem captured_outside {base : Address} (c : Invocation base) {p : Address}
    (outside : ¬(savedArea c.cpu).Contains p) : (captured c.cpu).mem.cells p = c.cpu.mem.cells p := by
  have delta := caller_outside_delta _ (saved_valid c) p outside
  rw [saved_area_eq] at delta
  rw [(capture_facts c).memory, frameMem]
  exact writeWords_outside _ _ _ 12 p delta

theorem head_scan_reads {base : Address} (c : Invocation base) :
    TableReads (captured c.cpu).mem ((captured c.cpu).readReg64 .x20 + 96#64) := by
  have cap := capture_facts c
  have read (i : Fin 6) : (captured c.cpu).mem.canRead
      ((captured c.cpu).readReg64 .x20 + 96#64 + BitVec.ofNat 64 (8 * Fin.val i)) 8 = true := by
    rw [cap.memory, cap.input, frameMem, BitVec.add_assoc, ← show BitVec.ofNat 64 96 = 96#64 from rfl,
      ← BitVec.ofNat_add]
    apply writeWords_canRead
    apply caller_region_read c.cpu.mem (input c.cpu) c.validInput c.readInput
    change 96 + 8 * Fin.val i + 8 ≤ 144
    have := i.isLt
    omega
  have first := read 0
  change (captured c.cpu).mem.canRead ((captured c.cpu).readReg64 .x20 + 96#64 + 0#64) 8 = true at first
  rw [BitVec.add_zero] at first
  exact ⟨first, read 1, read 2, read 3, read 4, read 5⟩

theorem head_parts (s : State) : afterHead s = marked (runDecoded zeroTest (captured s)) := by
  unfold afterHead entry captured
  rw [run_append, run_append]
  rfl

structure HeadResult (base : Address) (s : State) : Prop where
  cursor : Cursor base s (afterHead s) 92
  memory : (afterHead s).mem = frameMem s 96#64
  infinity : (afterHead s).readReg64 .x21 = BitVec.ofNat 64
    ((readWords (captured s).mem (s.readReg64 .x0 + 96#64)).value == 0).toNat

theorem head_effect {base : Address} (c : Invocation base) : HeadResult base c.cpu := by
  have cap := capture_facts c
  obtain ⟨flag, out, inp, sp, mem, pc, live⟩ := zero_flag _ (head_scan_reads c)
  rw [cap.input] at flag
  have cursor : Cursor base c.cpu (afterHead c.cpu) 92 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [head_parts]
    · rw [pc, cap.pc, c.atEntry, BitVec.add_assoc]; rfl
    · exact sp.trans cap.stack
    · exact live.trans (cap.live.trans c.live)
    · exact inp.trans cap.input
    · exact out.trans cap.output
  exact ⟨cursor, by rw [head_parts, mem, cap.memory], by rw [head_parts]; exact flag⟩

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
    decodedEvents [move .x20 .x0, move .x19 .x1] s = [quiet s.pc s.sp, quiet (s.pc + 4#64) s.sp] := by
  simp (config := {decide := true}) [quiet, decodedEvents, instructionObservation, dataAccesses,
    move, Arm64.execInstWithSvc, Arm64.execLogicalShift, Arm64.evalLogical, State.readReg,
    State.writeReg, State.writeReg64, State.advancePC, BitVec.add_assoc]

private theorem reserve_observation (s : State) :
    instructionObservation (subImm .sp .sp 112) s = ⟨s.pc, s.pc + 4#64, s.sp, s.sp - 112#64, []⟩ := by
  simp [instructionObservation, dataAccesses, subImm, Arm64.execInstWithSvc, Arm64.execAddSubImm,
    Arm64.evalAddSub, State.readReg, State.writeReg, State.writeReg64, State.advancePC]
  exact addWithCarry64_sub s.sp 112#64

private def captureEvents (pc sp : Address) : List InstructionObservation :=
  let work := sp - 208#64
  frameEnterEvents pc sp 96#64 ++
    [⟨pc + 28#64, pc + 32#64, sp - 96#64, work, []⟩,
     quiet (pc + 32#64) work, quiet (pc + 36#64) work]

private theorem capture_trace {base : Address} (c : Invocation base) :
    decodedEvents capture c.cpu = captureEvents base c.cpu.sp := by
  have aligned := Crypto.BlsFpToBytes.ARM64.stack_aligned_sub c.cpu.sp 96#64
    (eq_of_beq c.alignedSP) (by decide)
  rw [capture, callerEnter, List.append_assoc, decodedEvents_append,
    save_code_events _ _ c.alignedSP aligned (saved_writes c),
    enter_code _ _ c.alignedSP aligned (saved_writes c)]
  let q := enteredState c.cpu 96#64
  change frameEnterEvents c.cpu.pc c.cpu.sp 96#64 ++
    (instructionObservation (subImm .sp .sp 112) q ::
      decodedEvents [move .x20 .x0, move .x19 .x1]
        (Crypto.ChaCha20.ARM64.execute (subImm .sp .sp 112) q)) = _
  rw [reserve_observation, reserve_locals, moves_events]
  have qPc : q.pc = base + 28#64 := congrArg (· + 28#64) c.atEntry
  have qSp : q.sp = c.cpu.sp - 96#64 := rfl
  have alloc : q.sp - 112#64 = c.cpu.sp - 208#64 := by rw [qSp, BitVec.sub_sub]; rfl
  have setupPc : (reserveLocals q 112).pc = base + 32#64 := by
    change q.pc + 4#64 = _
    rw [qPc, BitVec.add_assoc]
    rfl
  have setupSp : (reserveLocals q 112).sp = q.sp - 112#64 := rfl
  rw [captureEvents, c.atEntry, setupPc, setupSp, alloc, qPc, qSp]
  simp only [BitVec.add_assoc, show 28#64 + 4#64 = 32#64 from rfl, show 32#64 + 4#64 = 36#64 from rfl]

def headEvents (pc sp source : Address) : List InstructionObservation :=
  let work := sp - 208#64
  captureEvents pc sp ++ scanEvents (pc + 40#64) work (source + 96#64) ++ [quiet (pc + 88#64) work]

set_option maxRecDepth 15000 in
set_option maxHeartbeats 6500000 in
theorem head_trace {base : Address} (c : Invocation base) :
    decodedEvents entry c.cpu = headEvents base c.cpu.sp (input c.cpu).base := by
  have cap := capture_facts c
  have scan := zero_effect _ (head_scan_reads c)
  have flag (s : State) : instructionObservation infinityFlag s = quiet s.pc s.sp := by
    change (⟨s.pc, (marked s).pc, s.sp, (marked s).sp, []⟩ : InstructionObservation) = _
    obtain ⟨_, _, _, sp, _, pc, _⟩ := flag_effect s
    rw [sp, pc]
    rfl
  unfold entry
  rw [List.append_assoc, decodedEvents_append, decodedEvents_append, capture_trace]
  change captureEvents base c.cpu.sp ++
    (decodedEvents zeroTest (captured c.cpu) ++ [instructionObservation infinityFlag
      (runDecoded zeroTest (captured c.cpu))]) = _
  rw [zero_trace _ (head_scan_reads c), flag, scan.pc, scan.stack, cap.pc, cap.stack, cap.input, c.atEntry,
    BitVec.add_assoc, show 40#64 + 48#64 = 88#64 from rfl]
  unfold headEvents input
  rw [List.append_assoc]

end Crypto.BlsG1Compress.ARM64
