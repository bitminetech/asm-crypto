import Proofs.BlsSimpleSwu.ARMRun
import Proofs.HMACSHA256.ARM64FrameTrace

namespace Crypto.BlsSimpleSwu.ARM64

open Arm64 (Instr State)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append frameEnterEvents enteredState save_code_events
  enter_code writeWords_canRead)
open Crypto.Poly1305.ARM64 (callerEnter subImm reserveLocals reserve_locals)

private def quiet (pc sp : Address) : InstructionObservation :=
  ⟨pc, pc + 4#64, sp, sp, []⟩

private theorem moves_events (s : State) :
    decodedEvents [move .x19 .x0, move .x20 .x1,
      .adr false .x21 (BitVec.ofNat 64 (arm64TableDelta - 40))] s = [quiet s.pc s.sp, quiet (s.pc + 4#64) s.sp, quiet (s.pc + 8#64) s.sp] := by
  simp (config := {decide := true}) [quiet, decodedEvents, instructionObservation, dataAccesses,
    move, Arm64.execInstWithSvc, Arm64.execLogicalShift, Arm64.evalLogical, State.readReg,
    State.writeReg, State.writeReg64, State.advancePC, BitVec.add_assoc]

private theorem reserve_event (s : State) :
    instructionObservation (subImm .sp .sp 880) s = ⟨s.pc, s.pc + 4#64, s.sp, s.sp - 880#64, []⟩ := by
  simp [instructionObservation, dataAccesses, subImm, Arm64.execInstWithSvc, Arm64.execAddSubImm,
    Arm64.evalAddSub, State.readReg, State.writeReg, State.writeReg64, State.advancePC]
  exact addWithCarry64_sub s.sp 880#64

def captureEvents (pc sp : Address) : List InstructionObservation :=
  let work := sp - 976#64
  frameEnterEvents pc sp 96#64 ++
    [⟨pc + 28#64, pc + 32#64, sp - 96#64, work, []⟩,
     quiet (pc + 32#64) work, quiet (pc + 36#64) work, quiet (pc + 40#64) work]

theorem captured_events {base : Address} (c : Invocation base) :
    decodedEvents capture c.cpu = captureEvents base c.cpu.sp := by
  have aligned := Crypto.BlsFpToBytes.ARM64.stack_aligned_sub c.cpu.sp 96#64
    (eq_of_beq c.alignedSP) (by decide)
  rw [Crypto.BlsSimpleSwu.ARM64.capture, callerEnter, List.append_assoc, decodedEvents_append,
    save_code_events _ _ c.alignedSP aligned (save_grants c),
    enter_code _ _ c.alignedSP aligned (save_grants c)]
  let q := enteredState c.cpu 96#64
  change frameEnterEvents c.cpu.pc c.cpu.sp 96#64 ++
    (instructionObservation (subImm .sp .sp 880) q ::
      decodedEvents [move .x19 .x0, move .x20 .x1,
      .adr false .x21 (BitVec.ofNat 64 (arm64TableDelta - 40))] (execute (subImm .sp .sp 880) q)) = _
  rw [reserve_event, reserve_locals, moves_events]
  have qPc : q.pc = base + 28#64 := congrArg (· + 28#64) c.atEntry
  have qSp : q.sp = c.cpu.sp - 96#64 := rfl
  have allocated : q.sp - 880#64 = c.cpu.sp - 976#64 := by rw [qSp, BitVec.sub_sub]; rfl
  have setupPC : (reserveLocals q 880).pc = base + 32#64 := by
    change q.pc + 4#64 = _
    rw [qPc, BitVec.add_assoc]
    rfl
  have setupSP : (reserveLocals q 880).sp = q.sp - 880#64 := rfl
  rw [captureEvents, c.atEntry, setupPC, setupSP, allocated, qPc, qSp]
  simp only [BitVec.add_assoc, show 28#64 + 4#64 = 32#64 from rfl, show 32#64 + 4#64 = 36#64 from rfl,
    show 32#64 + 8#64 = 40#64 from rfl]


theorem entry_path {base : Address} (c : Invocation base) :
    LinkedExecution (imageAt base) c.cpu (captureEvents base c.cpu.sp) (captured c.cpu) ∧
    LocalState base c.cpu (captured c.cpu) 44 := by
  have h := capture_effect c.cpu c.alignedSP (local_aligned c 96#64 (by decide)) (save_grants c)
  obtain ⟨events,replay,path⟩ := wrapper_segment entry_checked
    (show c.cpu.pc = base + BitVec.ofNat 64 0 by simpa using c.atEntry)
    (c.loaded .wrapper) (h.live.trans c.live)
  have trace : events = captureEvents base c.cpu.sp :=
    (Crypto.BlsG2Neg.ARM64.replay_observes replay).trans (captured_events c)
  rw [trace] at path
  have keep (p : Address) (away : ¬(frame c.cpu).Contains p) :
      (captured c.cpu).mem.cells p = c.cpu.mem.cells p := by
    rw [h.memory]
    exact saved_exterior c p away
  refine ⟨path, ⟨?_, h.stack, h.output, h.input, ?_, h.live.trans c.live⟩, ?_, ?_, keep⟩
  · rw [h.pc, c.atEntry]
  · rw [h.table, c.atEntry]; rfl
  · exact (initial_context c).advance path
      (fun p hit => keep p (fun held => c.separated p (.inr held) (.inl hit)))
      (fun p ⟨k, hit⟩ => keep p (fun held => c.separated p (.inr held) (.inr (.inr ⟨k,hit⟩))))
  · intro p _
    rw [h.memory]

theorem capture_length (pc sp : Address) : (captureEvents pc sp).length = 11 := rfl

#print axioms captured_events
#print axioms entry_path
#print axioms capture_length

end Crypto.BlsSimpleSwu.ARM64
