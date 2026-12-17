import Proofs.BlsG2Uncompress.ARMHead
import Proofs.BlsG2Uncompress.ARMBytes
import Proofs.BlsG2Uncompress.ARMHeaderBranches

namespace Crypto.BlsG2Uncompress.ARM64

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
    decodedEvents [move .x19 .x0, move .x20 .x1] s = [quiet s.pc s.sp, quiet (s.pc + 4#64) s.sp] := by
  simp (config := {decide := true}) [quiet, decodedEvents, instructionObservation, dataAccesses,
    move, Arm64.execInstWithSvc, Arm64.execLogicalShift, Arm64.evalLogical, State.readReg,
    State.writeReg, State.writeReg64, State.advancePC, BitVec.add_assoc]

private theorem reserve_event (s : State) :
    instructionObservation (subImm .sp .sp 400) s = ⟨s.pc, s.pc + 4#64, s.sp, s.sp - 400#64, []⟩ := by
  simp [instructionObservation, dataAccesses, subImm, Arm64.execInstWithSvc, Arm64.execAddSubImm,
    Arm64.evalAddSub, State.readReg, State.writeReg, State.writeReg64, State.advancePC]
  exact addWithCarry64_sub s.sp 400#64

private def captureEvents (pc sp : Address) : List InstructionObservation :=
  let work := sp - 496#64
  frameEnterEvents pc sp 96#64 ++
    [⟨pc + 28#64, pc + 32#64, sp - 96#64, work, []⟩,
     quiet (pc + 32#64) work, quiet (pc + 36#64) work]

private theorem captured_events {base : Address} (c : Invocation base) :
    decodedEvents saveArguments c.cpu = captureEvents base c.cpu.sp := by
  have aligned := Crypto.BlsFpToBytes.ARM64.stack_aligned_sub c.cpu.sp 96#64
    (eq_of_beq c.alignedSP) (by decide)
  rw [save_shape, Crypto.BlsG2Uncompress.ARM64.capture, callerEnter, List.append_assoc, decodedEvents_append,
    save_code_events _ _ c.alignedSP aligned (save_grants c),
    enter_code _ _ c.alignedSP aligned (save_grants c)]
  let q := enteredState c.cpu 96#64
  change frameEnterEvents c.cpu.pc c.cpu.sp 96#64 ++
    (instructionObservation (subImm .sp .sp 400) q ::
      decodedEvents [move .x19 .x0, move .x20 .x1] (execute (subImm .sp .sp 400) q)) = _
  rw [reserve_event, reserve_locals, moves_events]
  have qPc : q.pc = base + 28#64 := congrArg (· + 28#64) c.atEntry
  have qSp : q.sp = c.cpu.sp - 96#64 := rfl
  have allocated : q.sp - 400#64 = c.cpu.sp - 496#64 := by rw [qSp, BitVec.sub_sub]; rfl
  have setupPC : (reserveLocals q 400).pc = base + 32#64 := by
    change q.pc + 4#64 = _
    rw [qPc, BitVec.add_assoc]
    rfl
  have setupSP : (reserveLocals q 400).sp = q.sp - 400#64 := rfl
  rw [captureEvents, c.atEntry, setupPC, setupSP, allocated, qPc, qSp]
  simp only [BitVec.add_assoc, show 28#64 + 4#64 = 32#64 from rfl, show 32#64 + 4#64 = 36#64 from rfl]

private def headerReadEvent (pc sp source : Address) : InstructionObservation :=
  ⟨pc, pc + 4#64, sp, sp, [⟨false, source, 1⟩]⟩

def headEvents (pc sp source : Address) : List InstructionObservation :=
  captureEvents pc sp ++ [headerReadEvent (pc + 40#64) (sp - 496#64) source]

theorem head_events_length (pc sp source : Address) : (headEvents pc sp source).length = 11 := by
  rfl

private theorem read_event (s : State) (allowed : s.mem.canRead (s.readReg64 .x19) 1 = true) :
    decodedEvents readHeader s = [headerReadEvent s.pc s.sp (s.readReg64 .x19)] := by
  have decoded : readHeader = [Arm64.Instr.ldr .W32 .B8 false .x21 (.Offset .x19 0)] := read_header_shape
  rw [decoded]
  simp only [decodedEvents, instructionObservation]
  have effect := read_header_effect s allowed
  rw [decoded] at effect
  simp only [runDecoded] at effect
  rw [effect]
  simp [headerReadEvent, dataAccesses, Arm64.evalAddrMode,
    Arm64.State.advancePC, Arm64.State.writeReg64, Arm64.MemWidth.bytes]

theorem head_trace {base : Address} (c : Invocation base) :
    decodedEvents (saveArguments ++ readHeader) c.cpu =
      headEvents base c.cpu.sp (input c.cpu).base := by
  have alignment := Crypto.BlsFpToBytes.ARM64.stack_aligned_sub c.cpu.sp 96#64 (eq_of_beq c.alignedSP) (by decide)
  let s := runDecoded saveArguments c.cpu
  have capture := save_effect c.cpu c.alignedSP alignment (save_grants c)
  have atInput : (input c.cpu).Contains (input c.cpu).base := by
    simpa using caller_region_contains_offset (input c.cpu) c.inputValid 0 (by change 0 < 96; decide)
  have read : s.mem.canRead (s.readReg64 .x19) 1 = true := by
    change (runDecoded saveArguments c.cpu).mem.canRead ((runDecoded saveArguments c.cpu).readReg64 .x19) 1 = true
    rw [capture.memory, capture.input]
    exact writeWords_canRead _ _ _ _ _ _ (c.readInput _ atInput)
  rw [decodedEvents_append, captured_events, read_event s read, capture.pc, capture.stack, capture.input, c.atEntry]
  rfl

theorem head_linked {base : Address} (c : Invocation base) :
    LinkedExecution (imageAt base) c.cpu (headEvents base c.cpu.sp (input c.cpu).base) (headState c.cpu) := by
  have pc : c.cpu.pc = base + BitVec.ofNat 64 0 := by simpa using c.atEntry
  obtain ⟨events, replay, path⟩ := wrapper_segment head_decodes pc (c.loaded .wrapper) (head_effect c).live
  rw [← head_trace c, ← Crypto.BlsG2Neg.ARM64.replay_observes replay]
  exact path

theorem head_pair {base : Address} (a b : Invocation base) (same : SamePublic a.cpu b.cpu) :
    ∃ events, LinkedExecution (imageAt base) a.cpu events (headState a.cpu) ∧
      LinkedExecution (imageAt base) b.cpu events (headState b.cpu) := by
  refine ⟨_, head_linked a, ?_⟩
  rw [same.stack, same.inputAddress]
  exact head_linked b

#print axioms head_events_length
#print axioms head_trace
#print axioms head_linked
#print axioms head_pair

end Crypto.BlsG2Uncompress.ARM64
