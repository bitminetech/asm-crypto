import Proofs.KzgBlobToPoly.ARMIterationTrace
import Proofs.KzgBlobToPoly.ARMFinish
import Proofs.HMACSHA256.ARM64FrameTrace

set_option autoImplicit false

namespace Crypto.Kzg.BlobToPoly.ARM64

open Arm64
open Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append saveCode save_code_events
  enteredState enter_code restore_code_events)
open Crypto.ChaCha20.ARM64 (execute)

private theorem status_trace (s : State) :
    failingTailTrace s =
      [⟨s.pc, s.pc + (if s.readReg64 .x0 = 0 then 4#64 else 16#64), s.sp, s.sp, []⟩] := by
  change [instructionObservation testStatus s] = _
  unfold instructionObservation
  change ([⟨s.pc, (execute testStatus s).pc, s.sp, (execute testStatus s).sp, []⟩] : List InstructionObservation) = _
  rw [status_effect]
  rfl

private theorem latch_trace (s : State) :
    decodedEvents increment s =
      [⟨s.pc, s.pc + 4#64, s.sp, s.sp, []⟩,
        ⟨s.pc + 4#64, s.pc - 24#64, s.sp, s.sp, []⟩] := by
  have loc : (advanced s).pc = s.pc - 24#64 := by rw [advance_effect]; rfl
  change ([⟨s.pc, s.pc + 4#64, s.sp, s.sp, []⟩,
    ⟨s.pc + 4#64, (advanced s).pc, s.sp, s.sp, []⟩] : List InstructionObservation) = _
  rw [loc]

theorem success_matched {base : Word} {c d : Invocation base} {s t : State} {i : Nat}
    (same : SamePublic c d) (left : Cursor c s i) (right : Cursor d t i) (done : i = c.n) :
    successfulTailTrace s = successfulTailTrace t := by
  have iD : i = d.n := done.trans same.count
  have leftPC : (tested s).pc = base + 76#64 := by
    rw [test_address left (by omega), if_pos (by omega : c.n ≤ i)]
  have rightPC : (tested t).pc = base + 76#64 := by
    rw [test_address right (by omega), if_pos (by omega : d.n ≤ i)]
  have equalPC := leftPC.trans rightPC.symm
  have stack : (tested s).sp = (tested t).sp := by
    rw [test_effect, test_effect]
    change s.sp = t.sp
    exact left.stack.trans ((congrArg (· - 96#64) same.stack).trans right.stack.symm)
  have tail (u : State) : decodedEvents [success] u =
      [⟨u.pc, u.pc + 4#64, u.sp, u.sp, []⟩] := rfl
  rw [successfulTailTrace, successfulTailTrace, test_trace same left right (by omega),
    tail, tail, equalPC, stack]

theorem failure_matched {s t : State} (pc : s.pc = t.pc) (stack : s.sp = t.sp)
    (left : s.readReg64 .x0 = 10) (right : t.readReg64 .x0 = 10) :
    failingTailTrace s = failingTailTrace t := by
  rw [status_trace, status_trace, pc, stack, left, right]

theorem resume_matched {s t : State} (pc : s.pc = t.pc) (stack : s.sp = t.sp)
    (left : s.readReg64 .x0 = 0) (right : t.readReg64 .x0 = 0) :
    resumeTrace s = resumeTrace t := by
  have paired : failingTailTrace s = failingTailTrace t := by
    rw [status_trace, status_trace, pc, stack, left, right]
  unfold resumeTrace
  rw [paired, latch_trace, latch_trace, status_effect, status_effect, left, right]
  change failingTailTrace t ++ [⟨s.pc + 4#64, _, s.sp, s.sp, []⟩, ⟨_, _, s.sp, s.sp, []⟩] =
    failingTailTrace t ++ [⟨t.pc + 4#64, _, t.sp, t.sp, []⟩, ⟨_, _, t.sp, t.sp, []⟩]
  rw [pc, stack]
  rfl

private def entryTail : List Instr :=
  [move .x19 .x0, move .x20 .x1, move .x21 .x2, .moveWide .W64 .MOVZ .x22 0 0]

private theorem entry_tail_trace {s t : State} (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents entryTail s = decodedEvents entryTail t := by
  simp only [entryTail, decodedEvents, instructionObservation, dataAccesses]
  congr 2 <;> first | exact pc | exact sp |
    simp [execInstWithSvc, execMoveWide, execLogicalShift, evalLogical, State.readReg,
      State.writeReg, State.advancePC, State.readReg64, State.writeReg64, State.setPC, move, pc, sp]

theorem entry_matched {base : Word} {c d : Invocation base} (same : SamePublic c d) :
    decodedEvents enter c.cpu = decodedEvents enter d.cpu := by
  let a := save_grants c
  let b := save_grants d
  have pc := c.pc.trans d.pc.symm
  change decodedEvents (saveCode 96#64 ++ entryTail) c.cpu =
    decodedEvents (saveCode 96#64 ++ entryTail) d.cpu
  rw [decodedEvents_append, decodedEvents_append,
    save_code_events _ _ a.aligned a.saveAligned a.writes, save_code_events _ _ b.aligned b.saveAligned b.writes,
    enter_code _ _ a.aligned a.saveAligned a.writes, enter_code _ _ b.aligned b.saveAligned b.writes, pc, same.stack]
  apply congrArg (_ ++ ·)
  exact entry_tail_trace (congrArg (· + 28#64) pc) (congrArg (· - 96#64) same.stack)

theorem leave_matched {base : Word} {c d : Invocation base} {s t : State} (same : SamePublic c d)
    (one : ExitPoint c s) (two : ExitPoint d t)
    (progressA : Progress c s (outputs c).length) (progressB : Progress d t (outputs d).length) :
    decodedEvents leave s = decodedEvents leave t := by
  have a := return_grants one progressA
  have b := return_grants two progressB
  have pc := one.pc.trans two.pc.symm
  have sp := one.stack.trans ((congrArg (· - 96#64) same.stack).trans two.stack.symm)
  have linkA : s.mem.read64 (s.sp + 8#64) = c.cpu.readReg64 .lr := a.preserved 1
  have linkB : t.mem.read64 (t.sp + 8#64) = d.cpu.readReg64 .lr := b.preserved 1
  change decodedEvents (Crypto.HMACSHA256.ARM64.restoreCode 96) s =
    decodedEvents (Crypto.HMACSHA256.ARM64.restoreCode 96) t
  rw [restore_code_events _ _ a.aligned a.readable, restore_code_events _ _ b.aligned b.readable,
    linkA, linkB, pc, sp, same.link]

end Crypto.Kzg.BlobToPoly.ARM64
