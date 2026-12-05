import Proofs.BlsFp12Frobenius.ARMPublicLane

namespace Crypto.BlsFp12Frobenius.ARM64

open Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (callerEnter reserveLocals reserve_locals subImm)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append save_code_events enter_code enteredState
  frameEnterEvents)

private theorem capture_moves (s : Arm64.State) :
    decodedEvents [Crypto.BlsFp12Conjugate.ARM64.move .x19 .x0, Crypto.BlsFp12Conjugate.ARM64.move .x20 .x1,
      .adr false .x21 (BitVec.ofInt 64 (arm64PowersDelta - 40)), .moveWide .W64 .MOVZ .x22 0 0] s =
      [quiet s.pc s.sp, quiet (s.pc + 4#64) s.sp, quiet (s.pc + 8#64) s.sp, quiet (s.pc + 12#64) s.sp] := by
  simp (config := {decide := true}) [quiet, decodedEvents, instructionObservation, dataAccesses,
    Crypto.BlsFp12Conjugate.ARM64.move, Arm64.execInstWithSvc, Arm64.execLogicalShift, Arm64.evalLogical,
    Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC, BitVec.add_assoc]

private theorem reserve_observation (s : Arm64.State) :
    instructionObservation (subImm .sp .sp 96) s = ⟨s.pc, s.pc + 4#64, s.sp, s.sp - 96#64, []⟩ := by
  simp [instructionObservation, dataAccesses, subImm, Arm64.execInstWithSvc,
    Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.State.readReg,
    Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC]
  exact addWithCarry64_sub s.sp 96#64

def captureEvents (base sp : Word) :=
  frameEnterEvents base sp 96#64 ++
    [⟨base + 28#64, base + 32#64, sp - 96#64, sp - 192#64, []⟩,
      quiet (base + 32#64) (sp - 192#64), quiet (base + 36#64) (sp - 192#64),
      quiet (base + 40#64) (sp - 192#64), quiet (base + 44#64) (sp - 192#64)]

set_option maxRecDepth 14000 in
theorem capture_events {base : Word} (c : Invocation base) :
    decodedEvents capture c.cpu = captureEvents base c.cpu.sp := by
  rw [capture, callerEnter, List.append_assoc, decodedEvents_append,
    save_code_events _ _ c.stackAligned c.saveAligned (frame_write c),
    enter_code _ _ c.stackAligned c.saveAligned (frame_write c)]
  let q := enteredState c.cpu 96#64
  change frameEnterEvents c.cpu.pc c.cpu.sp 96#64 ++
    (instructionObservation (subImm .sp .sp 96) q ::
      decodedEvents [Crypto.BlsFp12Conjugate.ARM64.move .x19 .x0, Crypto.BlsFp12Conjugate.ARM64.move .x20 .x1,
        .adr false .x21 (BitVec.ofInt 64 (arm64PowersDelta - 40)), .moveWide .W64 .MOVZ .x22 0 0]
        (Crypto.ChaCha20.ARM64.execute (subImm .sp .sp 96) q)) = _
  rw [reserve_observation, reserve_locals, capture_moves]
  have framePc : q.pc = base + 28#64 := congrArg (· + 28#64) c.pc
  have frameSp : q.sp = c.cpu.sp - 96#64 := rfl
  have work : q.sp - 96#64 = c.cpu.sp - 192#64 := by rw [frameSp]; bv_omega
  have moveSp : (reserveLocals q 96).sp = c.cpu.sp - 192#64 := work
  have movePc : (reserveLocals q 96).pc = base + 32#64 := by
    change q.pc + 4#64 = _
    rw [framePc, BitVec.add_assoc]
    rfl
  rw [c.pc, work, framePc, frameSp, moveSp, movePc]
  simp only [captureEvents, BitVec.add_assoc, show 28#64 + 4#64 = 32#64 from rfl,
    show 32#64 + 4#64 = 36#64 from rfl, show 32#64 + 8#64 = 40#64 from rfl,
    show 32#64 + 12#64 = 44#64 from rfl]

theorem loop_public {base : Word} (c d : Invocation base) (same : SamePublic c.cpu d.cpu)
    {n : Nat} {s t : Arm64.State} {a b : List InstructionObservation}
    (left : LoopTrace base c.cpu n s a) (right : LoopTrace base d.cpu n t b) : a = b := by
  induction left generalizing t b with
  | start =>
    cases right
    rw [capture_events c, capture_events d, same.sp]
  | @step j s prepS prodS earlyS prepObsS mulObsS fits walked readyS conjS scratchS prodTraceS doneS ih =>
    cases right with
    | step _ walkedT readyT conjT scratchT prodTraceT doneT =>
      let i : Fin 6 := ⟨j, fits⟩
      rw [ih walkedT, prepare_public c d i same readyS readyT conjS conjT,
        product_public i same scratchS scratchT prodTraceS prodTraceT,
        count_public i same doneS.pointers doneT.pointers doneS.pc doneT.pc]

theorem transcript_public {base : Word} (c d : Invocation base) (same : SamePublic c.cpu d.cpu)
    {a b : List InstructionObservation}
    (left : Transcript base c.cpu a) (right : Transcript base d.cpu b) : a = b := by
  obtain ⟨_, events, body, rfl⟩ := left.body
  obtain ⟨_, others, otherBody, rfl⟩ := right.body
  rw [loop_public c d same body otherBody]
  have exit : returnEvents base c.cpu = returnEvents base d.cpu := by
    simp only [returnEvents, same.sp, same.scratch, same.link]
  rw [exit]

end Crypto.BlsFp12Frobenius.ARM64
