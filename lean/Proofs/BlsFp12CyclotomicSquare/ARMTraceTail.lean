import Proofs.BlsFp12CyclotomicSquare.ARMTrace

namespace Crypto.BlsFp12CyclotomicSquare.ARM64

open Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (callerLeave addImm release_locals releaseLocals)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append restore_code_events frameReturnEvents restoreCode)
open Crypto.BlsFp12Conjugate.ARM64 (pairSource pairTarget)

set_option maxRecDepth 16000

private theorem leaveEvent (s : Arm64.State) :
    instructionObservation (addImm .sp .sp 768) s = ⟨s.pc, s.pc+4#64, s.sp, s.sp+768#64, []⟩ := by
  simp [instructionObservation, dataAccesses, addImm, Arm64.execInstWithSvc, Arm64.execAddSubImm,
    Arm64.evalAddSub, addWithCarry64_add, Arm64.State.readReg, Arm64.State.writeReg,
    Arm64.State.writeReg64, Arm64.State.advancePC]

def tailObs (pc sp link : Word) : List InstructionObservation :=
  ⟨pc, pc + 4#64, sp, sp + 768#64, []⟩ ::
    frameReturnEvents (pc + 4#64) (sp + 768#64) 96#64 link

attribute [local irreducible] runDecoded

theorem tail_events {start s out : Arm64.State} (h : Completed start s out) :
    decodedEvents (callerLeave 768) s = tailObs s.pc s.sp (start.readReg64 .lr) := by
  let released := releaseLocals s 768
  have ret := restore_code_events released 96#64 h.frameAlignment h.frameRead
  have linked : released.mem.read64 (released.sp + 8#64) = start.readReg64 .lr := h.frameLink
  rw [linked] at ret
  change instructionObservation (addImm .sp .sp 768) s ::
    decodedEvents (restoreCode 96#64)
      (Crypto.ChaCha20.ARM64.execute (addImm .sp .sp 768) s) = _
  rw [leaveEvent, release_locals]
  change _ :: decodedEvents (restoreCode 96#64) released = _
  rw [ret]
  rfl

theorem transcript_public {base : Word} (a b : Invocation base) (same : SamePublic a.cpu b.cpu)
    {outS outT : Arm64.State} {eventsS eventsT : List InstructionObservation}
    (one : Transcript base a.cpu outS eventsS) (two : Transcript base b.cpu outT eventsT) : eventsS = eventsT := by
  obtain ⟨s, h, m, t, cap, stages, tail, p, pc, finished, rfl⟩ := one.steps
  obtain ⟨s', h', m', t', cap', stages', tail', p', pc', finished', rfl⟩ := two.steps
  have head : h = h' := by
    rw [observed cap, observed cap', capture_events a, capture_events b, same.sp, same.layout]
  have ends : t = t' := by
    rw [observed tail, observed tail', tail_events finished, tail_events finished',
      pc, pc', p.work, p'.work, same.layout, same.lr]
  rw [head, stages_public same stages stages', ends]

def stepsBound : Nat :=
  capture.length + (stagesCount stages + (callerLeave 768).length)

theorem transcript_count {base : Word} {s t : Arm64.State} {events}
    (trace : Transcript base s t events) : events.length = stepsBound := by
  obtain ⟨_, _, _, _, start, middle, finish, _, _, _, rfl⟩ := trace.steps
  simp only [stepsBound, List.length_append, start.event_count, stages_count middle, finish.event_count]

end Crypto.BlsFp12CyclotomicSquare.ARM64
