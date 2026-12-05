import Proofs.BlsFp12Mul.ARMTrace

namespace Crypto.BlsFp12Mul.ARM64

open Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (callerLeave addImm release_locals releaseLocals)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append restore_code_events frameReturnEvents restoreCode)
open Crypto.BlsFp12Conjugate.ARM64 (pairSource pairTarget)

private theorem copy_code : copy = BlsG1Neg.ARM64.pairCode 18 := by decide +kernel

private theorem args_events (s : Arm64.State) :
    decodedEvents copyArgs s = [quiet s.pc s.sp, quiet (s.pc + 4#64) s.sp] := by
  simp (config := {decide := true}) [quiet, copyArgs, decodedEvents, instructionObservation, dataAccesses,
    addImm, Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.State.readReg,
    Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC, BitVec.add_assoc]

private theorem leaveEvent (s : Arm64.State) :
    instructionObservation (addImm .sp .sp 1152) s = ⟨s.pc, s.pc+4#64, s.sp, s.sp+1152#64, []⟩ := by
  simp [instructionObservation, dataAccesses, addImm, Arm64.execInstWithSvc, Arm64.execAddSubImm,
    Arm64.evalAddSub, addWithCarry64_add, Arm64.State.readReg, Arm64.State.writeReg,
    Arm64.State.writeReg64, Arm64.State.advancePC]

def tailObs (pc sp result link : Word) : List InstructionObservation :=
  [quiet pc sp, quiet (pc + 4#64) sp] ++
  BlsG1Neg.ARM64.pairEventsSeries 18 (pc + 8#64) sp (sp + 576#64) (result + 288#64) ++
  [⟨pc + 152#64, pc + 156#64, sp, sp + 1152#64, []⟩] ++
  frameReturnEvents (pc + 156#64) (sp + 1152#64) 96#64 link

attribute [local irreducible] runDecoded

set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
theorem tail_events {start s out : Arm64.State} (h : Completed start s out)
    (p : Pointers start s) :
    decodedEvents (copyArgs ++ copy ++ callerLeave 1152) s =
      tailObs s.pc s.sp (layout start).result (start.readReg64 .lr) := by
  obtain ⟨source, destination, stack, _, _, pc⟩ := copy_arguments s
  let here := atCopy s
  let after := afterCopy s
  let released := releaseLocals after 1152
  have grant : BlsG1Neg.ARM64.WordGrants here.mem (here.readReg64 .x11) (here.readReg64 .x12) 36 :=
    fun i fits => ⟨h.copying.read ⟨i, fits⟩, h.copying.write ⟨i, fits⟩⟩
  have copyTrace := BlsG1Neg.ARM64.series_events 18 here grant
  rw [← copy_code] at copyTrace
  change decodedEvents copy here = BlsG1Neg.ARM64.pairEventsSeries 18 here.pc here.sp
      (pairSource here) (pairTarget here) at copyTrace
  have ret := restore_code_events released 96#64 h.frameAlignment h.frameRead
  have linked : released.mem.read64 (released.sp + 8#64) = start.readReg64 .lr := h.frameLink
  rw [linked] at ret
  have sp : released.sp = s.sp + 1152#64 := by
    change after.sp + (1152#12).zeroExtend 64 = _
    rw [h.copying.stack]; rfl
  have point : released.pc = s.pc + 156#64 := by
    change after.pc + 4#64 = _
    rw [h.copying.pc, BitVec.add_assoc]; rfl
  rw [point, sp] at ret
  have cursor := h.copying.pc
  have stay := h.copying.stack
  rw [List.append_assoc, decodedEvents_append, decodedEvents_append, args_events]
  change [quiet s.pc s.sp, quiet (s.pc + 4#64) s.sp] ++
      (decodedEvents copy here ++ decodedEvents (callerLeave 1152) after) = _
  rw [copyTrace, source, destination, pc, stack, p.result]
  change _ ++ (_ ++ (instructionObservation (addImm .sp .sp 1152) after ::
    decodedEvents (restoreCode 96#64)
      (Crypto.ChaCha20.ARM64.execute (addImm .sp .sp 1152) after))) = _
  rw [leaveEvent, release_locals]
  change _ ++ (_ ++ (_ :: decodedEvents (restoreCode 96#64) released)) = _
  rw [ret, cursor, stay, BitVec.add_assoc]
  simp only [tailObs, List.append_assoc, List.singleton_append]
  rfl

theorem transcript_public {base : Word} (a b : Invocation base) (same : SamePublic a.cpu b.cpu)
    {outS outT : Arm64.State} {eventsS eventsT : List InstructionObservation}
    (one : Transcript base a.cpu outS eventsS) (two : Transcript base b.cpu outT eventsT) : eventsS = eventsT := by
  obtain ⟨s, h, m, t, cap, stages, tail, p, pc, finished, rfl⟩ := one.steps
  obtain ⟨s', h', m', t', cap', stages', tail', p', pc', finished', rfl⟩ := two.steps
  have head : h = h' := by
    rw [observed cap, observed cap', capture_events a, capture_events b, same.sp, same.layout]
  have ends : t = t' := by
    rw [observed tail, observed tail', tail_events finished p, tail_events finished' p',
      pc, pc', p.work, p'.work, same.layout, same.lr]
  rw [head, stages_public same stages stages', ends]

def stepsBound : Nat :=
  capture.length + (stagesCount stages + (copyArgs ++ copy ++ callerLeave 1152).length)

theorem transcript_count {base : Word} {s t : Arm64.State} {events}
    (trace : Transcript base s t events) : events.length = stepsBound := by
  obtain ⟨_, _, _, _, start, middle, finish, _, _, _, rfl⟩ := trace.steps
  simp only [stepsBound, List.length_append, start.event_count, stages_count middle, finish.event_count]

end Crypto.BlsFp12Mul.ARM64
