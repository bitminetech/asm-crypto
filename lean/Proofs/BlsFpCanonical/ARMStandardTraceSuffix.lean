import Proofs.BlsFpCanonical.ARMStandardReturn
import Proofs.HMACSHA256.ARM64FrameTrace

namespace Crypto.BlsFpCanonical.ARM64.StandardCall

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append restore_code_events frameReturnEvents restoreCode)
open Crypto.BlsFpNeg (Words)
open Crypto.BlsFpNeg.ARM64 (writeWords)

private def releaseEvents (pc stack link : Word) : List InstructionObservation :=
  [⟨pc, pc + 4#64, stack, stack + 48#64, []⟩] ++
  frameReturnEvents (pc + 4#64) (stack + 48#64) 96#64 link

private theorem tail_events_at (s : State) (aligned : (released s).spAligned = true)
    (read : ∀ i : Fin 12, (released s).mem.canRead ((released s).sp + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    decodedEvents afterCall s = releaseEvents s.pc s.sp ((released s).mem.read64 ((released s).sp + 8#64)) := by
  have split : afterCall = [.addSubImm .W64 .ADD .sp .sp 48 false] ++ restoreCode 96#64 := rfl
  rw [split, decodedEvents_append, release_effect, restore_code_events _ _ aligned read]
  have step : instructionObservation (.addSubImm .W64 .ADD .sp .sp 48 false) s =
      ⟨s.pc, s.pc + 4#64, s.sp, s.sp + 48#64, []⟩ := by
    unfold instructionObservation
    have same := release_effect s
    change Arm64.execInstWithSvc Arm64.noSyscalls (.addSubImm .W64 .ADD .sp .sp 48 false) s = _ at same
    rw [same]
    rfl
  rw [decodedEvents]
  simp only [step, decodedEvents, List.cons_append, List.nil_append]
  rfl

private theorem release_events_congr {pc next sp stack link ret : Word}
    (nextPC : pc = next) (nextSP : sp = stack) (target : link = ret) :
    releaseEvents pc sp link = releaseEvents next stack ret := by
  subst next stack ret
  rfl

private theorem release_address (s : State) {stack returnAddress : Word}
    (sp : (released s).sp = stack) (read : s.mem.read64 (stack + 8#64) = returnAddress) :
    (released s).mem.read64 ((released s).sp + 8#64) = returnAddress :=
  (congrArg (fun p => s.mem.read64 (p + 8#64)) sp).trans read

theorem suffix_at (s : State) {pc sp returnAddress : Word}
    (start : s.pc = pc) (stack : s.sp = sp)
    (alignment : (released s).spAligned = true)
    (read : ∀ i : Fin 12, (released s).mem.canRead ((released s).sp + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (link : (released s).mem.read64 ((released s).sp + 8#64) = returnAddress) :
    decodedEvents afterCall s = releaseEvents pc sp returnAddress :=
  (tail_events_at s alignment read).trans (release_events_congr start stack link)

attribute [local irreducible] multiplied called released

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
theorem suffix_events {base : Word} {c : Invocation base} (ready : CallReady c)
    (output : Words) (memory : (multiplied c.cpu).mem = writeWords
      (Crypto.BlsFpMul.ARM64.frameMemory (called c.cpu)) (outputRegion c.cpu).base output)
    (pc : (multiplied c.cpu).pc = base + 60#64)
    (childSP : (multiplied c.cpu).sp = locals c.cpu) :
    decodedEvents afterCall (multiplied c.cpu) =
    releaseEvents (base + 60#64) (locals c.cpu) (c.cpu.readReg64 .lr) := by
  have stack := released_stack childSP
  exact suffix_at (multiplied c.cpu) pc childSP
    (release_aligned (multiplied c.cpu) stack c.savedAligned)
    (fun i => release_readable (multiplied c.cpu) stack _ (frame_readable ready output memory i))
    (release_address (multiplied c.cpu) stack (frame_saved ready output memory 1))

end Crypto.BlsFpCanonical.ARM64.StandardCall
