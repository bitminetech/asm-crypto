import Proofs.BlsFpPow.ARMStandardEntry
import Proofs.HMACSHA256.ARM64FrameTrace

namespace Crypto.BlsFpPow.ARM64.Standard

open Crypto.BlsFpPow.ARM64 (savedArea saved_base)
open Crypto.Kzg.FrInverse.ARM64 (subregion_member subregion_valid)

open Arm64
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256.ARM64 (saveCode decodedEvents decodedEvents_append save_code_events frameEnterEvents
  enter_code enteredState)
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.Poly1305.ARM64 (subImm)

private theorem save_aligned {base : Word} (c : Invocation base) :
    (c.cpu.sp - 96#64) &&& 15#64 = 0#64 :=
  Crypto.BlsFpToBytes.ARM64.stack_aligned_sub c.cpu.sp 96#64 (beq_iff_eq.mp c.stackAligned) (by decide)

private theorem save_write {base : Word} (c : Invocation base) (i : Fin 12) :
    c.cpu.mem.canWrite (c.cpu.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
  have valid : (savedArea c.cpu).Valid := subregion_valid c.validStack (by change 848 + 96 ≤ 944; decide)
  rw [← saved_base]
  exact caller_region_write _ _ valid
    (fun p here => c.stackWrite p (subregion_member c.validStack (by change 848 + 96 ≤ 944; decide) here))
    _ _ (by change 8 * i.val + 8 ≤ 96; have := i.isLt; omega)

private def captureEvents (base sp : Word) : List InstructionObservation :=
  frameEnterEvents base sp 96#64 ++
    [⟨base + 28#64, base + 32#64, sp - 96#64, sp - 912#64, []⟩,
     ⟨base + 32#64, base + 36#64, sp - 912#64, sp - 912#64, []⟩,
     ⟨base + 36#64, base + 40#64, sp - 912#64, sp - 912#64, []⟩]

private theorem capture_scalar_events (s : State) :
    decodedEvents [subImm .sp .sp 816, move .x19 .x2, move .x20 .x1] s =
      [⟨s.pc, s.pc + 4#64, s.sp, s.sp - 816#64, []⟩,
       ⟨s.pc + 4#64, s.pc + 8#64, s.sp - 816#64, s.sp - 816#64, []⟩,
       ⟨s.pc + 8#64, s.pc + 12#64, s.sp - 816#64, s.sp - 816#64, []⟩] := by
  simp (config := {decide := true}) [decodedEvents, instructionObservation, dataAccesses, subImm, move,
    execInstWithSvc, execAddSubImm, execLogicalShift, evalLogical, evalAddSub, State.readReg, State.writeReg,
    State.readReg64, State.writeReg64, State.advancePC, State.setPC, BitVec.add_assoc]
  rw [show 18446744073709550799#64 = ~~~(816#64) from rfl, addWithCarry64_sub]

set_option maxRecDepth 13000 in
private theorem capture_observes {base : Word} (c : Invocation base) :
    decodedEvents capture c.cpu = captureEvents base c.cpu.sp := by
  rw [capture, decodedEvents_append, save_code_events _ _ c.stackAligned (save_aligned c) (save_write c),
    enter_code _ _ c.stackAligned (save_aligned c) (save_write c), capture_scalar_events]
  have pc : (enteredState c.cpu 96#64).pc = c.cpu.pc + 28#64 := rfl
  have sp : (enteredState c.cpu 96#64).sp = c.cpu.sp - 96#64 := rfl
  simp only [pc, sp, c.pc, captureEvents, BitVec.add_assoc, BitVec.sub_sub]
  rfl

set_option maxRecDepth 15000 in
theorem capture_paired {base : Word} (c d : Invocation base) (sp : c.cpu.sp = d.cpu.sp) :
    ∃ events, events.length = 10 ∧ LinkedExecution (imageAt base) c.cpu events (captured c.cpu) ∧
      LinkedExecution (imageAt base) d.cpu events (captured d.cpu) := by
  have outS := capture_effect c.cpu c.stackAligned (save_aligned c) (save_write c)
  have outT := capture_effect d.cpu d.stackAligned (save_aligned d) (save_write d)
  have liveS : (runDecoded capture c.cpu).status = .Running := (congrArg State.status outS).trans
    ((captured_fields c.cpu).status.trans c.live)
  have liveT : (runDecoded capture d.cpu).status = .Running := (congrArg State.status outT).trans
    ((captured_fields d.cpu).status.trans d.live)
  have bytes : Checked 0 capture := by decide +kernel
  obtain ⟨_, stepS, pathS⟩ := wrapper_fragment bytes (by simpa using c.pc) c.wrapperLoaded liveS
  obtain ⟨_, stepT, pathT⟩ := wrapper_fragment bytes (by simpa using d.pc) d.wrapperLoaded liveT
  have observations := (capture_observes c).trans ((congrArg (captureEvents base) sp).trans (capture_observes d).symm)
  have same := stepS.decoded_events.trans (observations.trans stepT.decoded_events.symm)
  rw [outS] at pathS
  rw [outT] at pathT
  exact ⟨_, stepS.event_count, pathS, same.symm ▸ pathT⟩

end Crypto.BlsFpPow.ARM64.Standard
