import Proofs.Ed25519PointEncode.ARM64SaveTrace
import Proofs.Ed25519PointEncode.ARM64FieldSeries

namespace Crypto.Ed25519.PointEncode.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.BlsFp2SignBit.ARM64.StandardCall (stationary)
open Crypto.HMACSHA256.ARM64 (frameEnterEvents decodedEvents decodedEvents_append save_code_events
  saveCode enteredState enter_code)
open Crypto.Poly1305.ARM64 (Replay checkStraightLine_permitted reserveLocals reserve_locals subImm)
open Crypto.ChaCha20.ARM64 (execute)

theorem encoderSaveObserved {base : Word} (c : Invocation base) :
    decodedEvents prologue c.cpu =
      frameEnterEvents base c.cpu.sp 96#64 ++
        [instructionObservation (subImm .sp .sp 96#12) (enteredState c.cpu 96#64)] := by
  have align : (c.cpu.sp - 96#64) &&& 15#64 = 0#64 := by
    rw [BitVec.sub_eq_add_neg]
    exact addAligned16 _ _ (beq_iff_eq.mp c.stackAligned) (by decide)
  change decodedEvents (saveCode 96#64 ++ [subImm .sp .sp 96#12]) c.cpu = _
  rw [decodedEvents_append, save_code_events _ _ c.stackAligned align c.savedSlotWrite, c.entry,
    enter_code _ _ c.stackAligned align c.savedSlotWrite]
  rfl

theorem encoderSaveOwned {base : Word} (c : Invocation base) {seen : List InstructionObservation}
    (run : Replay (image base) c.cpu prologue seen (saved c.cpu)) :
    ∀ ev ∈ seen, CallAccess (borrow base c.cpu) (observedAccessEvent ev) := by
  rw [run.decoded_events, encoderSaveObserved c]
  intro ev hit
  rcases List.mem_append.mp hit with frame | reserve
  · exact frameEvents_owned c ev frame
  · rw [List.mem_singleton.mp reserve]
    apply pureObserved c _ _ 28
    · change c.cpu.pc + 28#64 = base + 28#64
      rw [c.entry]
    · decide
    · rfl

private theorem powerArgsQuiet (i : Instr) (found : i ∈ powerArgs) (s : State) :
    dataAccesses i s = [] ∧ (execute i s).pc = s.pc + 4#64 := by
  simp only [powerArgs, List.mem_cons, List.not_mem_nil, or_false] at found
  rcases found with rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩

theorem callerPrefix {base : Word} (c : Invocation base) (tick : Nat) :
    ∃ seen, NativePath base (stationary (borrow base c.cpu)) tick c.cpu seen (powerEntry c.cpu) ∧
      seen.length = 14 ∧
      seen = (decodedEvents prologue c.cpu ++ decodedEvents powerArgs (saved c.cpu)) ++
        [instructionObservation (.bl powerDisplacement) (powerPrepared c.cpu)] ∧ ∀ ev ∈ seen, CallAccess (borrow base c.cpu) (observedAccessEvent ev) := by
  obtain ⟨saveSeen, argsSeen, saveRun, argsRun, callRun, savedPC, sitePC⟩ := wrapperPowerParts c
  have saveTrace := replay_linked (imageAt := fun _ : Unit => image base) (routine := ()) saveRun
    (checkStraightLine_permitted decodes.1)
  have argTrace := replay_linked (imageAt := fun _ : Unit => image base) (routine := ()) argsRun
    (checkStraightLine_permitted decodes.2.1)
  have branch := branchLinked callRun
  have saveOwn := encoderSaveOwned c saveRun
  have argsOwn := argumentTrace c argsRun (fun i h s => (powerArgsQuiet i h s).1)
    (fun i h s => (powerArgsQuiet i h s).2) 32 savedPC (by decide)
  have branchOwn : ∀ ev ∈ [instructionObservation (.bl powerDisplacement) (powerPrepared c.cpu)],
      CallAccess (borrow base c.cpu) (observedAccessEvent ev) := by
    intro ev h
    rw [List.mem_singleton.mp h]
    exact pureObserved c _ _ 52 sitePC (by decide) rfl
  have access := ownership_append (ownership_append saveOwn argsOwn) branchOwn
  have run := NativePath.fromSerial (fun _ => Executable.wrapper) ((saveTrace.append argTrace).append branch)
    access tick
  refine ⟨_, run, ?_, ?_, access⟩
  · rw [List.length_append, List.length_append, argsRun.event_count, saveRun.event_count]
    rfl
  · rw [saveRun.decoded_events, argsRun.decoded_events]

theorem powerPrograms {base : Word} (kind : Crypto.Ed25519.FePow.ARM64.Routine) :
    Executable base (Crypto.Ed25519.FePow.ARM64.imageAt (powerRegion base).base kind) := by
  cases kind
  · exact .power
  · change Executable base (Crypto.Ed25519.FeMul.ARM64.image
      (Crypto.Ed25519.FePow.ARM64.productArea (powerRegion base).base).base)
    rw [powerMultiplier]
    exact .multiply

end Crypto.Ed25519.PointEncode.ARM64
