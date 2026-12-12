import Proofs.BlsFp2AddStandard.ARMTailMemory

namespace Crypto.BlsFp2AddStandard.ARM64

open Arm64
open Crypto.Baseline Crypto.ARM64.Imported Crypto.ARM64.Linked
open Crypto.HMACSHA256 (regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (savedRegister read64_eq_of_cells writeWords_outside)
open Crypto.BlsFpNeg.ARM64 (writeWords)
open Crypto.Poly1305.ARM64 (Replay)

set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

private theorem leave_path {base : Word} {t : State}
    (atExit : t.pc = base + BitVec.ofNat 64 48) (loaded : (wrapper base).CodeLoaded t.mem)
    (aligned : t.spAligned = true) (live : t.status = .Running)
    (readWords : ∀ i : Fin 6, t.mem.canRead (t.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    ∃ events, Replay (wrapper base) t leave events (returned t) ∧ Path base t events (returned t) := by
  have effect := leave_effect t aligned readWords
  have finalLive := (returned_status t).trans live
  obtain ⟨events, replay, tail⟩ := wrapper_path checked_fragments.2.2.2.2 atExit
    loaded ((congrArg State.status effect).trans finalLive)
  rw [effect] at replay tail
  exact ⟨events, replay, tail⟩

private theorem answer_memory_read {base : Word} (c : Call base) (p : Word)
    (onFrame : (frame c.cpu).Contains p) : (answerMemory c.cpu).canRead p 1 = true := by
  rw [answerMemory, writeWords, writeWords]
  apply Crypto.HMACSHA256.ARM64.writeWords_canRead
  apply Crypto.HMACSHA256.ARM64.writeWords_canRead
  rw [savedMemory]
  exact Crypto.HMACSHA256.ARM64.writeWords_canRead _ _ _ _ _ _ (c.readFrame p onFrame)

theorem exit_path {base : Word} (c : Call base)
    (low : Ready c false (startLow base c.cpu)) (high : Ready c true (startHigh base c.cpu))
    {earlier : List InstructionObservation}
    (soFar : Path base c.cpu earlier (finishChild (startHigh base c.cpu))) :
    ∃ events, Replay (wrapper base) (finishChild (startHigh base c.cpu)) leave events (finish base c.cpu) ∧
      Path base (finishChild (startHigh base c.cpu)) events (finish base c.cpu) := by
  let t := finishChild (startHigh base c.cpu)
  have eHigh := child_effect high
  have eLow := child_effect low
  have atExit : t.pc = base + BitVec.ofNat 64 48 :=
    eHigh.pc.trans (invoke_link _ base true)
  have stack : t.sp = (frame c.cpu).base := eHigh.stack.trans ((upper_sp base _).trans eLow.stack)
  have aligned : t.spAligned = true := by
    unfold State.spAligned
    rw [stack]
    exact beq_iff_eq.mpr (frame_align c)
  have memory : t.mem = answerMemory c.cpu := (returned_mem t).symm.trans (serial_memory c low high)
  have rFrame : ∀ p, (frame c.cpu).Contains p → t.mem.canRead p 1 = true := by
    intro p hit
    exact (congrArg (fun m : Arm64.Memory => m.canRead p 1) memory).trans (answer_memory_read c p hit)
  have readWords (i : Fin 6) : t.mem.canRead (t.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [stack]
    exact caller_region_read _ _ c.stackExtent rFrame _ _ (by change _ ≤ 48; omega)
  exact leave_path atExit (soFar.keeps_code c.wrapperLoaded) aligned (eHigh.live.trans high.live) readWords

end Crypto.BlsFp2AddStandard.ARM64
