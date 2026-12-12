import Proofs.BlsFp2MulFpStandard.ARMTailMemory

namespace Crypto.BlsFp2MulFpStandard.ARM64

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

theorem exit_path {base : Word} (c : Call base)
    (high : Ready c true (startHigh base c.cpu))
    {earlier : List InstructionObservation}
    (soFar : Path base c.cpu earlier (finishChild (startHigh base c.cpu))) :
    ∃ events, Replay (wrapper base) (finishChild (startHigh base c.cpu)) leave events (finish base c.cpu) ∧
      Path base (finishChild (startHigh base c.cpu)) events (finish base c.cpu) := by
  let t := finishChild (startHigh base c.cpu)
  obtain ⟨_, eHigh⟩ := child_effect high
  have atExit : t.pc = base + BitVec.ofNat 64 48 :=
    eHigh.pc.trans (invoke_link _ base true)
  have stack : t.sp = (frame c.cpu).base := eHigh.stack.trans high.sp
  have aligned : t.spAligned = true := by
    unfold State.spAligned
    rw [stack]
    exact beq_iff_eq.mpr (frame_align c)
  have rFrame : ∀ p, (frame c.cpu).Contains p → t.mem.canRead p 1 = true := by
    intro p hit
    rw [show t.mem = _ from eHigh.memory, writeWords, Crypto.BlsFpMul.ARM64.frameMemory]
    exact Crypto.HMACSHA256.ARM64.writeWords_canRead _ _ _ _ _ _
      (Crypto.HMACSHA256.ARM64.writeWords_canRead _ _ _ _ _ _
        (high.readPerm p (c.readFrame p (frame_inside c hit))))
  have readWords (i : Fin 6) : t.mem.canRead (t.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [stack]
    exact caller_region_read _ _ (frame_valid c) rFrame _ _ (by change _ ≤ 48; omega)
  exact leave_path atExit (soFar.keeps_code c.wrapperLoaded) aligned eHigh.live readWords

end Crypto.BlsFp2MulFpStandard.ARM64
