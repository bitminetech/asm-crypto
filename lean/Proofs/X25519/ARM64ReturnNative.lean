import Proofs.X25519.ARM64Saved

namespace Crypto.X25519.Ladder.ARM64

open Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (Replay callerLeave checkStraightLine fragment_replay)
open Crypto.HMACSHA256.ARM64 (savedRegister)
open Crypto.X25519.Add.ARM64 (readWords)
open Crypto.X25519.Invert.ARM64 (readWords_of_cells)

theorem epilogue_replay_bytes : checkStraightLine image 692 (callerLeave 512) = true := by decide +kernel

structure NativeResult {base : BitVec 64} (c : Caller base) (out : Arm64.State) : Prop where
  path : ∃ beforeReturn : Arm64.State,
    EntryReplay base c.cpu ∧ BodyRun base c.body beforeReturn c.scalar c.coordinate ∧
    out = epilogue beforeReturn ∧
    ∃ events, Replay (image base) beforeReturn (callerLeave 512) events out
  stack : out.sp = c.cpu.sp
  pc : out.pc = c.cpu.readReg64 .lr
  live : out.status = .Running
  registers : ∀ i : Fin 12, out.readReg64 (savedRegister i.val) = c.cpu.readReg64 (savedRegister i.val)
  result : (out.readReg64 .x0, (readWords out.mem (outputRegion c.cpu).base).bytes) =
    let answer := referenceResult c.scalar c.coordinate (readWords c.cpu.mem (outputRegion c.cpu).base).bytes
    (BitVec.ofNat 64 answer.1.code, answer.2)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1100000 in
theorem native_result {base : BitVec 64} (c : Caller base) :
    ∃ out, NativeResult c out := by
  obtain ⟨beforeReturn, body⟩ := run_body c.body_ready
  have restore := c.leave body
  have registers (i : Fin 12) :
      (epilogue beforeReturn).readReg64 (savedRegister i.val) = c.cpu.readReg64 (savedRegister i.val) :=
    (restore.restored i).trans (c.saved_word body i)
  have resultOriginal :
      readWords c.body.mem (outputRegion c.cpu).base = readWords c.cpu.mem (outputRegion c.cpu).base := by
    apply readWords_of_cells
    intro j fit
    have inOutput := caller_region_contains_offset _ c.outputExtent j fit
    exact c.entry_keeps_outside _ (fun hit => c.stackOutput _ ⟨hit, inOutput⟩)
  have result := body.answer
  dsimp only at result
  have address : c.body.readReg64 .x20 = (outputRegion c.cpu).base := c.body_layout.2
  rw [address, resultOriginal] at result
  have returned := fragment_replay epilogue_replay_bytes body.pc body.loaded (restore.live.trans body.live)
  refine ⟨epilogue beforeReturn, ⟨⟨beforeReturn, c.replay, body, rfl, returned⟩, ?_, ?_,
    restore.live.trans body.live, registers, ?_⟩⟩
  · rw [restore.stack, body.stack, c.body_layout.1]
    change c.cpu.sp - 608#64 + 608#64 = c.cpu.sp
    exact BitVec.sub_add_cancel _ _
  · have link := c.saved_word body (⟨1, by decide⟩ : Fin 12)
    rw [restore.returnPC]
    change beforeReturn.mem.read64 (beforeReturn.sp + 520#64) = _
    exact (congrArg beforeReturn.mem.read64
      (show beforeReturn.sp + 520#64 = beforeReturn.sp + 512#64 + 8#64 by rw [BitVec.add_assoc]; rfl)).trans link
  · rw [restore.result, restore.memory]
    exact result

end Crypto.X25519.Ladder.ARM64
