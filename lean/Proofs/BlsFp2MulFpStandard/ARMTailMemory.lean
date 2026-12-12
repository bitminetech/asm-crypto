import Proofs.BlsFp2MulFpStandard.ARMStages

namespace Crypto.BlsFp2MulFpStandard.ARM64

open Arm64
open Crypto.Baseline Crypto.ARM64.Imported Crypto.ARM64.Linked
open Crypto.HMACSHA256 (regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (savedRegister read64_eq_of_cells writeWords_outside)
open Crypto.BlsFpNeg.ARM64 (writeWords)
open Crypto.Poly1305.ARM64 (Replay)

set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

theorem returned_mem (t : State) : (returned t).mem = t.mem := rfl
theorem returned_status (t : State) : (returned t).status = t.status := rfl
theorem returned_sp (t : State) : (returned t).sp = t.sp + 48#64 := rfl
theorem returned_pc (t : State) : (returned t).pc = t.mem.read64 (t.sp + 8#64) := rfl

theorem upper_mem (base : Word) (t : State) : (invoke true base (setUpper t)).mem = t.mem := rfl
theorem upper_sp (base : Word) (t : State) : (invoke true base (setUpper t)).sp = t.sp := rfl
theorem upper_status (base : Word) (t : State) : (invoke true base (setUpper t)).status = t.status := rfl

theorem serial_keeps {base : Word} (c : Call base)
    (low : Ready c false (startLow base c.cpu)) (high : Ready c true (startHigh base c.cpu))
    (p : Word) (outLow : ¬(lane (dst c.cpu) false).Contains p)
    (outHigh : ¬(lane (dst c.cpu) true).Contains p)
    (outChild : ¬(childFrame c.cpu).Contains p) :
    (finish base c.cpu).mem.cells p = (savedMemory c.cpu).cells p := by
  obtain ⟨_, lo⟩ := child_effect low
  obtain ⟨_, hi⟩ := child_effect high
  exact (hi.keeps high p outHigh outChild).trans (lo.keeps low p outLow outChild)

theorem outside_result {base : Word} (c : Call base)
    (low : Ready c false (startLow base c.cpu)) (high : Ready c true (startHigh base c.cpu))
    (p : Word) (outOfDst : ¬ (dst c.cpu).Contains p) (outOfStack : ¬ (stack c.cpu).Contains p) :
    (finish base c.cpu).mem.cells p = c.cpu.mem.cells p := by
  exact (serial_keeps c low high p
    (fun h => outOfDst (lane_member rfl c.dstExtent h))
    (fun h => outOfDst (lane_member rfl c.dstExtent h))
    (fun h => outOfStack (child_inside c h))).trans
    (writeWords_outside _ _ _ _ _ (caller_outside_delta _ (frame_valid c) p
      (fun h => outOfStack (frame_inside c h))))

theorem saved_word {base : Word} (c : Call base)
    (low : Ready c false (startLow base c.cpu)) (high : Ready c true (startHigh base c.cpu))
    (i : Fin 6) :
    let t := finishChild (startHigh base c.cpu)
    t.mem.read64 (t.sp + BitVec.ofNat 64 (8 * i.val)) = c.cpu.readReg64 (savedRegister i.val) := by
  obtain ⟨_, hi⟩ := child_effect high
  have sp : (finishChild (startHigh base c.cpu)).sp = (frame c.cpu).base := hi.stack.trans high.sp
  dsimp only
  rw [sp]
  apply Eq.trans (read64_eq_of_cells _ _)
    (Crypto.HMACSHA256.ARM64.writeWords_word c.cpu.mem (frame c.cpu).base
      (fun j => c.cpu.readReg64 (savedRegister j)) 6 i.val i.isLt (by decide))
  intro j
  have inside : (frame c.cpu).Contains ((frame c.cpu).base + BitVec.ofNat 64 (8 * i.val) +
      BitVec.ofNat 64 j.val) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ (frame_valid c) _ (by change _ < 48; omega)
  have out : ¬(dst c.cpu).Contains _ := fun h => c.stackDst _ ⟨frame_inside c inside, h⟩
  exact serial_keeps c low high _ (fun h => out (lane_member rfl c.dstExtent h))
    (fun h => out (lane_member rfl c.dstExtent h)) (fun h => child_disjoint_frame c _ ⟨h, inside⟩)

private theorem returned_zero (t : State) (zero : t.readReg64 .x0 = 0#64) :
    (returned t).readReg64 .x0 = 0#64 := by
  simpa (config := {decide := true}) [returned, State.readReg64, State.writeReg64, State.setPC,
    Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Reg.x0, Arm64.Reg.x19, Arm64.Reg.x20,
    Arm64.Reg.x21, Arm64.Reg.x22, Arm64.Reg.x29, Arm64.Reg.lr] using zero

theorem result_state {base : Word} (c : Call base)
    (low : Ready c false (startLow base c.cpu)) (high : Ready c true (startHigh base c.cpu)) :
    (finish base c.cpu).status = .Running ∧ (finish base c.cpu).pc = c.cpu.readReg64 .lr ∧
      (finish base c.cpu).sp = c.cpu.sp ∧ (finish base c.cpu).readReg64 .x0 = 0#64 := by
  let t := finishChild (startHigh base c.cpu)
  obtain ⟨_, hi⟩ := child_effect high
  have stack : t.sp = c.cpu.sp - 48#64 := hi.stack.trans high.sp
  refine ⟨(returned_status t).trans hi.live, ?_, ?_, ?_⟩
  · exact (returned_pc t).trans (saved_word c low high ⟨1, by decide⟩)
  · exact (returned_sp t).trans ((congrArg (· + 48#64) stack).trans (BitVec.sub_add_cancel _ _))
  · exact returned_zero t hi.status

end Crypto.BlsFp2MulFpStandard.ARM64
