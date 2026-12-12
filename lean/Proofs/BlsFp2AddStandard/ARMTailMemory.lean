import Proofs.BlsFp2AddStandard.ARMStages

namespace Crypto.BlsFp2AddStandard.ARM64

open Arm64
open Crypto.Baseline Crypto.ARM64.Imported Crypto.ARM64.Linked
open Crypto.HMACSHA256 (regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (savedRegister read64_eq_of_cells writeWords_outside)
open Crypto.BlsFpNeg.ARM64 (writeWords)
open Crypto.Poly1305.ARM64 (Replay)

set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

def answerMemory (s : State) :=
  writeWords (writeWords (savedMemory s) (lane (dst s) false).base (answer s false))
    (lane (dst s) true).base (answer s true)

theorem returned_mem (t : State) : (returned t).mem = t.mem := rfl
theorem returned_status (t : State) : (returned t).status = t.status := rfl
theorem returned_sp (t : State) : (returned t).sp = t.sp + 48#64 := rfl
theorem returned_pc (t : State) : (returned t).pc = t.mem.read64 (t.sp + 8#64) := rfl

theorem upper_mem (base : Word) (t : State) : (invoke true base (setUpper t)).mem = t.mem := rfl
theorem upper_sp (base : Word) (t : State) : (invoke true base (setUpper t)).sp = t.sp := rfl
theorem upper_status (base : Word) (t : State) : (invoke true base (setUpper t)).status = t.status := rfl

theorem serial_memory {base : Word} (c : Call base)
    (low : Ready c false (startLow base c.cpu)) (high : Ready c true (startHigh base c.cpu)) :
    (finish base c.cpu).mem = answerMemory c.cpu := by
  have lowMem : (startLow base c.cpu).mem = savedMemory c.cpu := rfl
  have lowEnd := (child_effect low).memory.trans
    (congrArg (fun m => writeWords m (lane (dst c.cpu) false).base (answer c.cpu false)) lowMem)
  have highMem : (startHigh base c.cpu).mem = (finishChild (startLow base c.cpu)).mem :=
    upper_mem base (finishChild (startLow base c.cpu))
  have result := (child_effect high).memory.trans
    (congrArg (fun m => writeWords m (lane (dst c.cpu) true).base (answer c.cpu true)) (highMem.trans lowEnd))
  exact (returned_mem (finishChild (startHigh base c.cpu))).trans result

private theorem result_address_outside {base : Word} (c : Call base) (hi : Bool) (p : Word)
    (outside : ¬ (dst c.cpu).Contains p) : 48 ≤ (p - (lane (dst c.cpu) hi).base).toNat := by
  apply caller_outside_delta _ (lane_valid rfl c.dstExtent hi)
  intro onLane
  exact outside (lane_member rfl c.dstExtent onLane)

theorem answer_memory_outside {base : Word} (c : Call base) (p : Word)
    (outside : ¬ (dst c.cpu).Contains p) : (answerMemory c.cpu).cells p = (savedMemory c.cpu).cells p := by
  rw [answerMemory, writeWords, writeWords_outside _ _ _ _ _ (result_address_outside c true p outside),
    writeWords, writeWords_outside _ _ _ _ _ (result_address_outside c false p outside)]

theorem outside_result {base : Word} (c : Call base)
    (low : Ready c false (startLow base c.cpu)) (high : Ready c true (startHigh base c.cpu))
    (p : Word) (outOfDst : ¬ (dst c.cpu).Contains p) (outOfFrame : ¬ (frame c.cpu).Contains p) :
    (finish base c.cpu).mem.cells p = c.cpu.mem.cells p := by
  have eq := congrArg (fun m : Arm64.Memory => m.cells p) (serial_memory c low high)
  have outsideFrame := caller_outside_delta _ c.stackExtent p outOfFrame
  exact eq.trans ((answer_memory_outside c p outOfDst).trans (writeWords_outside _ _ _ _ _ outsideFrame))

private theorem saved_word_of_frame {base : Word} (c : Call base) (t : State)
    (stack : t.sp = (frame c.cpu).base) (memory : t.mem = answerMemory c.cpu) (i : Fin 6) :
    t.mem.read64 (t.sp + BitVec.ofNat 64 (8 * i.val)) = c.cpu.readReg64 (savedRegister i.val) := by
  rw [stack, memory]
  apply Eq.trans (read64_eq_of_cells _ _)
    (Crypto.HMACSHA256.ARM64.writeWords_word c.cpu.mem (frame c.cpu).base
      (fun j => c.cpu.readReg64 (savedRegister j)) 6 i.val i.isLt (by decide))
  intro j
  apply answer_memory_outside c
  intro hit
  apply c.stackDst _ ⟨?_, hit⟩
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset (frame c.cpu) c.stackExtent _ (by change _ < 48; omega)

theorem saved_word {base : Word} (c : Call base)
    (low : Ready c false (startLow base c.cpu)) (high : Ready c true (startHigh base c.cpu))
    (i : Fin 6) :
    let t := finishChild (startHigh base c.cpu)
    t.mem.read64 (t.sp + BitVec.ofNat 64 (8 * i.val)) = c.cpu.readReg64 (savedRegister i.val) :=
  saved_word_of_frame c _ ((child_effect high).stack.trans ((upper_sp base _).trans (child_effect low).stack))
    ((returned_mem _).symm.trans (serial_memory c low high)) i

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
  have stack : t.sp = c.cpu.sp - 48#64 :=
    (child_effect high).stack.trans ((upper_sp base _).trans (child_effect low).stack)
  refine ⟨(returned_status t).trans ((child_effect high).live.trans high.live), ?_, ?_, ?_⟩
  · exact (returned_pc t).trans (saved_word c low high ⟨1, by decide⟩)
  · exact (returned_sp t).trans ((congrArg (· + 48#64) stack).trans (BitVec.sub_add_cancel _ _))
  · exact returned_zero t (child_effect high).status

end Crypto.BlsFp2AddStandard.ARM64
