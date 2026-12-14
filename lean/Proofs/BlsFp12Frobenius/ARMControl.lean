import Proofs.BlsFp12Frobenius.ARMEntry
import Proofs.BlsFp12Frobenius.ARMLinked

namespace Crypto.BlsFp12Frobenius.ARM64

open Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (addImm call_state)
open Crypto.ChaCha20.ARM64 (execute)

theorem negate_jump (base : Word) (s : Arm64.State) (pc : s.pc = base + 104#64) :
    (execute callNegate s).pc = negateBase base ∧
    (execute callNegate s).readReg64 .lr = base + 108#64 := by
  rw [callNegate, call_state]
  simp [pc, negateBase, arm64NegateOffset, Arm64.State.setPC, Arm64.State.readReg64,
    Arm64.State.writeReg64, Arm64.RegFile.read, Arm64.RegFile.write, BitVec.add_assoc]
  decide +kernel

theorem multiply_jump (base : Word) (s : Arm64.State) (pc : s.pc = base + 124#64) :
    (execute callMultiply s).pc = multiplyBase base ∧
    (execute callMultiply s).readReg64 .lr = base + 128#64 := by
  rw [callMultiply, call_state]
  simp [pc, multiplyBase, arm64MultiplyOffset, Arm64.State.setPC, Arm64.State.readReg64,
    Arm64.State.writeReg64, Arm64.RegFile.read, Arm64.RegFile.write, BitVec.add_assoc]
  decide +kernel

theorem negate_pool (base : Word) (s : Arm64.State) (pc : s.pc = negateBase base) :
    BlsFpNeg.ARM64.Standard.Actual.constantAddr (runDecoded BlsFpNeg.ARM64.Standard.entryMoves s) = (negPool base).base := by
  obtain ⟨_, _, _, _, _, _, pos⟩ := BlsFpNeg.ARM64.Standard.prefix_effect s
  simp [BlsFpNeg.ARM64.Standard.Actual.constantAddr, pos, pc, negPool,
    BlsFpNeg.ARM64.Standard.arm64ModulusOffset, BlsFpNeg.StandardImage.arm64ModulusOffset, BitVec.add_assoc]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem count_effect {base : Word} {initial s : Arm64.State} (i : Fin 6)
    (pointers : Pointers base initial s i.val) (pc : s.pc = base + 128#64) :
    let out := runDecoded count s
    Pointers base initial out (i.val + 1) ∧ out.mem = s.mem ∧ out.status = s.status ∧
      out.pc = (if i.val = 5 then base + 140#64 else base + 48#64) := by
  obtain ⟨result, operand, gamma, counter, stack⟩ := pointers
  simp (config := {decide := true}) [Arm64.State.readReg64, Arm64.RegFile.read] at result operand gamma counter
  fin_cases i
  all_goals refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  all_goals
    simp (config := {decide := true}) [count, addImm, runDecoded, Arm64.execInstWithSvc,
      Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.State.readReg, Arm64.State.writeReg,
      Arm64.State.setPState, Arm64.ConditionHolds, addWithCarry64_add, Arm64.State.setPC, Arm64.State.advancePC,
      Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.RegFile.read, Arm64.RegFile.write,
      result, operand, gamma, counter, stack, pc, BitVec.add_assoc]


set_option maxRecDepth 10000 in
theorem prepareNegate_effect (s : Arm64.State) :
    let out := runDecoded readyNegate s
    out.readReg64 .x1 = s.sp + 48#64 ∧ out.readReg64 .x0 = s.readReg64 .x10 + 48#64 ∧
      out.mem = s.mem ∧ out.pc = s.pc + 8#64 ∧ out.status = s.status ∧ out.sp = s.sp := by
  simp (config := {decide := true}) [readyNegate, addImm, runDecoded, Arm64.execInstWithSvc,
    Arm64.execAddSubImm, Arm64.evalAddSub, addWithCarry64_add, Arm64.State.readReg, Arm64.State.writeReg,
    Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.RegFile.read, Arm64.RegFile.write,
    Arm64.State.advancePC, BitVec.add_assoc]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem prepareMultiply_effect (s : Arm64.State) (i : Fin 6)
    (powerIndex : s.readReg64 .x24 = BitVec.ofNat 64 (degree i).val)
    (laneOffset : s.readReg64 .x23 = BitVec.ofNat 64 (96 * i.val)) :
    let out := runDecoded readyMultiply s
    out.readReg64 .x2 = laneAddr (s.readReg64 .x19) i ∧ out.readReg64 .x0 = s.sp ∧
      out.readReg64 .x1 = laneAddr (s.readReg64 .x21) (degree i) ∧
      out.mem = s.mem ∧ out.pc = s.pc + 16#64 ∧ out.status = s.status ∧ out.sp = s.sp := by
  simp (config := {decide := true}) [Arm64.State.readReg64, Arm64.RegFile.read] at powerIndex laneOffset
  have scale : BitVec.ofNat 64 (degree i).val * 96#64 = BitVec.ofNat 64 (96 * (degree i).val) := by
    fin_cases i <;> decide +kernel
  simp (config := {decide := true}) [readyMultiply, addImm, runDecoded, Arm64.execInstWithSvc,
    Arm64.execAddSubImm, Arm64.execAddSubShift, Arm64.execDataProc3, Arm64.execMoveWide,
    Arm64.evalAddSub, Arm64.shiftVal, Arm64.shift64, addWithCarry64_add, Arm64.State.readReg, Arm64.State.writeReg,
    Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.RegFile.read, Arm64.RegFile.write,
    Arm64.State.advancePC, laneAddr, powerIndex, laneOffset, scale, BitVec.add_assoc, BitVec.add_comm]
  bv_omega


end Crypto.BlsFp12Frobenius.ARM64
