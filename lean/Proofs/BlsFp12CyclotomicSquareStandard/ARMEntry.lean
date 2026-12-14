import Proofs.BlsFp12CyclotomicSquareStandard.ARMDispatch
import Proofs.BlsFpToBytes.ARMCall
import Proofs.BlsFpToBytes.ARMEntry

namespace Crypto.BlsFp12CyclotomicSquareStandard.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.Poly1305.ARM64 (run_append enter_caller reserveLocals addImm)
open Crypto.HMACSHA256 (regionSlice_valid regionSlice_inside stackRegion_slice)
open Crypto.HMACSHA256.ARM64 (enteredState frameMem writeWords_outside)
open Crypto.BlsFp6Neg (readFp2 readFp6 fp2_bytes_agree)

def captured (s : State) : State := runDecoded enter s

structure Captured (s : State) : Prop where
  pointers : Pointers s (captured s)
  memory : (captured s).mem = frameMem s 96#64
  pc : (captured s).pc = s.pc + 44#64
  live : (captured s).status = s.status

theorem saved_base (s : State) : (saved s).base = s.sp - 96#64 := by
  unfold saved frame
  rw [stackRegion_slice _ _ _ _ (by decide)]
  rfl

theorem saved_valid {base : Address} (c : Invocation base) : (saved c.cpu).Valid :=
  regionSlice_valid _ _ _ (frame_valid c) (by change 1648 + 96 ≤ 1744; decide)

theorem saved_inside {base : Address} (c : Invocation base) (p : Address)
    (member : (saved c.cpu).Contains p) : (frame c.cpu).Contains p :=
  regionSlice_inside _ _ _ (frame_valid c) (by change 1648 + 96 ≤ 1744; decide) p member

theorem saved_write {base : Address} (c : Invocation base) (i : Fin 12) :
    c.cpu.mem.canWrite (c.cpu.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
  rw [← saved_base]
  exact caller_region_write _ _ (saved_valid c) (fun p inside => c.writeStack p (saved_inside c p inside))
    _ _ (by change _ ≤ 96; have := i.isLt; omega)

set_option maxRecDepth 17000 in
set_option maxHeartbeats 4500000 in
theorem capture_effect {base : Address} (c : Invocation base) : Captured c.cpu := by
  have savedAligned := Crypto.BlsFpToBytes.ARM64.stack_aligned_sub c.cpu.sp 96#64
    (eq_of_beq c.alignedSP) (by decide)
  rw [show Captured c.cpu ↔ Pointers c.cpu (captured c.cpu) ∧
      (captured c.cpu).mem = frameMem c.cpu 96#64 ∧
      (captured c.cpu).pc = c.cpu.pc + 44#64 ∧ (captured c.cpu).status = c.cpu.status from
      ⟨fun h => ⟨h.pointers, h.memory, h.pc, h.live⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩]
  rw [captured, enter, run_append, enter_caller _ _ c.alignedSP savedAligned (saved_write c)]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    simp (config := {decide := true}) [layout, reserveLocals, enteredState, runDecoded, move, addImm,
      Arm64.execAddSubImm, Arm64.evalAddSub, addWithCarry64_add,
      Arm64.execInstWithSvc, Arm64.execLogicalShift, Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64,
      State.readReg, State.readReg64,
      State.writeReg, State.writeReg64, State.setMem, State.setPC,
      State.advancePC, RegFile.read, RegFile.write,
      BitVec.sub_sub, BitVec.add_assoc]

theorem capture_outside {base : Address} (c : Invocation base) (cap : Captured c.cpu)
    (p : Address) (outside : ¬(saved c.cpu).Contains p) :
    (captured c.cpu).mem.cells p = c.cpu.mem.cells p := by
  have delta := caller_outside_delta _ (saved_valid c) p outside
  rw [saved_base] at delta
  rw [cap.memory]
  exact writeWords_outside _ _ _ 12 p delta

theorem input_coefficient (m : Arm64.Memory) (s : State) (i : Bool × Fin 3) :
    read (layout s) m (.input i) =
      Crypto.BlsFp6Mul.coefficients (readFp6 m ((layout s).inputBase i.1)).bytes i.2 := by
  rcases i with ⟨b, i⟩
  fin_cases i <;> simp only [read, Operand.address, Operand.group, Operand.offset, Layout.group,
    Crypto.BlsFp6Mul.coefficients, Crypto.BlsFp6Neg.Coefficients.bytes,
    readFp6, Crypto.BlsFp6Neg.gatherFp6, Crypto.BlsFp6Neg.coefficientRegion] <;>
    simp only [Crypto.BlsFp6MulV.representative, Crypto.BlsFp2Add.Coefficients.bytes,
      Crypto.BlsFp2Add.Coefficients.values, Crypto.BlsFpNeg.ofLE_words,
      Crypto.BlsFp6Neg.coefficientOffset] <;> rfl

theorem captured_inputs {base : Address} (c : Invocation base) (cap : Captured c.cpu) (i : Bool × Fin 3) :
    read (layout c.cpu) (captured c.cpu).mem (.input i) =
      Crypto.BlsFp6Mul.coefficients (readFp6 c.cpu.mem ((layout c.cpu).inputBase i.1)).bytes i.2 := by
  rw [← input_coefficient _ _ i]
  apply congrArg Crypto.BlsFp2Add.Coefficients.values
  apply fp2_bytes_agree _ _ (Operand.valid (valid_layout c) (.input i))
  intro p held
  apply capture_outside c cap
  intro inSaved
  exact c.inputStack i.1 p ⟨Operand.inside (valid_layout c) (.input i) held, saved_inside c p inSaved⟩

end Crypto.BlsFp12CyclotomicSquareStandard.ARM64
