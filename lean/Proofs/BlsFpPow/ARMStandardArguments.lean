import Proofs.BlsFpPow.ARMStandardLinked
import Proofs.BlsFpPow.ARMTable

namespace Crypto.BlsFpPow.ARM64.Standard

open Arm64
open Crypto.Poly1305 (Word)
open Crypto.ARM64.Imported
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.Poly1305.ARM64 (addImm subImm checkStraightLine)

def squareToScratch : List Instr := [addImm .x0 .sp 0, move .x1 .x0, addImm .x2 .sp 48]
def squareToAccumulator : List Instr := [addImm .x0 .sp 48, move .x1 .x0, addImm .x2 .sp 0]
def digitArguments : List Instr :=
  [.addSubExt .W64 .ADD .x1 .sp .x9 .UXTX 0, addImm .x0 .sp 0, addImm .x2 .sp 48]
def tableArguments : List Instr := [subImm .x0 .x23 48, addImm .x1 .sp 96, move .x2 .x23]

set_option maxRecDepth 20000 in
theorem square_argument_sites :
    checkStraightLine wrapperImage 280 squareToScratch = true ∧
    checkStraightLine wrapperImage 296 squareToAccumulator = true ∧
    checkStraightLine wrapperImage 312 squareToScratch = true ∧
    checkStraightLine wrapperImage 328 squareToAccumulator = true ∧
    checkStraightLine wrapperImage 116 tableArguments = true ∧
    checkStraightLine wrapperImage 380 digitArguments = true := by
  decide +kernel

structure Args (initial prepared : State) (left right destination : Word) : Prop where
  first : prepared.readReg64 .x0 = left
  second : prepared.readReg64 .x1 = right
  output : prepared.readReg64 .x2 = destination
  stack : prepared.sp = initial.sp
  pc : prepared.pc = initial.pc + 12#64
  memory : prepared.mem = initial.mem
  live : prepared.status = initial.status

theorem square_to_scratch (s : State) :
    Args s (runDecoded squareToScratch s) s.sp s.sp (s.sp + 48#64) := by
  constructor <;>
    simp (config := {decide := true}) [squareToScratch, move, addImm, runDecoded, execInstWithSvc,
      execAddSubImm, execLogicalShift, evalLogical, evalAddSub, shiftVal, shift64,
      State.setPC, State.advancePC, State.readReg, State.writeReg, State.readReg64, State.writeReg64,
      RegFile.read, RegFile.write, Reg.x0, Reg.x1, Reg.x2, addWithCarry64_add, BitVec.add_assoc]

theorem square_to_accumulator (s : State) :
    Args s (runDecoded squareToAccumulator s) (s.sp + 48#64) (s.sp + 48#64) s.sp := by
  constructor <;>
    simp (config := {decide := true}) [squareToAccumulator, move, addImm, runDecoded, execInstWithSvc,
      execAddSubImm, execLogicalShift, evalLogical, evalAddSub, shiftVal, shift64,
      State.setPC, State.advancePC, State.readReg, State.writeReg, State.readReg64, State.writeReg64,
      RegFile.read, RegFile.write, Reg.x0, Reg.x1, Reg.x2, addWithCarry64_add, BitVec.add_assoc]

open Crypto.BlsFpPow.ARM64 (tableAt table_previous)

theorem prepare_table (s : State) (i : Nat) (nonzero : 0 < i)
    (cursor : s.readReg64 .x23 = tableAt s.sp i) :
    Args s (runDecoded tableArguments s) (tableAt s.sp (i - 1)) (tableAt s.sp 1) (tableAt s.sp i) := by
  have subtract : (AddWithCarry64 (s.readReg64 .x23) 18446744073709551567#64 true).1 =
      tableAt s.sp (i - 1) := by
    rw [show 18446744073709551567#64 = ~~~(48#64) from rfl,
      addWithCarry64_sub, cursor, table_previous _ _ nonzero]
  change s.regs.regs 23#5 = tableAt s.sp i at cursor
  change (AddWithCarry64 (s.regs.regs 23#5) 18446744073709551567#64 true).1 = _ at subtract
  constructor <;>
    simp (config := {decide := true}) [tableArguments, move, addImm, subImm, runDecoded,
      execInstWithSvc, execAddSubImm, execLogicalShift, evalLogical, evalAddSub, shiftVal, shift64,
      State.setPC, State.advancePC, State.readReg, State.writeReg, State.readReg64, State.writeReg64,
      RegFile.read, RegFile.write, Reg.x0, Reg.x1, Reg.x2, Reg.x23, addWithCarry64_add,
      cursor, subtract, BitVec.add_assoc]
  · simpa only [cursor] using subtract
  · rfl

theorem prepare_digit (s : State) (offset : Word) (index : s.readReg64 .x9 = offset) :
    Args s (runDecoded digitArguments s) s.sp (s.sp + offset) (s.sp + 48#64) := by
  change s.regs.regs 9#5 = offset at index
  constructor <;>
    simp (config := {decide := true}) [digitArguments, move, addImm, runDecoded,
      execInstWithSvc, execAddSubExt, execAddSubImm, extendVal, evalAddSub,
      State.setPC, State.advancePC, State.readReg, State.writeReg, State.readReg64, State.writeReg64,
      RegFile.read, RegFile.write, Reg.x0, Reg.x1, Reg.x2, Reg.x9, addWithCarry64_add,
      index, BitVec.add_assoc]

end Crypto.BlsFpPow.ARM64.Standard
