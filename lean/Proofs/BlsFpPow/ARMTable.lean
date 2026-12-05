import Proofs.BlsFpPow.ARMSeed
import Proofs.BlsFpMul.ARMReplay
import Proofs.BlsFp12Conjugate.RegionSlice

namespace Crypto.BlsFpPow.ARM64

open Arm64
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.BlsFp12Conjugate (Word)
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.Poly1305.ARM64 (addImm subImm run_append)
open Crypto.X25519.Mul.ARM64 (movz)
open Crypto.Keccak256.ARM64 (decodeChunk)

def tableAt (stack : Word) (i : Nat) : Word :=
  stack + BitVec.ofNat 64 (48 + 48 * i)

def tableInit : List Instr := [movz .x22 2, addImm .x23 .sp 144]

def tableArgs : List Instr :=
  [subImm .x1 .x23 48, move .x0 .x23, addImm .x2 .sp 96]

def tableCall : Instr := .bl (BitVec.ofInt 64 (arm64MulDelta - 128))

def tableUpdate : List Instr :=
  [addImm .x23 .x23 48, addImm .x22 .x22 1,
   .addSubImm .W64 .SUBS .xzr .x22 16 false, .bCond .CC (-28#64)]

def squareArgs : List Instr :=
  [addImm .x0 .sp 0, addImm .x1 .sp 0, addImm .x2 .sp 0]

theorem table_images :
    ((arm64Instructions.drop (108 / 4)).take 2).mapM decodeChunk = some tableInit ∧
    ((arm64Instructions.drop (116 / 4)).take 4).mapM decodeChunk = some (tableArgs ++ [tableCall]) ∧
    ((arm64Instructions.drop (132 / 4)).take 4).mapM decodeChunk = some tableUpdate ∧
    ((arm64Instructions.drop (280 / 4)).take 3).mapM decodeChunk = some squareArgs := by
  decide +kernel

theorem table_region (s : State) (i : Nat) (inside : i < 16)
    (valid : (⟨s.sp, 816⟩ : Region).Valid) :
    (⟨tableAt s.sp i, 48⟩ : Region).Valid := by
  exact Crypto.BlsFp12Conjugate.slice_valid ⟨s.sp, 816⟩ (48 + 48 * i) 48
    valid (by change 48 + 48 * i + 48 ≤ 816; omega) (by decide)

theorem table_previous (sp : Word) (i : Nat) (nonzero : 0 < i) :
    tableAt sp i - 48#64 = tableAt sp (i - 1) := by
  have value : 48 + 48 * (i - 1) + 48 = 48 + 48 * i := by omega
  unfold tableAt
  rw [← value, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.add_sub_cancel]

theorem table_next (sp : Word) (i : Nat) :
    tableAt sp i + 48#64 = tableAt sp (i + 1) := by
  have value : 48 + 48 * i + 48 = 48 + 48 * (i + 1) := by omega
  unfold tableAt
  rw [← value, BitVec.add_assoc]
  change sp + (BitVec.ofNat 64 (48 + 48 * i) + BitVec.ofNat 64 48) = _
  rw [← BitVec.ofNat_add]

structure Args (initial prepared : State) (result left right : Word) : Prop where
  destination : prepared.readReg64 .x0 = result
  first : prepared.readReg64 .x1 = left
  second : prepared.readReg64 .x2 = right
  stack : prepared.sp = initial.sp
  pc : prepared.pc = initial.pc + 12#64
  memory : prepared.mem = initial.mem
  live : prepared.status = initial.status

theorem prepare_table (s : State) (i : Nat) (nonzero : 0 < i)
    (cursor : s.readReg64 .x23 = tableAt s.sp i) :
    Args s (runDecoded tableArgs s) (tableAt s.sp i) (tableAt s.sp (i - 1)) (tableAt s.sp 1) := by
  have subtract : (AddWithCarry64 (s.readReg64 .x23) 18446744073709551567#64 true).1 =
      tableAt s.sp (i - 1) := by
    rw [show 18446744073709551567#64 = ~~~(48#64) from rfl,
      addWithCarry64_sub, cursor, table_previous _ _ nonzero]
  change s.regs.regs 23#5 = tableAt s.sp i at cursor
  change (AddWithCarry64 (s.regs.regs 23#5) 18446744073709551567#64 true).1 = _ at subtract
  constructor <;>
    simp (config := {decide := true}) [tableArgs, move, addImm, subImm, runDecoded,
      execInstWithSvc, execAddSubImm, execLogicalShift, evalLogical, evalAddSub, shiftVal, shift64,
      State.setPC, State.advancePC, State.readReg, State.writeReg, State.readReg64, State.writeReg64,
      RegFile.read, RegFile.write, Reg.x0, Reg.x1, Reg.x2, Reg.x23, addWithCarry64_add,
      cursor, subtract, BitVec.add_assoc]
  · simpa only [cursor] using subtract
  · rfl

theorem prepare_square (s : State) :
    Args s (runDecoded squareArgs s) s.sp s.sp s.sp := by
  constructor <;>
    simp (config := {decide := true}) [squareArgs, addImm, runDecoded, execInstWithSvc,
      execAddSubImm, evalAddSub, State.setPC, State.advancePC, State.readReg, State.writeReg,
      State.readReg64, State.writeReg64, RegFile.read, RegFile.write, Reg.x0, Reg.x1, Reg.x2,
      addWithCarry64_add, BitVec.add_assoc]

end Crypto.BlsFpPow.ARM64
