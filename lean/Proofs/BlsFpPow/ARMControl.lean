import Proofs.BlsFpPow.ARMNibble
import Proofs.KzgFrInverse.ARMLatch

namespace Crypto.BlsFpPow.ARM64

open Arm64
open Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Keccak256.ARM64 (decodeChunk)
open Crypto.Kzg.FrInverse.ARM64 (counter_latch decrement)
open Crypto.X25519.Mul.ARM64 (movz)

def rangeAt (offset count : Nat) : Option (List Instr) :=
  ((arm64Instructions.drop (offset / 4)).take count).mapM decodeChunk

def startScan : Instr := movz .x21 95

def scanTest : Instr := .bCond .NE 52#64

def testDigit : Instr := .bCond .EQ 32#64

def scanLatch : List Instr := [decrement, .bCond .GE (-28#64)]

def firstLatch : List Instr := [decrement, .bCond .LT 128#64]

def roundLatch : List Instr := [decrement, .bCond .GE (-120#64)]

def zeroJump : Instr := .b 184#64

set_option maxRecDepth 10000 in
theorem control_sites :
    rangeAt 148 1 = some [startScan] ∧
    rangeAt 172 1 = some [scanTest] ∧ rangeAt 176 2 = some scanLatch ∧
    rangeAt 220 1 = some [zeroJump] ∧ rangeAt 272 2 = some firstLatch ∧
    rangeAt 364 1 = some [testDigit] ∧ rangeAt 396 2 = some roundLatch := by
  decide +kernel

theorem begin_scan (s : State) :
    execute startScan s = (s.writeReg64 .x21 95#64).advancePC := rfl

theorem scan_branch (s : State) (digit : Nat) (zero : s.pstate.z = (digit == 0)) :
    execute scanTest s = if digit = 0 then s.advancePC else s.setPC (s.pc + 52#64) := by
  change (if !s.pstate.z then s.setPC (s.pc + 52#64) else s.advancePC) = _
  by_cases isZero : digit = 0 <;> simp [zero, isZero]

theorem round_branch (s : State) (digit : Nat) (zero : s.pstate.z = (digit == 0)) :
    execute testDigit s = if digit = 0 then s.setPC (s.pc + 32#64) else s.advancePC := by
  change (if s.pstate.z then s.setPC (s.pc + 32#64) else s.advancePC) = _
  by_cases isZero : digit = 0 <;> simp [zero, isZero]

theorem scan_progress (s : State) (i : Fin 96)
    (cursor : s.readReg64 .x21 = BitVec.ofNat 64 i.val) :
    let next := runDecoded scanLatch s
    next.pc = (if 0 < i.val then s.pc + 4 - 28#64 else s.pc + 8#64) ∧
      next.readReg64 .x21 = s.readReg64 .x21 - 1#64 ∧
      next.mem = s.mem ∧ next.status = s.status :=
  counter_latch s ⟨i.val, by have := i.isLt; omega⟩ 28#64 cursor

theorem round_progress (s : State) (i : Fin 96)
    (cursor : s.readReg64 .x21 = BitVec.ofNat 64 i.val) :
    let next := runDecoded roundLatch s
    next.pc = (if 0 < i.val then s.pc + 4 - 120#64 else s.pc + 8#64) ∧
      next.readReg64 .x21 = s.readReg64 .x21 - 1#64 ∧
      next.mem = s.mem ∧ next.status = s.status :=
  counter_latch s ⟨i.val, by have := i.isLt; omega⟩ 120#64 cursor

private theorem first_condition : ∀ i : Fin 96,
    ConditionHolds .LT (AddWithCarry64 (BitVec.ofNat 64 i.val) (~~~1#64) true).2 =
      decide (i.val = 0) := by decide +kernel

theorem first_progress (s : State) (i : Fin 96)
    (cursor : s.readReg64 .x21 = BitVec.ofNat 64 i.val) :
    let next := runDecoded firstLatch s
    next.pc = (if i.val = 0 then s.pc + 132#64 else s.pc + 8#64) ∧
      next.readReg64 .x21 = s.readReg64 .x21 - 1#64 ∧
      next.mem = s.mem ∧ next.status = s.status := by
  let step := execute decrement s
  have staged : step = ((s.writeReg64 .x21 (s.readReg64 .x21 - 1#64)).setPState
    (AddWithCarry64 (s.readReg64 .x21) (~~~1#64) true).2).advancePC := by
    change ((s.writeReg64 .x21 (AddWithCarry64 (s.readReg64 .x21) (~~~1#64) true).1).setPState
      (AddWithCarry64 (s.readReg64 .x21) (~~~1#64) true).2).advancePC = _
    rw [addWithCarry64_sub]
  have select : ConditionHolds .LT step.pstate = decide (i.val = 0) := by
    rw [staged]
    change ConditionHolds .LT (AddWithCarry64 (s.readReg64 .x21) (~~~1#64) true).2 = _
    rw [cursor, first_condition]
  have sequence : runDecoded firstLatch s = execute (.bCond .LT 128#64) step := rfl
  have branch : execute (.bCond .LT 128#64) step =
      if i.val = 0 then step.setPC (step.pc + 128#64) else step.advancePC := by
    change (if ConditionHolds .LT step.pstate then step.setPC (step.pc + 128#64) else step.advancePC) = _
    rw [select]
    by_cases hi : i.val = 0 <;> simp [hi]
  dsimp only
  rw [sequence, branch, staged]
  by_cases hi : i.val = 0 <;>
    simp (config := {decide := true}) [hi, State.advancePC, State.setPC, State.readReg64, State.writeReg64,
      State.setPState, RegFile.read, RegFile.write, Reg.x21, BitVec.add_assoc]

end Crypto.BlsFpPow.ARM64
