import Proofs.X25519MulStandard.ARM64Columns
import Proofs.X25519Mul.Reduction

namespace Crypto.X25519.Mul.Standard.ARM64


open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305 (mulWords addWord addWord_add addWord_result addWord_carry)
open Crypto.Poly1305.ARM64 (mul mulHigh adc addWithCarry64_word run_append)
open Crypto.X25519.Add (Word Words addLimbs addLastCarry38 mask38)
open Crypto.X25519.Add.ARM64 (leftWords rightWords)
open Crypto.X25519.MulA24 (reduceWide)

def partialLows (s : Arm64.State) : Words :=
  ⟨s.readReg64 .x11, s.readReg64 .x12, s.readReg64 .x13, s.readReg64 .x14⟩

def partialHighs (s : Arm64.State) : Words :=
  ⟨0, s.readReg64 .x7, s.readReg64 .x8, s.readReg64 .x9⟩

def wideRegisters (s : Arm64.State) : Words × Word := (leftWords s, s.readReg64 .x10)

private theorem carry_word (a : Word) (c : Bool) :
    (addWord a 0#64 c).1 = a + BitVec.ofNat 64 c.toNat := by
  rw [addWord_result]
  change a + 0#64 + BitVec.ofNat 64 c.toNat = _
  rw [BitVec.add_zero]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 11000000 in
theorem partial_products (s : Arm64.State) :
    let p0 := mulWords (rightWords s).low 38
    let p1 := mulWords (rightWords s).midLow 38
    let p2 := mulWords (rightWords s).midHigh 38
    let p3 := mulWords (rightWords s).high 38
    let t := runDecoded multiplyHighBy38 s
    leftWords t = leftWords s ∧ partialLows t = ⟨p0.1,p1.1,p2.1,p3.1⟩ ∧
      partialHighs t = ⟨0,p0.2,p1.2,p2.2⟩ ∧ t.readReg64 .x10 = p3.2 ∧ t.readReg64 .x17 = 38 := by
  have high (a : Word) :
      BitVec.setWidth 64 ((a.setWidth 128 * 38#128) >>> (64 : Nat)) = (mulWords a 38).2 :=
    high_product a 38
  simp (config := {decide := true}) [multiplyHighBy38, runDecoded, mul, mulHigh, movz,
    Arm64.execInstWithSvc, Arm64.execMoveWide, Arm64.execDataProc3, Arm64.State.readReg, Arm64.State.writeReg,
    Arm64.Reg.x3, Arm64.Reg.x4, Arm64.Reg.x5, Arm64.Reg.x6, Arm64.Reg.x7, Arm64.Reg.x8,
    Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x11, Arm64.Reg.x12, Arm64.Reg.x13, Arm64.Reg.x14, Arm64.Reg.x17,
    low_product, high, partialLows, partialHighs, leftWords, rightWords]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem add_partials_low (s : Arm64.State) :
    let sum := addLimbs (leftWords s) (partialLows s)
    let t := runDecoded addLowProducts s
    wideRegisters t = (sum.1, s.readReg64 .x10 + BitVec.ofNat 64 sum.2.toNat) ∧
      partialHighs t = partialHighs s ∧ t.readReg64 .x17 = s.readReg64 .x17 := by
  have res (a b : Word) (c : Bool) := (addWithCarry64_word a b c).1
  have carry (a b : Word) (c : Bool) := (addWithCarry64_word a b c).2
  simp (config := {decide := true}) [addLowProducts, runDecoded, adds, adcs, adc,
    Arm64.execInstWithSvc, Arm64.execAddSubShift, Arm64.execAddSubCarry, Arm64.evalAddSub,
    Arm64.State.readReg, Arm64.State.writeReg, Arm64.shiftVal, Arm64.shift64,
    Arm64.Reg.x3, Arm64.Reg.x4, Arm64.Reg.x5, Arm64.Reg.x6, Arm64.Reg.x7, Arm64.Reg.x8,
    Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x11, Arm64.Reg.x12, Arm64.Reg.x13, Arm64.Reg.x14, Arm64.Reg.x17,
    res, carry, carry_word, addLimbs, leftWords, partialLows, partialHighs, wideRegisters]

private theorem zero_carry (a : Word) : (addWord a 0#64 false).2 = false := by
  simp [addWord_carry]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem add_partials_high (s : Arm64.State) :
    let sum := addLimbs (leftWords s) (partialHighs s)
    let t := runDecoded addHighProducts s
    wideRegisters t = (sum.1, s.readReg64 .x10 + BitVec.ofNat 64 sum.2.toNat) ∧
      t.readReg64 .x17 = s.readReg64 .x17 := by
  have res (a b : Word) (c : Bool) := (addWithCarry64_word a b c).1
  have carry (a b : Word) (c : Bool) := (addWithCarry64_word a b c).2
  simp (config := {decide := true}) [addHighProducts, runDecoded, adds, adcs, adc,
    Arm64.execInstWithSvc, Arm64.execAddSubShift, Arm64.execAddSubCarry, Arm64.evalAddSub,
    Arm64.State.readReg, Arm64.State.writeReg, Arm64.shiftVal, Arm64.shift64,
    Arm64.Reg.x3, Arm64.Reg.x4, Arm64.Reg.x5, Arm64.Reg.x6, Arm64.Reg.x7, Arm64.Reg.x8,
    Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x17,
    res, carry, carry_word, addLimbs, addWord_add, zero_carry, leftWords, partialHighs, wideRegisters]

set_option maxRecDepth 16384 in
theorem top_fold_effect (s : Arm64.State) (factor : s.readReg64 .x17 = 38#64) :
    let t := runDecoded foldTop s
    (leftWords t, t.pstate.c) = reduceWide (wideRegisters s) ∧ t.readReg64 .x17 = 38 := by
  have res (a b : Word) (c : Bool) := (addWithCarry64_word a b c).1
  have carry (a b : Word) (c : Bool) := (addWithCarry64_word a b c).2
  simp (config := {decide := true}) [foldTop, runDecoded, mul, adds, adcs, Arm64.execInstWithSvc,
    Arm64.execDataProc3, Arm64.execAddSubShift, Arm64.execAddSubCarry, Arm64.evalAddSub,
    Arm64.State.readReg, Arm64.State.writeReg, Arm64.shiftVal, Arm64.shift64,
    Arm64.Reg.x3, Arm64.Reg.x4, Arm64.Reg.x5, Arm64.Reg.x6, Arm64.Reg.x10, Arm64.Reg.x17,
    res, carry, leftWords, reduceWide, wideRegisters, addLimbs, factor]

private theorem scale_mask (c : Bool) : (if c = false then 0#64 else 38#64) = mask38 c := by
  cases c <;> decide

set_option maxRecDepth 16384 in
theorem last_fold_effect (s : Arm64.State) (factor : s.readReg64 .x17 = 38#64) :
    leftWords (runDecoded foldLast s) = addLastCarry38 (leftWords s, s.pstate.c) := by
  have res (a b : Word) (c : Bool) := (addWithCarry64_word a b c).1
  simp (config := {decide := true}) [foldLast, runDecoded, mul, Arm64.execInstWithSvc,
    Arm64.execCondSelect, Arm64.ConditionHolds, Arm64.execDataProc3, Arm64.execAddSubShift, Arm64.evalAddSub,
    Arm64.State.readReg, Arm64.State.writeReg, Arm64.shiftVal, Arm64.shift64,
    Arm64.Reg.x3, Arm64.Reg.x4, Arm64.Reg.x5, Arm64.Reg.x6, Arm64.Reg.x10, Arm64.Reg.x17,
    res, leftWords, addLastCarry38, scale_mask, addWord_add, factor]

def reduction : List Arm64.Instr :=
  multiplyHighBy38 ++ addLowProducts ++ addHighProducts ++ foldTop ++ foldLast

theorem reduction_effect (s : Arm64.State) :
    leftWords (runDecoded reduction s) = finishReduction (leftWords s) (rightWords s) := by
  let a := runDecoded multiplyHighBy38 s
  let b := runDecoded addLowProducts a
  let c := runDecoded addHighProducts b
  let d := runDecoded foldTop c
  let p0 := mulWords (rightWords s).low 38
  let p1 := mulWords (rightWords s).midLow 38
  let p2 := mulWords (rightWords s).midHigh 38
  let p3 := mulWords (rightWords s).high 38
  obtain ⟨aLow, aPartial, aHigh, aTop, aFactor⟩ := partial_products s
  obtain ⟨bResult, bHigh, bFactor⟩ := add_partials_low a
  obtain ⟨cResult, cFactor⟩ := add_partials_high b
  have rLow : leftWords b = (addLimbs (leftWords s) ⟨p0.1,p1.1,p2.1,p3.1⟩).1 := by
    have snap := congrArg Prod.fst bResult
    change leftWords b = _ at snap
    rw [snap, aLow, aPartial]
  have rHigh : b.readReg64 .x10 =
      p3.2 + BitVec.ofNat 64 (addLimbs (leftWords s) ⟨p0.1,p1.1,p2.1,p3.1⟩).2.toNat := by
    have snap := congrArg Prod.snd bResult
    change b.readReg64 .x10 = _ at snap
    rw [snap, aLow, aPartial, aTop]
  have combined : wideRegisters c = firstReduction (leftWords s) (rightWords s) := by
    rw [cResult, rLow, bHigh, aHigh, rHigh]
    rfl
  obtain ⟨dResult, dFactor⟩ := top_fold_effect c (cFactor.trans (bFactor.trans aFactor))
  have last := last_fold_effect d dFactor
  simp only [reduction, run_append]
  change leftWords (runDecoded foldLast d) = _
  rw [last]
  change addLastCarry38 (leftWords d, d.pstate.c) = _
  rw [dResult, combined]
  rfl

end Crypto.X25519.Mul.Standard.ARM64
