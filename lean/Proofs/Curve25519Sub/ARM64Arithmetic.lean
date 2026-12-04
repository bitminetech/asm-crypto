import Models.Curve25519SubImage
import Proofs.Curve25519Sub.FinalArithmetic
import Proofs.X25519Add.ARM64Arithmetic
import Proofs.ARM64.ImportedArithmetic
import Proofs.Poly1305.ARM64Emit
import Proofs.Poly1305.ARM64BlockMultiply

namespace Crypto.Curve25519Sub.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.X25519.Add (Word Words mask38)
open Crypto.X25519.Add.ARM64 (loads stores leftWords rightWords)
open Crypto.Poly1305 (addWord radix)
open Crypto.ARM64.Imported (addWithCarry64_sub)
open Crypto.Poly1305.ARM64 (addWithCarry64_word)

def difference : List Arm64.Instr :=
  [.addSubShift .W64 .SUBS .x3 .x3 .x7 .LSL 0,
   .addSubCarry .W64 .SUBS .x4 .x4 .x8,
   .addSubCarry .W64 .SUBS .x5 .x5 .x9,
   .addSubCarry .W64 .SUBS .x6 .x6 .x10]

def readBorrow : Arm64.Instr := .condSelect .W64 .CSINC .x11 .xzr .xzr .CS
def scaleBorrow : Arm64.Instr := .dataProc3 .W64 .MADD .x11 .x11 .x12 .xzr

def fold : List Arm64.Instr :=
  [readBorrow, .moveWide .W64 .MOVZ .x12 38#16 0, scaleBorrow,
   .addSubShift .W64 .SUBS .x3 .x3 .x11 .LSL 0,
   .addSubCarry .W64 .SUBS .x4 .x4 .xzr,
   .addSubCarry .W64 .SUBS .x5 .x5 .xzr,
   .addSubCarry .W64 .SUBS .x6 .x6 .xzr]

def finalFold : List Arm64.Instr :=
  [readBorrow, scaleBorrow, .addSubShift .W64 .SUB .x3 .x3 .x11 .LSL 0]

def program : List Arm64.Instr := loads ++ difference ++ fold ++ finalFold ++ stores ++ [.ret .lr]

set_option maxRecDepth 8192 in
theorem exact_program :
    instructions.mapM Crypto.Keccak256.ARM64.decodeChunk = some program := by
  decide +kernel

private theorem armSubWord (a b : Word) (carry : Bool) :
    (Arm64.AddWithCarry64 a (~~~b) carry).1 = (subWord a b (!carry)).1 ∧
      (Arm64.AddWithCarry64 a (~~~b) carry).2.c = !((subWord a b (!carry)).2) := by
  obtain ⟨result, flag⟩ := addWithCarry64_word a (~~~b) carry
  have bBound := b.isLt
  constructor
  · cases carry
    · simp only [Bool.not_false, subWord, Bool.toNat_true]
      rw [result]
      rw [Crypto.Poly1305.addWord_add]
      rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg a b, BitVec.neg_eq_not_add b]
      simp [BitVec.add_assoc]
    · simpa [subWord] using addWithCarry64_sub a b
  · rw [flag]
    have carryBound : carry.toNat ≤ 1 := by cases carry <;> decide
    change decide (radix ≤ a.toNat + (~~~b).toNat + carry.toNat) =
      !(decide (a.toNat < b.toNat + (!carry).toNat))
    rw [BitVec.toNat_not]
    have c : (!carry).toNat + carry.toNat = 1 := by cases carry <;> decide
    by_cases order : a.toNat < b.toNat + (!carry).toNat
    · have high : ¬radix ≤ a.toNat + (2 ^ 64 - 1 - b.toNat) + carry.toNat := by
        unfold radix
        omega
      simp only [order, high, decide_true, decide_false, Bool.not_true]
    · have low : radix ≤ a.toNat + (2 ^ 64 - 1 - b.toNat) + carry.toNat := by
        unfold radix
        omega
      simp only [order, low, decide_true, decide_false, Bool.not_false]

private theorem armSubWordZero (a : Word) (carry : Bool) :
    (Arm64.AddWithCarry64 a 18446744073709551615#64 carry).1 = (subWord a 0#64 (!carry)).1 ∧
      (Arm64.AddWithCarry64 a 18446744073709551615#64 carry).2.c = !((subWord a 0#64 (!carry)).2) :=
  armSubWord a 0 carry

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem difference_effect (s : Arm64.State) :
    let out := runDecoded difference s
    (leftWords out, !out.pstate.c) = subLimbs (leftWords s) (rightWords s) := by
  have result (a b : Word) (c : Bool) := (armSubWord a b c).1
  have nonBorrow (a b : Word) (c : Bool) := (armSubWord a b c).2
  simp (config := {decide := true}) [difference, runDecoded, Arm64.execInstWithSvc,
    Arm64.execAddSubShift, Arm64.execAddSubCarry, Arm64.evalAddSub, Arm64.State.readReg,
    Arm64.State.writeReg, Arm64.Reg.x3, Arm64.Reg.x4, Arm64.Reg.x5, Arm64.Reg.x6,
    Arm64.Reg.x7, Arm64.Reg.x8, Arm64.Reg.x9, Arm64.Reg.x10, leftWords, rightWords,
    subLimbs, result, nonBorrow, Arm64.shiftVal, Arm64.shift64]

private theorem scale_mask (c : Bool) :
    (if c = true then 0#64 else 38#64) = mask38 (!c) := by cases c <;> decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
theorem fold_effect (s : Arm64.State) :
    let out := runDecoded fold s
    (leftWords out, !out.pstate.c) = subBorrow38 (leftWords s, !s.pstate.c) ∧
      out.readReg64 .x12 = 38#64 := by
  have result (a b : Word) (c : Bool) := (armSubWord a b c).1
  have nonBorrow (a b : Word) (c : Bool) := (armSubWord a b c).2
  have zeroResult (a : Word) (c : Bool) := (armSubWordZero a c).1
  have zeroNonBorrow (a : Word) (c : Bool) := (armSubWordZero a c).2
  simp (config := {decide := true}) [fold, readBorrow, scaleBorrow, runDecoded, Arm64.execInstWithSvc,
    Arm64.execCondSelect, Arm64.ConditionHolds, Arm64.execMoveWide, Arm64.execDataProc3,
    Arm64.execAddSubShift, Arm64.execAddSubCarry, Arm64.evalAddSub, Arm64.State.readReg,
    Arm64.State.writeReg, Arm64.Reg.x3, Arm64.Reg.x4, Arm64.Reg.x5, Arm64.Reg.x6,
    Arm64.Reg.x11, Arm64.Reg.x12, leftWords, subBorrow38, subLimbs, result, nonBorrow, zeroResult, zeroNonBorrow, Arm64.shiftVal, Arm64.shift64, scale_mask]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem final_fold_effect (s : Arm64.State) (constant : s.readReg64 .x12 = 38#64) :
    leftWords (runDecoded finalFold s) = subLastBorrow38 (leftWords s, !s.pstate.c) := by
  simp (config := {decide := true}) [finalFold, readBorrow, scaleBorrow, runDecoded, Arm64.execInstWithSvc,
    Arm64.execCondSelect, Arm64.ConditionHolds, Arm64.execDataProc3, Arm64.execAddSubShift,
    Arm64.evalAddSub, Arm64.State.readReg, Arm64.State.writeReg, Arm64.Reg.x3, Arm64.Reg.x4,
    Arm64.Reg.x5, Arm64.Reg.x6, Arm64.Reg.x11, Arm64.Reg.x12, leftWords, subLastBorrow38,
    Arm64.shiftVal, Arm64.shift64, scale_mask, addWithCarry64_sub, constant]

end Crypto.Curve25519Sub.ARM64
