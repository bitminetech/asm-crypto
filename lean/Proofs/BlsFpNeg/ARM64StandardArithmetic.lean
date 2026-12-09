import Proofs.BlsFpNeg.ARM64StandardCode
import Proofs.BlsFpNeg.Limbs
import Proofs.ARM64.ImportedArithmetic
import Proofs.Poly1305.ARM64Emit

namespace Crypto.BlsFpNeg.ARM64.Standard

open Crypto.BlsFpNeg

open Crypto.ARM64.Imported (runDecoded addWithCarry64_sub)
open Crypto.X25519.Add (Word)
open Crypto.Curve25519Sub (subWord)
open Crypto.Poly1305 (radix addWord)
open Crypto.Poly1305.ARM64 (addWithCarry64_word)

def inputWords (s : Arm64.State) : Words :=
  ⟨s.readReg64 .x3, s.readReg64 .x4, s.readReg64 .x5, s.readReg64 .x6, s.readReg64 .x7, s.readReg64 .x8⟩

def outputWords (s : Arm64.State) : Words :=
  ⟨s.readReg64 .x9, s.readReg64 .x10, s.readReg64 .x11, s.readReg64 .x12, s.readReg64 .x13, s.readReg64 .x14⟩

private theorem zeroFlag (w : Word) :
    (Arm64.AddWithCarry64 w 0xffffffffffffffff#64 true).2.z = (w == 0#64) := by
  change ((Arm64.AddWithCarry64 w (~~~0#64) true).1 == 0#64) = _
  rw [addWithCarry64_sub, BitVec.sub_zero]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6500000 in
theorem testZero_effect (s : Arm64.State) :
    let out := runDecoded testZero s
    out.readReg64 .x15 = nonzeroMask (inputWords s) ∧ inputWords out = inputWords s := by
  simp (config := {decide := true}) [testZero, runDecoded, Arm64.execInstWithSvc,
    Arm64.execLogicalShift, Arm64.evalLogical, Arm64.execAddSubImm, Arm64.evalAddSub,
    Arm64.execCondSelect, Arm64.ConditionHolds, Arm64.Reg.x3, Arm64.Reg.x4, Arm64.Reg.x5,
    Arm64.Reg.x6, Arm64.Reg.x7, Arm64.Reg.x8, Arm64.Reg.x15,
    Arm64.State.readReg, Arm64.State.writeReg, Arm64.shiftVal, Arm64.shift64,
    inputWords, Words.orReduce, nonzeroMask, zeroFlag]

theorem armSubWord (a b : Word) (carry : Bool) :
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

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8500000 in
theorem difference_effect (s : Arm64.State) :
    let out := runDecoded difference s
    outputWords out = (subLimbs (outputWords s) (inputWords s)).1 ∧
      out.readReg64 .x15 = s.readReg64 .x15 := by
  have result (a b : Word) (c : Bool) := (armSubWord a b c).1
  have nonBorrow (a b : Word) (c : Bool) := (armSubWord a b c).2
  simp (config := {decide := true}) [difference, runDecoded, Arm64.execInstWithSvc,
    Arm64.execAddSubShift, Arm64.execAddSubCarry, Arm64.evalAddSub, Arm64.State.readReg,
    Arm64.State.writeReg, Arm64.Reg.x3, Arm64.Reg.x4, Arm64.Reg.x5, Arm64.Reg.x6,
    Arm64.Reg.x7, Arm64.Reg.x8, Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x11, Arm64.Reg.x12,
    Arm64.Reg.x13, Arm64.Reg.x14, Arm64.Reg.x15, inputWords, outputWords, subLimbs, result, nonBorrow,
    Arm64.shiftVal, Arm64.shift64]

set_option maxRecDepth 8192 in
theorem mask_effect (s : Arm64.State) :
    outputWords (runDecoded mask s) = (outputWords s).mask (s.readReg64 .x15) := by
  simp (config := {decide := true}) [mask, runDecoded, Arm64.execInstWithSvc,
    Arm64.execLogicalShift, Arm64.evalLogical, Arm64.State.readReg, Arm64.State.writeReg,
    Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x11, Arm64.Reg.x12, Arm64.Reg.x13, Arm64.Reg.x14,
    Arm64.Reg.x15, outputWords, Words.mask, Arm64.shiftVal, Arm64.shift64]

end Crypto.BlsFpNeg.ARM64.Standard
