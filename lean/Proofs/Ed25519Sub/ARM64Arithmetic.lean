import Proofs.Ed25519Sub.ARM64Code

namespace Crypto.Ed25519.Sub.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.X25519.Add (Word Words mask38)
open Crypto.X25519.Add.ARM64 (leftWords rightWords)
open Crypto.Curve25519Sub (subWord subLimbs subBorrow38)
open Crypto.Curve25519Sub.ARM64 (difference)
open Crypto.Poly1305 (radix)
open Crypto.ARM64.Imported (addWithCarry64_sub)
open Crypto.Poly1305.ARM64 (addWithCarry64_word)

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

@[simp] private theorem write_reg_flags (s : Arm64.State) (r : Arm64.Reg) (v : BitVec 64) :
    (s.writeReg64 r v).pstate = s.pstate := by cases r <;> rfl

private theorem scale_mask (c : Bool) :
    (if c = false then 38#64 else 0#64) = mask38 (!c) := by cases c <;> decide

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
  simp (config := {decide := true}) [fold, runDecoded, Arm64.execInstWithSvc,
    Arm64.execCondSelect, Arm64.ConditionHolds, Arm64.execMoveWide,
    Arm64.execAddSubShift, Arm64.execAddSubCarry, Arm64.evalAddSub, Arm64.State.readReg,
    Arm64.State.writeReg, Arm64.Reg.x3, Arm64.Reg.x4, Arm64.Reg.x5, Arm64.Reg.x6,
    Arm64.Reg.x11, Arm64.Reg.x12, leftWords, subBorrow38, subLimbs, result, nonBorrow, zeroResult, zeroNonBorrow, Arm64.shiftVal, Arm64.shift64, scale_mask]

end Crypto.Ed25519.Sub.ARM64
