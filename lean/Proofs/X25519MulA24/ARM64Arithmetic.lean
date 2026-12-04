import Proofs.X25519MulA24.ARM64Program
import Proofs.X25519MulA24.Limbs

namespace Crypto.X25519.MulA24.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.X25519.Add (Word Words addLimbs addLastCarry38 mask38)
open Crypto.X25519.Add.ARM64 (leftWords)
open Crypto.Poly1305 (mulWords addWord addWord_add addWord_result radix)
open Crypto.Poly1305.ARM64 (mul mulHigh adc addWithCarry64_word)

private theorem low_product (a b : Word) : a * b = (mulWords a b).1 := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_mul, mulWords]

private theorem high_product (a b : Word) :
    (((a.zeroExtend 128 * b.zeroExtend 128) >>> (64 : Nat)).truncate 64) = (mulWords a b).2 := by
  have aFit := a.isLt
  have bFit := b.isLt
  have bound : a.toNat * b.toNat < 2 ^ 128 := by
    have p := Nat.mul_lt_mul_of_lt_of_lt aFit bFit
    exact p.trans_eq (by decide)
  have hav : (a.zeroExtend 128).toNat = a.toNat := by
    rw [BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  have hbv : (b.zeroExtend 128).toNat = b.toNat := by
    rw [BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow, BitVec.toNat_mul, hav, hbv, Nat.mod_eq_of_lt bound, mulWords, BitVec.toNat_ofNat, radix]

abbrev Products := (Word × Word) × (Word × Word) × (Word × Word) × (Word × Word)

def readProducts (s : Arm64.State) : Products :=
  (⟨s.readReg64 .x11, s.readReg64 .x12⟩, ⟨s.readReg64 .x13, s.readReg64 .x14⟩,
   ⟨s.readReg64 .x15, s.readReg64 .x16⟩, ⟨s.readReg64 .x9, s.readReg64 .x7⟩)

def multiplyWords (a : Words) : Products :=
  (mulWords a.low multiplier, mulWords a.midLow multiplier,
   mulWords a.midHigh multiplier, mulWords a.high multiplier)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 11000000 in
theorem products_effect (s : Arm64.State) :
    readProducts (runDecoded products s) = multiplyWords (leftWords s) := by
  have high (a : Word) :
      BitVec.setWidth 64 ((a.setWidth 128 * 121665#128) >>> (64 : Nat)) = (mulWords a multiplier).2 :=
    high_product a multiplier
  simp (config := {decide := true}) [products, runDecoded, mul, mulHigh, Arm64.execInstWithSvc,
    Arm64.execMoveWide, Arm64.execDataProc3, Arm64.State.readReg, Arm64.State.writeReg,
    Arm64.Reg.x3, Arm64.Reg.x4, Arm64.Reg.x5, Arm64.Reg.x6, Arm64.Reg.x7, Arm64.Reg.x9,
    Arm64.Reg.x11, Arm64.Reg.x12, Arm64.Reg.x13, Arm64.Reg.x14, Arm64.Reg.x15, Arm64.Reg.x16,
    Arm64.Reg.x17, low_product, high, readProducts, multiplyWords, leftWords]

def assemble (p : Products) : Words × Word := assembleColumns p.1 p.2.1 p.2.2.1 p.2.2.2

theorem assemble_scale (a : Words) : assemble (multiplyWords a) = scaleLimbs a := productColumns_eq a

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem columns_effect (s : Arm64.State) :
    let out := runDecoded columns s
    (leftWords out, out.readReg64 .x7) = assemble (readProducts s) := by
  have res (a b : Word) (c : Bool) := (addWithCarry64_word a b c).1
  have carry (a b : Word) (c : Bool) := (addWithCarry64_word a b c).2
  have last (a : Word) (c : Bool) : (addWord a 0#64 c).1 = a + BitVec.ofNat 64 c.toNat := by
    rw [addWord_result]
    change a + 0#64 + BitVec.ofNat 64 c.toNat = _
    rw [BitVec.add_zero]
  simp (config := {decide := true}) [columns, runDecoded, adc, Arm64.execInstWithSvc,
    Arm64.execLogicalShift, Arm64.evalLogical, Arm64.execAddSubShift, Arm64.execAddSubCarry, Arm64.evalAddSub,
    Arm64.State.readReg, Arm64.State.writeReg, Arm64.shiftVal, Arm64.shift64,
    Arm64.Reg.x3, Arm64.Reg.x4, Arm64.Reg.x5, Arm64.Reg.x6, Arm64.Reg.x7, Arm64.Reg.x9,
    Arm64.Reg.x11, Arm64.Reg.x12, Arm64.Reg.x13, Arm64.Reg.x14, Arm64.Reg.x15, Arm64.Reg.x16,
    res, carry, last, leftWords, assemble, assembleColumns, readProducts]

set_option maxRecDepth 16384 in
theorem first_fold_effect (s : Arm64.State) :
    let out := runDecoded firstFold s
    (leftWords out, out.pstate.c) = reduceWide (leftWords s, s.readReg64 .x7) ∧
      out.readReg64 .x17 = 38#64 := by
  have res (a b : Word) (c : Bool) := (addWithCarry64_word a b c).1
  have carry (a b : Word) (c : Bool) := (addWithCarry64_word a b c).2
  simp (config := {decide := true}) [firstFold, runDecoded, mul, Arm64.execInstWithSvc,
    Arm64.execMoveWide, Arm64.execDataProc3, Arm64.execAddSubShift, Arm64.execAddSubCarry, Arm64.evalAddSub,
    Arm64.State.readReg, Arm64.State.writeReg, Arm64.shiftVal, Arm64.shift64,
    Arm64.Reg.x3, Arm64.Reg.x4, Arm64.Reg.x5, Arm64.Reg.x6, Arm64.Reg.x7, Arm64.Reg.x17,
    res, carry, leftWords, reduceWide, addLimbs]

private theorem scale_mask (c : Bool) : (if c = false then 0#64 else 38#64) = mask38 c := by
  cases c <;> decide

set_option maxRecDepth 16384 in
theorem last_fold_effect (s : Arm64.State) (factor : s.readReg64 .x17 = 38#64) :
    leftWords (runDecoded lastFold s) = addLastCarry38 (leftWords s, s.pstate.c) := by
  have res (a b : Word) (c : Bool) := (addWithCarry64_word a b c).1
  simp (config := {decide := true}) [lastFold, runDecoded, mul, Arm64.execInstWithSvc,
    Arm64.execCondSelect, Arm64.ConditionHolds, Arm64.execDataProc3, Arm64.execAddSubShift, Arm64.evalAddSub,
    Arm64.State.readReg, Arm64.State.writeReg, Arm64.shiftVal, Arm64.shift64,
    Arm64.Reg.x3, Arm64.Reg.x4, Arm64.Reg.x5, Arm64.Reg.x6, Arm64.Reg.x7, Arm64.Reg.x17,
    res, leftWords, addLastCarry38, scale_mask, addWord_add, factor]

end Crypto.X25519.MulA24.ARM64
