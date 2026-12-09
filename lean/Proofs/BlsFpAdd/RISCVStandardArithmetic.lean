import Proofs.BlsFpAdd.RISCVStandardCode
import Proofs.BlsFpAdd.Limbs

namespace Crypto.BlsFpAdd.RISCV64.Standard

open Crypto.RISCV64 (CPU Memory)
open Crypto.X25519.Add (Word)
open Crypto.BlsFpNeg (Words subLimbs)
open Crypto.BlsFpSub (addLimbs subWord_agrees)
open Crypto.BlsFpSub.RISCV64 (execute accumulated readLimbs)
open Crypto.P256.ModAdd.RISCV64 (flagWord single_borrow sub_lo repeated_sub borrow_after_sub
  initial_carry carry_after_add add_regs)
open Crypto.Poly1305 (addWord addWord_add)
open Crypto.Curve25519Sub (subWord)
open Crypto.Poly1305.RISCV64 (Op)
open Crypto.X25519.Add.RISCV64 (scalar)

private theorem off0 : ((0 : Int) : Word) = 0#64 := rfl
private theorem off8 : ((8 : Int) : Word) = 8#64 := rfl
private theorem off16 : ((16 : Int) : Word) = 16#64 := rfl
private theorem off24 : ((24 : Int) : Word) = 24#64 := rfl
private theorem off32 : ((32 : Int) : Word) = 32#64 := rfl
private theorem off40 : ((40 : Int) : Word) = 40#64 := rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 15000000 in
theorem adds_effect (s : CPU) :
    let sum := addLimbs (readLimbs s.mem (s.reg 11#5)) (readLimbs s.mem (s.reg 12#5))
    let out := execute adds s
    accumulated out = sum.1 ∧ out.reg 7#5 = flagWord sum.2 ∧ out.mem = s.mem ∧ out.pc = s.pc + 140#64 ∧
      out.reg 10#5 = s.reg 10#5 ∧ out.reg 1#5 = s.reg 1#5 ∧ out.reg 2#5 = s.reg 2#5 := by
  have zero : s.reg 0#5 = flagWord false := rfl
  simp (config := {decide := true}) [adds, addPair, execute, scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.load, accumulated, readLimbs, addLimbs,
    zero, off0, off8, off16, off24, off32, off40, -BitVec.toNat_add, -BitVec.toNat_ofNat, -BitVec.toNat_or]
  simp only [initial_carry, carry_after_add, add_regs, addWord_add, true_and]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

set_option maxRecDepth 8192 in
theorem locate_effect (s : CPU) :
    let out := execute locate s
    accumulated out = accumulated s ∧ out.reg 7#5 = s.reg 7#5 ∧ out.reg 29#5 = 0#64 ∧
      out.reg 11#5 = s.pc + BitVec.ofNat 64 (riscvModulusOffset - 140) ∧ out.mem = s.mem ∧
      out.reg 10#5 = s.reg 10#5 ∧ out.reg 1#5 = s.reg 1#5 ∧ out.reg 2#5 = s.reg 2#5 := by
  have zero : s.reg 0#5 = 0#64 := rfl
  simp (config := {decide := true}) [locate, execute, scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, accumulated, zero, BitVec.add_assoc, riscvModulusOffset, Crypto.BlsFpAdd.StandardImage.riscvModulusOffset]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 15000000 in
theorem borrows_effect (s : CPU) (zero : s.reg 29#5 = flagWord false) :
    let out := execute borrows s
    let difference := subLimbs (accumulated s) (readLimbs s.mem (s.reg 11#5))
    accumulated out = accumulated s ∧ out.reg 29#5 = flagWord difference.2 ∧
      out.reg 7#5 = s.reg 7#5 ∧ out.reg 11#5 = s.reg 11#5 ∧ out.mem = s.mem ∧
      out.reg 10#5 = s.reg 10#5 ∧ out.reg 1#5 = s.reg 1#5 ∧ out.reg 2#5 = s.reg 2#5 := by
  simp (config := {decide := true}) [borrows, borrowFrom, execute, scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.load, accumulated, readLimbs, subLimbs,
    zero, off0, off8, off16, off24, off32, off40, -BitVec.toNat_sub, -BitVec.toNat_ofNat, -BitVec.toNat_or]
  simp only [single_borrow, sub_lo, borrow_after_sub]
  simp only [subWord_agrees]

private theorem flip_flag (borrow : Bool) : flagWord borrow ^^^ 1#64 = flagWord (!borrow) := by
  cases borrow <;> decide

set_option maxRecDepth 8192 in
theorem mask_effect (s : CPU) (carry : s.reg 7#5 = 0#64) (borrow : Bool)
    (saved : s.reg 29#5 = flagWord borrow) :
    let out := execute planMask (invertBorrow.step s)
    accumulated out = accumulated s ∧ out.reg 7#5 = -flagWord (!borrow) ∧ out.reg 29#5 = 0#64 ∧
      out.reg 11#5 = s.reg 11#5 ∧ out.mem = s.mem ∧ out.reg 10#5 = s.reg 10#5 ∧
      out.reg 1#5 = s.reg 1#5 ∧ out.reg 2#5 = s.reg 2#5 := by
  have zero : s.reg 0#5 = 0#64 := rfl
  simp (config := {decide := true}) [planMask, Crypto.AES128CTR.RISCV64.Op.step, execute, scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, accumulated, zero, carry, saved, flip_flag]

private theorem masked (value : Word) (chosen : Bool) :
    value &&& (-flagWord chosen) = if chosen then value else 0#64 := by
  cases chosen
  · simp [flagWord]
  · have full : value &&& 18446744073709551615#64 = value := by bv_kernel
    simpa only [show -flagWord true = 18446744073709551615#64 by decide, if_true] using full

private theorem sub_zero (v : Word) : subWord v 0#64 false = (v, false) := by simp [subWord]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 15000000 in
theorem correction_effect (s : CPU) (chosen : Bool) (mask : s.reg 7#5 = -flagWord chosen)
    (clearBorrow : s.reg 29#5 = flagWord false) :
    let out := execute correction s
    let factor := readLimbs s.mem (s.reg 11#5)
    accumulated out = (if chosen then (subLimbs (accumulated s) factor).1 else accumulated s) ∧
      out.mem = s.mem ∧ out.reg 10#5 = s.reg 10#5 ∧ out.reg 1#5 = s.reg 1#5 ∧ out.reg 2#5 = s.reg 2#5 := by
  cases chosen <;>
    simp (config := {decide := true}) [correction, subtractMasked, execute, scalar, Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.load, accumulated, readLimbs, subLimbs,
      mask, clearBorrow, masked, off0, off8, off16, off24, off32, off40, -BitVec.toNat_sub, -BitVec.toNat_ofNat, -BitVec.toNat_or, -BitVec.toNat_and]
  all_goals simp only [single_borrow, sub_lo, repeated_sub, borrow_after_sub, true_and]
  all_goals simp only [subWord_agrees]
  all_goals simp [flagWord, Bool.toNat_false, sub_zero]

end Crypto.BlsFpAdd.RISCV64.Standard
