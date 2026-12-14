import Proofs.ModularAdd.RISCVEffects
import Proofs.Secp256k1ModSub.RISCVCode
import Proofs.ModularSub.LimbArithmetic

namespace Crypto.Secp256k1.ModSub.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.P256.ModAdd
open Crypto.Ed25519.ScalarAdd.RISCV64 (scalar execute accumulated readLimbs finishCode finish_effect writeLimbs)
open Crypto.P256.ModAdd.RISCV64 (flagWord single_borrow sub_lo repeated_sub borrow_after_sub initial_carry carry_after_add add_regs)
open Crypto.AES128CTR.RISCV64 (Op)
open Crypto.Poly1305 (addWord_add)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 11000000 in
theorem difference_effect (s : CPU) :
    let diff := subLimbs (readLimbs s.mem (s.reg 10#5)) (readLimbs s.mem (s.reg 11#5))
    let out := execute difference s
    accumulated out = diff.1 ∧ out.reg 30#5 = flagWord diff.2 ∧ out.mem = s.mem ∧
      out.reg 13#5 = s.reg 13#5 ∧ out.reg 12#5 = s.reg 12#5 ∧ out.reg 1#5 = s.reg 1#5 ∧
      out.reg 2#5 = s.reg 2#5 := by
  simp (config := {decide := true}) [difference, execute, scalar, Op.step,
    Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.load, accumulated, readLimbs, subLimbs,
    -BitVec.toNat_sub, -BitVec.toNat_ofNat, -BitVec.toNat_or]
  simp only [single_borrow, sub_lo, repeated_sub, borrow_after_sub, true_and]

private theorem keep_masked (value : Word) (borrow : Bool) :
    value &&& (-flagWord borrow) = if borrow then value else 0#64 := by
  have full : value &&& 18446744073709551615#64 = value := by bv_kernel
  cases borrow
  · simp [flagWord]
  · simpa only [show -flagWord true = 18446744073709551615#64 by decide, if_true] using full

private theorem merged_carry (a b : Word) (input : Bool) :
    flagWord (Crypto.Poly1305.addWord a b false).2 |||
      (if (Crypto.Poly1305.addWord a b input).1.toNat < (flagWord input).toNat then 1#64 else 0#64) =
      flagWord (Crypto.Poly1305.addWord a b input).2 := by
  rw [BitVec.or_comm]
  exact carry_after_add a b input

set_option maxRecDepth 12000 in
set_option maxHeartbeats 11000000 in
theorem correction_effect (s : CPU) (borrow : Bool) (flag : s.reg 30#5 = flagWord borrow) :
    let m := readLimbs s.mem (s.reg 12#5)
    let out := execute correction s
    accumulated out = (if borrow then (addLimbs (accumulated s) m).1 else accumulated s) ∧
      out.mem = s.mem ∧ out.reg 13#5 = s.reg 13#5 ∧ out.reg 1#5 = s.reg 1#5 ∧ out.reg 2#5 = s.reg 2#5 := by
  have zero : s.reg 0#5 = 0#64 := rfl
  cases borrow <;>
    simp (config := {decide := true}) [correction, execute, scalar, Op.step,
      Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.load, accumulated, readLimbs, addLimbs,
      flag, zero, keep_masked, -BitVec.toNat_add, -BitVec.toNat_ofNat, -BitVec.toNat_or, -BitVec.toNat_and]
  all_goals simp only [initial_carry, merged_carry, add_regs, addWord_add, true_and]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem serial_effect (s : CPU) :
    let a := readLimbs s.mem (s.reg 10#5)
    let b := readLimbs s.mem (s.reg 11#5)
    let m := readLimbs s.mem (s.reg 12#5)
    let out := execute code s
    out.mem = writeLimbs s.mem (s.reg 13#5) (subtractResidues a b m) ∧
      out.pc = s.reg 1#5 &&& 18446744073709551614#64 ∧ out.reg 2#5 = s.reg 2#5 ∧ out.reg 10#5 = 0 := by
  let a := readLimbs s.mem (s.reg 10#5)
  let b := readLimbs s.mem (s.reg 11#5)
  let m := readLimbs s.mem (s.reg 12#5)
  let diff := subLimbs a b
  let subtracted := execute difference s
  let corrected := execute correction subtracted
  obtain ⟨diffResult, borrow, diffMem, diffPtr, diffMod, diffReturn, diffStack⟩ := difference_effect s
  obtain ⟨correctResult, correctMem, correctPtr, correctReturn, correctStack⟩ :=
    correction_effect subtracted diff.2 borrow
  rw [diffResult, diffMem, diffMod] at correctResult
  have selected : accumulated corrected = subtractResidues a b m := correctResult
  obtain ⟨written, finalStack, zero, returned⟩ := finish_effect corrected
  rw [correctMem, diffMem, correctPtr, diffPtr, selected] at written
  have stack : (execute finishCode corrected).reg 2#5 = s.reg 2#5 := by
    exact finalStack.trans (correctStack.trans diffStack)
  have link : (execute finishCode corrected).pc = s.reg 1#5 &&& 18446744073709551614#64 := by
    rw [returned, correctReturn, diffReturn]
  simpa only [code, execute, List.foldl_append] using
    (show (execute finishCode corrected).mem = writeLimbs s.mem (s.reg 13#5) (subtractResidues a b m) ∧
      (execute finishCode corrected).pc = s.reg 1#5 &&& 18446744073709551614#64 ∧
      (execute finishCode corrected).reg 2#5 = s.reg 2#5 ∧ (execute finishCode corrected).reg 10#5 = 0 from ⟨written, link, stack, zero⟩)

end Crypto.Secp256k1.ModSub.RISCV64
