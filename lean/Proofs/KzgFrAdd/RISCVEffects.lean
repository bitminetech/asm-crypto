import Proofs.KzgFrAdd.RISCVCode
import Proofs.ModularAdd.RISCVEffects

namespace Crypto.Kzg.FrAdd.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.P256.ModAdd
open Crypto.P256.ModAdd.RISCV64 (scalar execute readLimbs flagWord single_borrow sub_lo repeated_sub
  borrow_after_sub initial_carry carry_after_add add_regs writeLimbs)
open Crypto.Poly1305 (addWord_add)
open Crypto.AES128CTR.RISCV64 (Op)

def accumulated (s : CPU) : Words := ⟨s.reg 13#5, s.reg 14#5, s.reg 15#5, s.reg 16#5⟩
def constantAddr (base : Word) : Word := base + BitVec.ofNat 64 riscvModulusOffset

set_option maxRecDepth 12000 in
set_option maxHeartbeats 11000000 in
theorem sum_effect (s : CPU) :
    let sum := addLimbs (readLimbs s.mem (s.reg 10#5)) (readLimbs s.mem (s.reg 11#5))
    let out := execute sumCode s
    accumulated out = sum.1 ∧ out.reg 7#5 = flagWord sum.2 ∧ out.mem = s.mem ∧
      out.pc = s.pc + 92 ∧ out.reg 12#5 = s.reg 12#5 ∧ out.reg 1#5 = s.reg 1#5 ∧ out.reg 2#5 = s.reg 2#5 := by
  have zero : s.reg 0#5 = flagWord false := rfl
  simp (config := {decide := true}) [sumCode, execute, scalar, Op.step,
    Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.load, accumulated, readLimbs, addLimbs,
    zero, -BitVec.toNat_add, -BitVec.toNat_ofNat, -BitVec.toNat_or]
  simp only [initial_carry, carry_after_add, add_regs, addWord_add, true_and]
  all_goals simp [BitVec.add_assoc]

set_option maxRecDepth 8192 in
theorem locate_effect (s : CPU) :
    let out := execute locate s
    accumulated out = accumulated s ∧ out.reg 10#5 = s.pc + BitVec.ofNat 64 (riscvModulusOffset - 92) ∧
      out.reg 7#5 = s.reg 7#5 ∧ out.mem = s.mem ∧
      out.reg 12#5 = s.reg 12#5 ∧ out.reg 1#5 = s.reg 1#5 ∧ out.reg 2#5 = s.reg 2#5 := by
  simp (config := {decide := true}) [locate, execute, scalar, Op.step,
    Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, accumulated, BitVec.add_assoc, riscvModulusOffset]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 11000000 in
theorem borrow_effect (s : CPU) :
    let diff := subLimbs (accumulated s) (readLimbs s.mem (s.reg 10#5))
    let out := execute measureBorrow s
    accumulated out = accumulated s ∧ out.reg 29#5 = flagWord diff.2 ∧ out.mem = s.mem ∧
      out.reg 7#5 = s.reg 7#5 ∧ out.reg 10#5 = s.reg 10#5 ∧
      out.reg 12#5 = s.reg 12#5 ∧ out.reg 1#5 = s.reg 1#5 ∧ out.reg 2#5 = s.reg 2#5 := by
  have zero : s.reg 0#5 = flagWord false := rfl
  simp (config := {decide := true}) [measureBorrow, execute, scalar, Op.step,
    Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.load, accumulated, readLimbs, subLimbs,
    zero, -BitVec.toNat_sub, -BitVec.toNat_ofNat, -BitVec.toNat_or]
  simp only [single_borrow, sub_lo, borrow_after_sub, true_and]

private theorem use_reduced (carry borrow : Bool) :
    - (flagWord carry ||| (flagWord borrow ^^^ 1#64)) = - flagWord (carry || !borrow) := by
  cases carry <;> cases borrow <;> decide +kernel

set_option maxRecDepth 8192 in
theorem mask_effect (s : CPU) (carry borrow : Bool)
    (carryReg : s.reg 7#5 = flagWord carry) (borrowReg : s.reg 29#5 = flagWord borrow) :
    let out := execute selectMask s
    accumulated out = accumulated s ∧ out.reg 7#5 = -flagWord (carry || !borrow) ∧
      out.reg 29#5 = 0 ∧ out.reg 10#5 = s.reg 10#5 ∧ out.mem = s.mem ∧
      out.reg 12#5 = s.reg 12#5 ∧ out.reg 1#5 = s.reg 1#5 ∧ out.reg 2#5 = s.reg 2#5 := by
  have zero : s.reg 0#5 = 0#64 := rfl
  simp (config := {decide := true}) [selectMask, execute, scalar, Op.step,
    Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, accumulated, zero, carryReg, borrowReg, use_reduced]

private theorem keep_masked (value : Word) (useModulus : Bool) :
    value &&& (-flagWord useModulus) = if useModulus then value else 0#64 := by
  have full : value &&& 18446744073709551615#64 = value := by bv_kernel
  cases useModulus
  · simp [flagWord]
  · simpa only [show -flagWord true = 18446744073709551615#64 by decide, if_true] using full

def zeroWords : Words := ⟨0, 0, 0, 0⟩

theorem sub_zero_word (w : Word) : subWord w 0#64 false = (w, false) := by
  have flag : flagWord (subWord w 0#64 false).2 = 0#64 := by
    rw [← single_borrow]
    simp
  have noBorrow : (subWord w 0#64 false).2 = false := by
    cases h : (subWord w 0#64 false).2 <;> simp_all [flagWord]
  have value : (subWord w 0#64 false).1 = w := by
    calc
      (subWord w 0#64 false).1 = w - (0 : Word) := (sub_lo w 0).symm
      _ = w := BitVec.sub_zero w
  exact Prod.ext value noBorrow

set_option maxRecDepth 12000 in
set_option maxHeartbeats 11000000 in
theorem reduce_effect (s : CPU) (useModulus : Bool)
    (mask : s.reg 7#5 = -flagWord useModulus) (clear : s.reg 29#5 = 0) :
    let m := if useModulus then readLimbs s.mem (s.reg 10#5) else zeroWords
    let out := execute subtractMasked s
    accumulated out = (subLimbs (accumulated s) m).1 ∧ out.mem = s.mem ∧
      out.reg 12#5 = s.reg 12#5 ∧ out.reg 1#5 = s.reg 1#5 ∧ out.reg 2#5 = s.reg 2#5 := by
  cases useModulus <;>
    simp (config := {decide := true}) [subtractMasked, execute, scalar, Op.step,
      Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.load, accumulated, readLimbs, subLimbs,
      zeroWords, mask, clear, keep_masked, -BitVec.toNat_sub, -BitVec.toNat_ofNat, -BitVec.toNat_or]
  · simp only [sub_zero_word, true_and]
  · simp only [single_borrow, sub_lo, repeated_sub, borrow_after_sub, true_and]

set_option maxRecDepth 8192 in
theorem stores_effect (s : CPU) :
    let out := execute stores s
    out.mem = writeLimbs s.mem (s.reg 12#5) (accumulated s) ∧
      out.pc = s.reg 1#5 &&& 18446744073709551614#64 ∧ out.reg 2#5 = s.reg 2#5 ∧ out.reg 10#5 = 0 := by
  simp (config := {decide := true}) [stores, execute, scalar, Op.step,
    Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.store, accumulated, writeLimbs,
    Crypto.HMACSHA256.ARM64.writeWords, Crypto.P256.ModAdd.RISCV64.wordAt]
  simp [Crypto.RISCV64.CPU.reg, Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.write]

end Crypto.Kzg.FrAdd.RISCV64
