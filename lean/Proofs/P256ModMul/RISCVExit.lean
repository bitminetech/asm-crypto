import Proofs.P256ModMul.RISCVRound
import Proofs.P256ModMul.ReduceWide
import Proofs.ModularAdd.RISCVEffects

namespace Crypto.P256.ModMul.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.X25519.Add.RISCV64 (scalar)
open Crypto.P256.ModAdd (Words subLimbs)
open Crypto.P256.ModAdd.RISCV64 (readLimbs flagWord single_borrow sub_lo repeated_sub borrow_after_sub)
open Crypto.Kzg.FrMul (pack)

def accumLimbs (s : CPU) : Words := ⟨s.reg 5, s.reg 6, s.reg 7, s.reg 28⟩

def differenceLimbs (s : CPU) : Words := ⟨s.reg 14, s.reg 15, s.reg 16, s.reg 17⟩

theorem accumulator_wide (s : CPU) : wideValue (accumLimbs s) (s.reg 29) = pack (shiftedWords s) := by
  unfold wideValue accumLimbs Words.value shiftedWords accumulatorWords
  simp only [List.cons_append, List.nil_append, pack, Nat.mul_zero, Nat.add_zero, radix]
  ring

theorem modulus_packed (s : CPU) : (readLimbs s.mem (s.reg 13)).value = pack (constantsWords s) := by
  change (readLimbs s.mem (s.reg 13)).value = pack [
    s.mem.read64 (s.reg 13 + 0#64), s.mem.read64 (s.reg 13 + 8#64),
    s.mem.read64 (s.reg 13 + 16#64), s.mem.read64 (s.reg 13 + 24#64)]
  rw [BitVec.add_zero]
  simp only [readLimbs, Words.value, pack, Nat.mul_zero, Nat.add_zero]
  ring

set_option maxRecDepth 16000 in
set_option maxHeartbeats 11000000 in
theorem subtract_effect (s : CPU) :
    let diff := subLimbs (accumLimbs s) (readLimbs s.mem (s.reg 13))
    let out := execute subtract s
    differenceLimbs out = diff.1 ∧ out.reg 9 = flagWord diff.2 ∧
      accumLimbs out = accumLimbs s ∧ out.reg 29 = s.reg 29 ∧ out.reg 2 = s.reg 2 ∧
      out.reg 10 = s.reg 10 ∧ out.reg 1 = s.reg 1 ∧ out.mem = s.mem := by
  have zero : s.reg 0#5 = flagWord false := rfl
  simp (config := {decide := true}) [subtract, subtractLimb, load, clear, execute, scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.Width.load, accumLimbs, differenceLimbs, readLimbs, subLimbs, zero,
    -BitVec.toNat_sub, -BitVec.toNat_ofNat, -BitVec.toNat_or]
  simp only [single_borrow, sub_lo, borrow_after_sub, repeated_sub, true_and]

private theorem mask_choice (a b : Word) (keep : Bool) :
    a ^^^ ((b ^^^ a) &&& (flagWord keep + (-1 : Word))) = if keep then a else b := by
  cases keep
  · have mask : flagWord false + (-1 : Word) = BitVec.allOnes 64 := by decide +kernel
    rw [mask, BitVec.and_allOnes, BitVec.xor_comm b a, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
    rfl
  · have mask : flagWord true + (-1 : Word) = 0#64 := by decide +kernel
    rw [mask, BitVec.and_zero, BitVec.xor_zero]
    rfl

private theorem compare_high (high : Word) (borrow : Bool) :
    (if high.toNat < (flagWord borrow).toNat then 1#64 else 0#64) = flagWord (high == 0 && borrow) := by
  by_cases zero : high = 0
  · subst high
    cases borrow <;> decide
  · have nonzero : high.toNat ≠ 0 := by
      intro h
      exact zero (BitVec.eq_of_toNat_eq h)
    have le : (flagWord borrow).toNat ≤ 1 := by cases borrow <;> decide
    rw [if_neg (by omega), beq_eq_false_iff_ne.mpr zero]
    rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
theorem select_effect (s : CPU) (borrow : Bool) (flag : s.reg 9#5 = flagWord borrow) :
    let out := execute select s
    let keep := s.reg 29 == 0 && borrow
    accumLimbs out = (if keep then accumLimbs s else differenceLimbs s) ∧
      out.reg 2 = s.reg 2 ∧ out.reg 10 = s.reg 10 ∧ out.reg 1 = s.reg 1 ∧ out.mem = s.mem := by
  have check : (if (s.reg 29#5).toNat < (s.reg 9#5).toNat then 1#64 else 0#64) =
      flagWord (s.reg 29 == 0 && borrow) := by
    rw [flag]
    exact compare_high _ _
  simp (config := {decide := true}) only [select, pick, execute, scalar, Op.step, List.foldl_cons, List.foldl_nil,
    List.cons_append, List.nil_append,
    Crypto.Poly1305.RISCV64.scalar, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.reg_advance, Crypto.RISCV64.reg_put,
    Crypto.RISCV64.memory_advance, Crypto.RISCV64.memory_put, accumLimbs, differenceLimbs, check,
    Bool.false_eq_true, if_false, if_true, true_and, and_true]
  have exactCheck : (if (s.reg 29).toNat < (s.reg 9).toNat then (1 : Word) else 0) =
      flagWord (s.reg 29 == 0 && borrow) := check
  have exactMask (a b : Word) : a ^^^ ((b ^^^ a) &&& (flagWord (s.reg 29 == 0 && borrow) + (-1 : Word))) =
      if s.reg 29 == 0 && borrow then a else b := mask_choice a b _
  simp only [exactCheck, exactMask]
  cases h : (s.reg 29 == 0 && borrow) <;> rfl

theorem reduction_effect (s : CPU) :
    let out := execute (subtract ++ select) s
    accumLimbs out = reduceWide (accumLimbs s) (readLimbs s.mem (s.reg 13)) (s.reg 29) ∧
      out.reg 2 = s.reg 2 ∧ out.reg 10 = s.reg 10 ∧ out.reg 1 = s.reg 1 ∧ out.mem = s.mem := by
  simp only [execute, List.foldl_append]
  let difference := execute subtract s
  obtain ⟨diff, flag, same, high, stack, dest, link, mem⟩ := subtract_effect s
  obtain ⟨result, stack2, dest2, link2, mem2⟩ :=
    select_effect difference (subLimbs (accumLimbs s) (readLimbs s.mem (s.reg 13))).2 flag
  rw [same, high, diff] at result
  exact ⟨result, stack2.trans stack, dest2.trans dest, link2.trans link, mem2.trans mem⟩

end Crypto.P256.ModMul.RISCV64
