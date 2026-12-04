import Proofs.P256ModMul.RISCVProduct
import Proofs.P256ModMul.Montgomery

namespace Crypto.P256.ModMul.RISCV64

open Crypto.RISCV64 (CPU Reg Addr)
open Crypto.Poly1305 (Word mulWords addWord addWord_value addWord_add)
open Crypto.Poly1305.RISCV64 (Op execute carry_bit_right)
open Crypto.X25519.Add.RISCV64 (scalar flagValue)
open Crypto.Kzg.FrMul (pack pack_append pack_drop_low radix wordRadix multiplyAccumulate)
open Crypto.Kzg.FrMul.RISCV64 (machineProduct machineProduct_matches)

def factorAndClear : List Op := factor ++ [clear 19]

def shiftBody : List Op := extendCorrection ++ shiftLimb

def constantWord (s : CPU) (off : Addr) : Word := s.mem.read64 (s.reg 13 + off)

theorem factor_effect (s : CPU) :
    let after := execute factorAndClear s
    after.reg 8 = (mulWords (s.reg 5) (constantWord s 32)).1 ∧
      after.reg 19 = 0#64 ∧ after.mem = s.mem := by
  simp (config := {decide := true}) [factorAndClear, factor, clear, load, constantWord, execute, Op.step, scalar,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance, Crypto.RISCV64.memory_advance,
    Crypto.RISCV64.memory_put, Crypto.RISCV64.Width.load, mulWords]

private theorem carry_word (a b : Word) :
    (if (a + b).toNat < b.toNat then (1 : Word) else 0) = flagValue (Crypto.Poly1305.addWord a b false).2 :=
  carry_bit_right a b

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6500000 in
theorem correction_limb_effect (s : CPU) (dst : Reg) (off : Addr)
    (valid : dst ∈ ([5, 6, 7, 28] : List Reg)) :
    let out := execute (correctionLimb dst off) s
    let value := multiplyAccumulate (s.reg 8) (constantWord s off) (s.reg 19) (s.reg dst)
    out.reg dst = value.1 ∧ out.reg 19 = value.2 ∧ out.mem = s.mem := by
  rw [← machineProduct_matches]
  have low (a b : Word) : BitVec.ofNat 64 (a.toNat * b.toNat) = (mulWords a b).1 := rfl
  have high (a b : Word) : BitVec.ofNat 64 (a.toNat * b.toNat / 2 ^ 64) = (mulWords a b).2 := rfl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at valid
  rcases valid with rfl | rfl | rfl | rfl <;>
    simp (config := {decide := true}) only [correctionLimb, macCarry, load, constantWord, add, scalar, execute, List.cons_append, List.nil_append, List.foldl_cons,
      List.foldl_nil, Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step, Crypto.RISCV64.reg_advance, Crypto.RISCV64.reg_put,
      Crypto.RISCV64.memory_advance, Crypto.RISCV64.memory_put, Crypto.RISCV64.Width.load, low, high, machineProduct, addWord_add,
      carry_word, Bool.false_eq_true, if_false, if_true, true_and, and_true]

theorem factor_keeps (s : CPU) (r : Reg) (first : r ≠ 8#5) (second : r ≠ 19#5) :
    (execute factorAndClear s).reg r = s.reg r := by
  by_cases zero : r = 0#5
  · subst r
    exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
  · simp (config := {decide := true}) [factorAndClear, factor, clear, load, execute, Op.step, scalar,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
      Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance, first, second, zero]

set_option maxRecDepth 8192 in
theorem correction_limb_keeps (s : CPU) (dst r : Reg) (off : Addr)
    (untouched : r ∉ [dst, 9, 18, 19]) :
    (execute (correctionLimb dst off) s).reg r = s.reg r := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at untouched
  obtain ⟨dstReg, lo, hi, carry⟩ := untouched
  change r ≠ 9#5 at lo
  change r ≠ 18#5 at hi
  change r ≠ 19#5 at carry
  by_cases zero : r = 0#5
  · subst r
    exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
  · simp (config := {decide := true}) [correctionLimb, macCarry, load, add, scalar, execute,
      Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step, Crypto.RISCV64.reg_advance, Crypto.RISCV64.reg_put,
      dstReg, lo, hi, carry, zero]

theorem factor_value (s : CPU) :
    ((execute factorAndClear s).reg 8).toNat =
      correctionWord (constantWord s 32).toNat (pack (accumulatorWide s)) := by
  have factor := (factor_effect s).1
  have left : pack (accumulatorWide s) % wordRadix = (s.reg 5).toNat := by
    change ((s.reg 5).toNat + wordRadix * pack ((accumulatorWide s).drop 1)) % wordRadix = _
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (s.reg 5).isLt]
  rw [factor, correctionWord, left]
  rfl

def shiftedWords (s : CPU) : List Word := accumulatorWords s ++ [s.reg 29]

set_option maxRecDepth 8192 in
theorem shift_effect (s : CPU) :
    let out := execute shiftBody s
    let upper := addWord (s.reg 29) (s.reg 19) false
    shiftedWords out = [s.reg 6, s.reg 7, s.reg 28, upper.1, s.reg 30 + flagValue upper.2] ∧
      out.mem = s.mem := by
  have zero (x : Word) : (0 : Word) + x = x := BitVec.zero_add x
  have z := Crypto.RISCV64.reg_zero s
  simp (config := {decide := true}) only [shiftBody, extendCorrection, shiftLimb, execute, add, scalar, List.foldl_cons, List.foldl_nil,
    Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance, Crypto.RISCV64.memory_advance, Crypto.RISCV64.memory_put,
    shiftedWords, accumulatorWords, addWord_add, carry_word, z, zero, List.cons_append, List.nil_append,
    Bool.false_eq_true, if_false, if_true, true_and, and_true]

private theorem flag_nat (c : Bool) : (flagValue c).toNat = c.toNat := by cases c <;> decide

theorem shift_value (s : CPU) (fits : (s.reg 30).toNat < wordRadix - 1) :
    pack (shiftedWords (execute shiftBody s)) =
      (pack (accumulatorWide s) + radix * (s.reg 19).toNat) / wordRadix := by
  let upper := addWord (s.reg 29) (s.reg 19) false
  have rule := addWord_value (s.reg 29) (s.reg 19) false
  have bit (c : Bool) : c.toNat ≤ 1 := by cases c <;> decide
  have safe : (s.reg 30).toNat + (flagValue upper.2).toNat < 2 ^ 64 := by
    rw [flag_nat]
    exact (Nat.add_lt_add_of_lt_of_le fits (bit upper.2)).trans_eq (by decide : wordRadix - 1 + 1 = 2 ^ 64)
  have together : pack ((accumulatorWords s) ++ [upper.1, s.reg 30 + flagValue upper.2]) =
      pack (accumulatorWide s) + radix * (s.reg 19).toNat := by
    unfold accumulatorWide
    rw [pack_append, pack_append]
    have size : (accumulatorWords s).length = 4 := rfl
    rw [size]
    simp only [pack, Nat.mul_zero, Nat.add_zero, BitVec.toNat_add_of_lt safe, flag_nat]
    change upper.1.toNat + wordRadix * upper.2.toNat = (s.reg 29).toNat + (s.reg 19).toNat + 0 at rule
    norm_num [wordRadix, radix] at rule ⊢
    omega
  have body : shiftedWords (execute shiftBody s) =
      ((accumulatorWords s) ++ [upper.1, s.reg 30 + flagValue upper.2]).drop 1 := (shift_effect s).1
  rw [body, pack_drop_low, together]

theorem shift_keeps (s : CPU) (r : Reg) (outside : r ∉ [5, 6, 7, 28, 29, 30, 9]) :
    (execute shiftBody s).reg r = s.reg r := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at outside
  obtain ⟨a, b, c, d, e, f, g⟩ := outside
  change r ≠ 5#5 at a
  change r ≠ 6#5 at b
  change r ≠ 7#5 at c
  change r ≠ 28#5 at d
  change r ≠ 29#5 at e
  change r ≠ 30#5 at f
  change r ≠ 9#5 at g
  by_cases zero : r = 0#5
  · subst r
    exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
  · simp (config := {decide := true}) [shiftBody, extendCorrection, shiftLimb, add, scalar, execute, Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step, Crypto.RISCV64.reg_advance, Crypto.RISCV64.reg_put, a, b, c, d, e, f, g, zero]

end Crypto.P256.ModMul.RISCV64
