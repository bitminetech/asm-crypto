import Proofs.BlsFpMul.RISCVProduct

namespace Crypto.BlsFpMul.RISCV64

open Crypto.RISCV64 (CPU Reg Addr)
open Crypto.Poly1305 (Word mulWords addWord addWord_value addWord_add)
open Crypto.Poly1305.RISCV64 (Op execute carry_bit_right)
open Crypto.X25519.Add.RISCV64 (scalar flagValue)

open Crypto.Kzg.FrMul (pack pack_append pack_drop_low multiplyAccumulate)
open Crypto.Kzg.FrMul.RISCV64 (machineProduct machineProduct_matches)

def factorBody : List Op := [scalar (.load .double 19 23 48) 4, .mul false 19 5 19, scalar (.addi 22 0 0) 2]

def shiftBody : List Op := [scalar (.add 9 9 22) 2, .sltu 20 9 22, scalar (.add 18 18 20) 2,
  scalar (.add 5 0 6) 2, scalar (.add 6 0 7) 2, scalar (.add 7 0 28) 2,
  scalar (.add 28 0 29) 2, scalar (.add 29 0 30) 2,
  scalar (.add 30 0 9) 2, scalar (.add 9 0 18) 2]

def constantWord (s : CPU) (off : Addr) : Word := s.mem.read64 (s.reg 23 + off)

theorem factor_effect (s : CPU) :
    let after := execute factorBody s
    after.reg 19 = (mulWords (s.reg 5) (constantWord s 48)).1 ∧
      after.reg 22 = 0#64 ∧ after.mem = s.mem := by
  simp (config := {decide := true}) [factorBody, constantWord, execute, Op.step, scalar,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance, Crypto.RISCV64.memory_advance,
    Crypto.RISCV64.memory_put, Crypto.RISCV64.Width.load, mulWords]

private theorem carry_word (a b : Word) :
    (if (a + b).toNat < b.toNat then (1 : Word) else 0) = flagValue (Crypto.Poly1305.addWord a b false).2 :=
  carry_bit_right a b

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6500000 in
private theorem correction_limb_effect_raw (s : CPU) (dst : Reg) (off : Addr)
    (valid : dst ∈ ([5, 6, 7, 28, 29, 30] : List Reg)) :
    let out := execute (corrigend dst off) s
    let value := multiplyAccumulate (s.reg 19) (constantWord s off) (s.reg 22) (s.reg dst)
    out.reg dst = value.1 ∧ out.reg 22 = value.2 ∧ out.mem = s.mem := by
  rw [← machineProduct_matches]
  have low (a b : Word) : BitVec.ofNat 64 (a.toNat * b.toNat) = (mulWords a b).1 := rfl
  have high (a b : Word) : BitVec.ofNat 64 (a.toNat * b.toNat / 2 ^ 64) = (mulWords a b).2 := rfl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at valid
  rcases valid with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp (config := {decide := true}) only [corrigend, accumulateTail, constantWord, scalar, execute, List.cons_append, List.nil_append, List.foldl_cons,
      List.foldl_nil, Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step, Crypto.RISCV64.reg_advance, Crypto.RISCV64.reg_put,
      Crypto.RISCV64.memory_advance, Crypto.RISCV64.memory_put, Crypto.RISCV64.Width.load, low, high, machineProduct, addWord_add,
      carry_word, Bool.false_eq_true, if_false, if_true, true_and, and_true]

theorem correction_limb_effect (s : CPU) (dst : Reg) (off : Addr)
    (valid : dst ∈ ([5, 6, 7, 28, 29, 30] : List Reg)) :
    let out := execute (corrigend dst off) s
    let value := multiplyAccumulate (constantWord s off) (s.reg 19) (s.reg 22) (s.reg dst)
    out.reg dst = value.1 ∧ out.reg 22 = value.2 ∧ out.mem = s.mem := by
  have comm (a b carry cur : Word) : multiplyAccumulate a b carry cur =
      multiplyAccumulate b a carry cur := by
    unfold multiplyAccumulate
    simp [mulWords, Nat.mul_comm]
  rw [comm]
  exact correction_limb_effect_raw s dst off valid

theorem factor_keeps (s : CPU) (r : Reg) (first : r ≠ 19#5) (second : r ≠ 22#5) :
    (execute factorBody s).reg r = s.reg r := by
  by_cases zero : r = 0#5
  · subst r
    exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
  · simp (config := {decide := true}) [factorBody, execute, Op.step, scalar,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
      Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance, first, second, zero]

set_option maxRecDepth 8192 in
theorem correction_limb_keeps (s : CPU) (dst r : Reg) (off : Addr)
    (untouched : r ∉ [dst, 20, 21, 22]) :
    (execute (corrigend dst off) s).reg r = s.reg r := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at untouched
  obtain ⟨dstReg, lo, hi, carry⟩ := untouched
  change r ≠ 20#5 at lo
  change r ≠ 21#5 at hi
  change r ≠ 22#5 at carry
  by_cases zero : r = 0#5
  · subst r
    exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
  · simp (config := {decide := true}) [corrigend, accumulateTail, scalar, execute,
      Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step, Crypto.RISCV64.reg_advance, Crypto.RISCV64.reg_put,
      dstReg, lo, hi, carry, zero]

theorem factor_value (s : CPU) (inverse : constantWord s 48 = BitVec.ofNat 64 negInverse) :
    ((execute factorBody s).reg 19).toNat = correctionWord (pack (accumulatorWide s)) := by
  have factor := (factor_effect s).1
  have left : pack (accumulatorWide s) % wordRadix = (s.reg 5).toNat := by
    change ((s.reg 5).toNat + wordRadix * pack ((accumulatorWide s).drop 1)) % wordRadix = _
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (s.reg 5).isLt]
  have right : negInverse < 2 ^ 64 := by decide +kernel
  rw [factor, inverse, correctionWord, left]
  simp only [mulWords, BitVec.toNat_ofNat, Nat.mod_eq_of_lt right]

def shiftedWords (s : CPU) : List Word := accumulatorWords s ++ [s.reg 9]

set_option maxRecDepth 8192 in
theorem shift_effect (s : CPU) :
    let out := execute shiftBody s
    let upper := addWord (s.reg 9) (s.reg 22) false
    shiftedWords out = [s.reg 6, s.reg 7, s.reg 28, s.reg 29, s.reg 30, upper.1, s.reg 18 + flagValue upper.2] ∧
      out.mem = s.mem := by
  have zero (x : Word) : (0 : Word) + x = x := BitVec.zero_add x
  have z := Crypto.RISCV64.reg_zero s
  simp (config := {decide := true}) only [shiftBody, execute, scalar, List.cons_append, List.nil_append, List.foldl_cons, List.foldl_nil,
    Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance, Crypto.RISCV64.memory_advance, Crypto.RISCV64.memory_put,
    shiftedWords, accumulatorWords, addWord_add, carry_word, z, zero, List.cons_append, List.nil_append,
    Bool.false_eq_true, if_false, if_true, true_and, and_true]

private theorem flag_nat (c : Bool) : (flagValue c).toNat = c.toNat := by cases c <;> decide

theorem shift_value (s : CPU) (fits : (s.reg 18).toNat < wordRadix - 1) :
    pack (shiftedWords (execute shiftBody s)) =
      (pack (accumulatorWide s) + radix * (s.reg 22).toNat) / wordRadix := by
  let upper := addWord (s.reg 9) (s.reg 22) false
  have rule := addWord_value (s.reg 9) (s.reg 22) false
  have bit (c : Bool) : c.toNat ≤ 1 := by cases c <;> decide
  have safe : (s.reg 18).toNat + (flagValue upper.2).toNat < 2 ^ 64 := by
    rw [flag_nat]
    exact (Nat.add_lt_add_of_lt_of_le fits (bit upper.2)).trans_eq (by decide : wordRadix - 1 + 1 = 2 ^ 64)
  have together : pack ((accumulatorWords s) ++ [upper.1, s.reg 18 + flagValue upper.2]) =
      pack (accumulatorWide s) + radix * (s.reg 22).toNat := by
    unfold accumulatorWide
    rw [pack_append, pack_append]
    have size : (accumulatorWords s).length = 6 := rfl
    rw [size]
    simp only [pack, Nat.mul_zero, Nat.add_zero, BitVec.toNat_add_of_lt safe, flag_nat]
    change upper.1.toNat + wordRadix * upper.2.toNat = (s.reg 9).toNat + (s.reg 22).toNat + 0 at rule
    norm_num [wordRadix, radix] at rule ⊢
    omega
  have body : shiftedWords (execute shiftBody s) =
      ((accumulatorWords s) ++ [upper.1, s.reg 18 + flagValue upper.2]).drop 1 := (shift_effect s).1
  rw [body, pack_drop_low, together]

theorem shift_keeps (s : CPU) (r : Reg) (outside : r ∉ [5, 6, 7, 28, 29, 30, 9, 18, 20]) :
    (execute shiftBody s).reg r = s.reg r := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at outside
  obtain ⟨a, b, c, d, x, y, e, f, g⟩ := outside
  change r ≠ 5#5 at a
  change r ≠ 6#5 at b
  change r ≠ 7#5 at c
  change r ≠ 28#5 at d
  change r ≠ 29#5 at x
  change r ≠ 30#5 at y
  change r ≠ 9#5 at e
  change r ≠ 18#5 at f
  change r ≠ 20#5 at g
  by_cases zero : r = 0#5
  · subst r
    exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
  · simp (config := {decide := true}) [shiftBody, scalar, execute, Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step, Crypto.RISCV64.reg_advance, Crypto.RISCV64.reg_put, a, b, c, d, x, y, e, f, g, zero]

end Crypto.BlsFpMul.RISCV64
