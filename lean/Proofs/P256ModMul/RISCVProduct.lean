import Proofs.P256ModMul.RISCVCode
import Proofs.KzgFrMul.RISCVProducts

namespace Crypto.P256.ModMul.RISCV64

open Crypto.RISCV64 (CPU Reg)
open Crypto.Poly1305 (Word addWord addWord_value addWord_add mulWords)
open Crypto.Poly1305.RISCV64 (Op execute carry_bit_right)
open Crypto.X25519.Add.RISCV64 (scalar flagValue)
open Crypto.Kzg.FrMul (pack pack_append radix wordRadix multiplyAccumulate multiplyLimbs
  multiplyLimbs_length multiplyLimbs_value)
open Crypto.Kzg.FrMul.RISCV64 (machineProduct machineProduct_matches)

private theorem carry_word (a b : Word) :
    (if (a + b).toNat < b.toNat then (1 : Word) else 0) = flagValue (addWord a b false).2 :=
  carry_bit_right a b

private theorem flag_nat (flag : Bool) : (flagValue flag).toNat = flag.toNat := by cases flag <;> decide

def productOutputs : List (Reg × Reg) := [(5, 14), (6, 15), (7, 16), (28, 17)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem product_limb_effect (s : CPU) (dst left : Reg) (valid : (dst, left) ∈ productOutputs) :
    let out := execute (productLimb dst left) s
    let expected := machineProduct (s.reg left) (s.reg 31) (s.reg 19) (s.reg dst)
    out.reg dst = expected.1 ∧ out.reg 19 = expected.2 ∧ out.mem = s.mem := by
  have low (a b : Word) : BitVec.ofNat 64 (a.toNat * b.toNat) = (mulWords a b).1 := rfl
  have high (a b : Word) : BitVec.ofNat 64 (a.toNat * b.toNat / 2 ^ 64) = (mulWords a b).2 := rfl
  simp only [productOutputs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at valid
  rcases valid with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp (config := {decide := true}) only [productLimb, macCarry, add, scalar, execute, List.cons_append, List.nil_append,
      List.foldl_cons, List.foldl_nil,
      Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step, Crypto.RISCV64.reg_advance, Crypto.RISCV64.reg_put,
      Crypto.RISCV64.memory_advance, Crypto.RISCV64.memory_put, low, high, machineProduct, addWord_add,
      carry_word, Bool.false_eq_true, if_false, if_true, true_and, and_true]

set_option maxRecDepth 8192 in
theorem product_limb_keeps (s : CPU) (dst left r : Reg)
    (untouched : r ∉ [dst, 9, 18, 19]) :
    (execute (productLimb dst left) s).reg r = s.reg r := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at untouched
  obtain ⟨dstReg, lo, hi, carry⟩ := untouched
  change r ≠ 9#5 at lo
  change r ≠ 18#5 at hi
  change r ≠ 19#5 at carry
  by_cases zero : r = 0#5
  · subst r
    exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
  · simp (config := {decide := true}) [productLimb, macCarry, add, scalar, execute, List.foldl_cons, List.foldl_nil,
      Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step, Crypto.RISCV64.reg_advance, Crypto.RISCV64.reg_put,
      dstReg, lo, hi, carry, zero]

private theorem execute_append (front back : List Op) (s : CPU) :
    execute (front ++ back) s = execute back (execute front s) := by
  simp only [execute, List.foldl_append]

def accumulatorWords (s : CPU) : List Word := [s.reg 5, s.reg 6, s.reg 7, s.reg 28]

def inputWords (s : CPU) : List Word := [s.reg 14, s.reg 15, s.reg 16, s.reg 17]

private theorem init_product (s : CPU) :
    let after := execute [clear 19] s
    after.reg 19 = 0#64 ∧ (∀ r : Reg, r ≠ 19#5 → after.reg r = s.reg r) ∧
      after.mem = s.mem := by
  refine ⟨?_, ?_, rfl⟩
  · simp (config := {decide := true}) [execute, clear, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.reg_advance,
      Crypto.RISCV64.reg_put]
    exact Crypto.RISCV64.reg_zero s
  · intro r keep
    simp (config := {decide := true}) [execute, clear, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.reg_advance,
      Crypto.RISCV64.reg_put, keep]
    intro h
    subst r
    exact (Crypto.RISCV64.reg_zero s).symm

private theorem accumulation_shape : product =
    ((([clear 19] ++ productLimb 5 14) ++ productLimb 6 15) ++ productLimb 7 16) ++
       productLimb 28 17 := by decide +kernel

private theorem product_limb_exact (s : CPU) (dst left : Reg) (valid : (dst, left) ∈ productOutputs) :
    let out := execute (productLimb dst left) s
    let expected := multiplyAccumulate (s.reg left) (s.reg 31) (s.reg 19) (s.reg dst)
    out.reg dst = expected.1 ∧ out.reg 19 = expected.2 ∧ out.mem = s.mem := by
  simpa only [machineProduct_matches] using product_limb_effect s dst left valid

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem accumulate_effect (s : CPU) :
    let out := execute product s
    let expected := multiplyLimbs (inputWords s) (accumulatorWords s) (s.reg 31) 0#64
    accumulatorWords out = expected.1 ∧ out.reg 19 = expected.2 ∧ out.mem = s.mem ∧
      ∀ r : Reg, r ∉ [5, 6, 7, 28, 9, 18, 19] → out.reg r = s.reg r := by
  let start := execute [clear 19] s
  let first := execute (productLimb 5 14) start
  let second := execute (productLimb 6 15) first
  let third := execute (productLimb 7 16) second
  let last := execute (productLimb 28 17) third
  obtain ⟨zero, keep0, mem0⟩ := init_product s
  obtain ⟨value1, carry1, mem1⟩ := product_limb_exact start 5 14 (by decide)
  obtain ⟨value2, carry2, mem2⟩ := product_limb_exact first 6 15 (by decide)
  obtain ⟨value3, carry3, mem3⟩ := product_limb_exact second 7 16 (by decide)
  obtain ⟨value4, carry4, mem4⟩ := product_limb_exact third 28 17 (by decide)
  have keep1 := product_limb_keeps start 5 14
  have keep2 := product_limb_keeps first 6 15
  have keep3 := product_limb_keeps second 7 16
  have keep4 := product_limb_keeps third 28 17
  have small (r : Reg) (outside : r ∉ [5, 6, 7, 28, 9, 18, 19]) : last.reg r = s.reg r := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at outside
    obtain ⟨r5, r6, r7, r28, r9, r18, r19⟩ := outside
    have notWritten (dst : Reg) (never : r ≠ dst) : r ∉ [dst, 9, 18, 19] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨never, r9, r18, r19⟩
    exact (keep4 r (notWritten 28 r28)).trans ((keep3 r (notWritten 7 r7)).trans
      ((keep2 r (notWritten 6 r6)).trans ((keep1 r (notWritten 5 r5)).trans (keep0 r r19))))
  have step1 : first.reg 5 = _ ∧ first.reg 19 = _ := And.intro value1 carry1
  have step2 : second.reg 6 = _ ∧ second.reg 19 = _ := And.intro value2 carry2
  have step3 : third.reg 7 = _ ∧ third.reg 19 = _ := And.intro value3 carry3
  have step4 : last.reg 28 = _ ∧ last.reg 19 = _ := And.intro value4 carry4
  have action : execute product s = last := by
    rw [accumulation_shape]
    simp only [execute_append, last, third, second, first, start]
  change accumulatorWords (execute product s) = _ ∧
    (execute product s).reg 19 = _ ∧ (execute product s).mem = _ ∧ _
  rw [action]
  let in1 := multiplyAccumulate (s.reg 14) (s.reg 31) 0#64 (s.reg 5)
  let in2 := multiplyAccumulate (s.reg 15) (s.reg 31) in1.2 (s.reg 6)
  let in3 := multiplyAccumulate (s.reg 16) (s.reg 31) in2.2 (s.reg 7)
  let in4 := multiplyAccumulate (s.reg 17) (s.reg 31) in3.2 (s.reg 28)
  have regs1 : first.reg 5 = in1.1 ∧ first.reg 19 = in1.2 := by
    have r14 : start.reg 14 = s.reg 14 := keep0 14 (by decide)
    have r31 : start.reg 31 = s.reg 31 := keep0 31 (by decide)
    have r5 : start.reg 5 = s.reg 5 := keep0 5 (by decide)
    have c : start.reg 19 = 0#64 := zero
    rw [r14, r31, r5, c] at step1
    exact step1
  have regs2 : second.reg 6 = in2.1 ∧ second.reg 19 = in2.2 := by
    have read (r : Reg) (h1 : r ∉ [5, 9, 18, 19]) (h0 : r ≠ 19#5) : first.reg r = s.reg r :=
      (keep1 r h1).trans (keep0 r h0)
    rw [read 15 (by decide) (by decide), read 31 (by decide) (by decide), read 6 (by decide) (by decide), regs1.2] at step2
    exact step2
  have regs3 : third.reg 7 = in3.1 ∧ third.reg 19 = in3.2 := by
    have read (r : Reg) (h2 : r ∉ [6, 9, 18, 19]) (h1 : r ∉ [5, 9, 18, 19]) (h0 : r ≠ 19#5) :
        second.reg r = s.reg r := (keep2 r h2).trans ((keep1 r h1).trans (keep0 r h0))
    rw [read 16 (by decide) (by decide) (by decide), read 31 (by decide) (by decide) (by decide),
      read 7 (by decide) (by decide) (by decide), regs2.2] at step3
    exact step3
  have regs4 : last.reg 28 = in4.1 ∧ last.reg 19 = in4.2 := by
    have read (r : Reg) (h3 : r ∉ [7, 9, 18, 19]) (h2 : r ∉ [6, 9, 18, 19])
        (h1 : r ∉ [5, 9, 18, 19]) (h0 : r ≠ 19#5) : third.reg r = s.reg r :=
      (keep3 r h3).trans ((keep2 r h2).trans ((keep1 r h1).trans (keep0 r h0)))
    rw [read 17 (by decide) (by decide) (by decide) (by decide), read 31 (by decide) (by decide) (by decide) (by decide),
      read 28 (by decide) (by decide) (by decide) (by decide), regs3.2] at step4
    exact step4
  refine ⟨?_, regs4.2, mem4.trans (mem3.trans (mem2.trans (mem1.trans mem0))), small⟩
  · change [last.reg 5, last.reg 6, last.reg 7, last.reg 28] = [in1.1, in2.1, in3.1, in4.1]
    rw [keep4 5 (by decide), keep4 6 (by decide), keep4 7 (by decide), keep3 5 (by decide), keep3 6 (by decide),
      keep2 5 (by decide), regs1.1, regs2.1, regs3.1, regs4.1]

def productPrefix : List Op := product ++ extendProduct

theorem upper_effect (s : CPU) :
    let after := execute extendProduct s
    let upper := addWord (s.reg 29) (s.reg 19) false
    after.reg 29 = upper.1 ∧ after.reg 30 = flagValue upper.2 ∧
      accumulatorWords after = accumulatorWords s ∧ after.mem = s.mem := by
  simp (config := {decide := true}) only [extendProduct, execute, add, scalar, List.foldl_cons,
    List.foldl_nil, Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance,
    Crypto.RISCV64.memory_advance, Crypto.RISCV64.memory_put, accumulatorWords, addWord_add,
    carry_word, Bool.false_eq_true, if_false, if_true, true_and, and_true]

def accumulatorWide (s : CPU) : List Word := accumulatorWords s ++ [s.reg 29, s.reg 30]

theorem product_value (s : CPU) :
    let ready := execute productPrefix s
    pack (accumulatorWide ready) = pack (inputWords s) * (s.reg 31).toNat +
      pack (accumulatorWords s ++ [s.reg 29]) := by
  let mid := execute product s
  let low := multiplyLimbs (inputWords s) (accumulatorWords s) (s.reg 31) 0#64
  let top := addWord (s.reg 29) low.2 false
  obtain ⟨words, carry, _, kept⟩ := accumulate_effect s
  obtain ⟨hi, bit, keptLow, _⟩ := upper_effect mid
  have r29 : mid.reg 29 = s.reg 29 := kept 29 (by decide)
  change mid.reg 19 = low.2 at carry
  rw [r29, carry] at hi bit
  have layout : accumulatorWide (execute productPrefix s) = low.1 ++ [top.1, flagValue top.2] := by
    rw [productPrefix, execute_append, accumulatorWide, hi, bit, keptLow, words]
  change pack (accumulatorWide (execute productPrefix s)) = _
  rw [layout, pack_append, pack_append]
  have lowCount : low.1.length = 4 := multiplyLimbs_length _ _ _ _ rfl
  have lowEquation := multiplyLimbs_value (inputWords s) (accumulatorWords s) (s.reg 31) 0#64 rfl
  have highEquation := addWord_value (s.reg 29) low.2 false
  have sourceCount : (accumulatorWords s).length = 4 := rfl
  rw [lowCount, sourceCount]
  simp only [pack, Nat.mul_zero, Nat.add_zero, flag_nat]
  change pack low.1 + radix * low.2.toNat = pack (inputWords s) * (s.reg 31).toNat +
    pack (accumulatorWords s) + 0 at lowEquation
  change top.1.toNat + wordRadix * top.2.toNat = (s.reg 29).toNat + low.2.toNat + 0 at highEquation
  norm_num [radix, wordRadix] at lowEquation highEquation ⊢
  omega

theorem product_keeps (s : CPU) (r : Reg) (outside : r ∉ [5, 6, 7, 28, 9, 18, 19, 29, 30]) :
    (execute productPrefix s).reg r = s.reg r := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at outside
  obtain ⟨a, b, c, d, low, high, carry, fifth, sixth⟩ := outside
  have first : r ∉ [5, 6, 7, 28, 9, 18, 19] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨a, b, c, d, low, high, carry⟩
  rw [productPrefix, execute_append]
  let mid := execute product s
  have rest : (execute extendProduct mid).reg r = mid.reg r := by
    change r ≠ 29#5 at fifth
    change r ≠ 30#5 at sixth
    by_cases zero : r = 0#5
    · subst r
      exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
    · simp (config := {decide := true}) [extendProduct, add, scalar, execute, Op.step,
        Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
        Crypto.RISCV64.Instruction.step, Crypto.RISCV64.reg_advance, Crypto.RISCV64.reg_put, fifth, sixth, zero]
  exact rest.trans ((accumulate_effect s).2.2.2 r first)

end Crypto.P256.ModMul.RISCV64
