import Proofs.KzgFrMul.RISCVCode
import Proofs.KzgFrMul.MultiplyAccumulate
import Proofs.X25519Add.RISCV64Carry

namespace Crypto.Kzg.FrMul.RISCV64

open Crypto.RISCV64 (CPU Reg)
open Crypto.Poly1305 (Word addWord addWord_value addWord_add mulWords mulWords_value packWords)
open Crypto.Poly1305.RISCV64 (Op execute carry_bit_right)
open Crypto.X25519.Add.RISCV64 (scalar flagValue)

def add (d a b : Reg) : Op := scalar (.add d a b) 2

def productLimb (dst left : Reg) : List Op :=
  [.mul false 20 left 31, .mul true 21 left 31, add dst dst 20,
    .sltu 20 dst 20, add dst dst 22, .sltu 22 dst 22, add 22 22 20, add 22 22 21]

set_option maxRecDepth 8192 in
theorem product_phase : (roundBody.take 35) =
    [scalar (.addi 22 0 0) 2] ++ productLimb 5 13 ++ productLimb 6 14 ++
      productLimb 7 15 ++ productLimb 28 16 ++ [add 9 9 22, .sltu 18 9 22] := by
  decide +kernel

def machineProduct (a b carry current : Word) : Word × Word :=
  let p := mulWords a b
  let first := addWord current p.1 false
  let second := addWord first.1 carry false
  (second.1, flagValue second.2 + flagValue first.2 + p.2)

private theorem flag_nat (flag : Bool) : (flagValue flag).toNat = flag.toNat := by cases flag <;> decide

private theorem flag_fit (flag : Bool) : flag.toNat ≤ 1 := by cases flag <;> decide

theorem machineProduct_value (a b carry current : Word) :
    let out := machineProduct a b carry current
    packWords out.1 out.2 = a.toNat * b.toNat + carry.toNat + current.toNat := by
  let p := mulWords a b
  let first := addWord current p.1 false
  let second := addWord first.1 carry false
  have firstEq := addWord_value current p.1 false
  have secondEq := addWord_value first.1 carry false
  have mulEq := mulWords_value a b
  change p.1.toNat + wordRadix * p.2.toNat = a.toNat * b.toNat at mulEq
  change first.1.toNat + wordRadix * first.2.toNat = current.toNat + p.1.toNat + 0 at firstEq
  change second.1.toNat + wordRadix * second.2.toNat = first.1.toNat + carry.toNat + 0 at secondEq
  have aBound : a.toNat ≤ wordRadix - 1 := Nat.le_pred_of_lt a.isLt
  have bBound : b.toNat ≤ wordRadix - 1 := Nat.le_pred_of_lt b.isLt
  have maxProduct := Nat.mul_le_mul aBound bBound
  have carryBound : carry.toNat < wordRadix := carry.isLt
  have currentBound : current.toNat < wordRadix := current.isLt
  have sumBound : first.2.toNat + second.2.toNat + p.2.toNat < wordRadix := by
    norm_num [wordRadix] at firstEq secondEq mulEq maxProduct carryBound currentBound ⊢
    omega
  have addFits : (flagValue second.2).toNat + (flagValue first.2).toNat < wordRadix := by
    rw [flag_nat, flag_nat]
    have h := flag_fit first.2
    have k := flag_fit second.2
    norm_num [wordRadix]
    omega
  have bothFit : (flagValue second.2 + flagValue first.2).toNat + p.2.toNat < wordRadix := by
    rw [BitVec.toNat_add_of_lt addFits, flag_nat, flag_nat]
    omega
  change second.1.toNat + wordRadix * (flagValue second.2 + flagValue first.2 + p.2).toNat = _
  rw [BitVec.toNat_add_of_lt bothFit, BitVec.toNat_add_of_lt addFits, flag_nat, flag_nat]
  rw [Nat.mul_add, Nat.mul_add]
  omega

private theorem read_fields (a b c d : Word) (same : packWords a b = packWords c d) :
    a = c ∧ b = d := by
  change a.toNat + wordRadix * b.toNat = c.toNat + wordRadix * d.toNat at same
  have ha : a.toNat < wordRadix := a.isLt
  have hc : c.toNat < wordRadix := c.isLt
  refine ⟨BitVec.eq_of_toNat_eq ?_, BitVec.eq_of_toNat_eq ?_⟩ <;>
    norm_num [wordRadix] at same ha hc <;> omega

theorem machineProduct_matches (a b carry current : Word) :
    machineProduct a b carry current = multiplyAccumulate a b carry current := by
  have value := (machineProduct_value a b carry current).trans
    (multiplyAccumulate_value a b carry current).symm
  rcases read_fields _ _ _ _ value with ⟨h, k⟩
  exact Prod.ext h k

def productOutputs : List (Reg × Reg) := [(5, 13), (6, 14), (7, 15), (28, 16)]

private theorem carry_word (a b : Word) :
    (if (a + b).toNat < b.toNat then (1 : Word) else 0) = flagValue (addWord a b false).2 :=
  carry_bit_right a b

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem product_limb_effect (s : CPU) (dst left : Reg) (valid : (dst, left) ∈ productOutputs) :
    let out := execute (productLimb dst left) s
    let expected := machineProduct (s.reg left) (s.reg 31) (s.reg 22) (s.reg dst)
    out.reg dst = expected.1 ∧ out.reg 22 = expected.2 ∧ out.mem = s.mem := by
  have low (a b : Word) : BitVec.ofNat 64 (a.toNat * b.toNat) = (mulWords a b).1 := rfl
  have high (a b : Word) : BitVec.ofNat 64 (a.toNat * b.toNat / 2 ^ 64) = (mulWords a b).2 := rfl
  simp only [productOutputs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at valid
  rcases valid with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp (config := {decide := true}) only [productLimb, add, scalar, execute, List.foldl_cons, List.foldl_nil,
      Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step, Crypto.RISCV64.reg_advance, Crypto.RISCV64.reg_put,
      Crypto.RISCV64.memory_advance, Crypto.RISCV64.memory_put, low, high, machineProduct, addWord_add,
      carry_word, Bool.false_eq_true, if_false, if_true, true_and, and_true]

set_option maxRecDepth 8192 in
theorem product_limb_keeps (s : CPU) (dst left r : Reg)
    (untouched : r ∉ [dst, 20, 21, 22]) :
    (execute (productLimb dst left) s).reg r = s.reg r := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at untouched
  obtain ⟨dstReg, lo, hi, carry⟩ := untouched
  change r ≠ 20#5 at lo
  change r ≠ 21#5 at hi
  change r ≠ 22#5 at carry
  by_cases zero : r = 0#5
  · subst r
    exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
  · simp (config := {decide := true}) [productLimb, add, scalar, execute, List.foldl_cons, List.foldl_nil,
      Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step, Crypto.RISCV64.reg_advance, Crypto.RISCV64.reg_put,
      dstReg, lo, hi, carry, zero]

private theorem execute_append (front back : List Op) (s : CPU) :
    execute (front ++ back) s = execute back (execute front s) := by
  simp only [execute, List.foldl_append]

def productAccumulation : List Op := (roundBody.take 35).dropLast.dropLast

def accumulatorWords (s : CPU) : List Word := [s.reg 5, s.reg 6, s.reg 7, s.reg 28]

def inputWords (s : CPU) : List Word := [s.reg 13, s.reg 14, s.reg 15, s.reg 16]

private theorem init_product (s : CPU) :
    let after := execute [scalar (.addi 22 0 0) 2] s
    after.reg 22 = 0#64 ∧ (∀ r : Reg, r ≠ 22#5 → after.reg r = s.reg r) ∧
      after.mem = s.mem := by
  refine ⟨?_, ?_, rfl⟩
  · simp (config := {decide := true}) [execute, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.reg_advance,
      Crypto.RISCV64.reg_put]
    exact Crypto.RISCV64.reg_zero s
  · intro r keep
    simp (config := {decide := true}) [execute, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.reg_advance,
      Crypto.RISCV64.reg_put, keep]
    intro h
    subst r
    exact (Crypto.RISCV64.reg_zero s).symm

private theorem accumulation_shape : productAccumulation =
    ((([scalar (.addi 22 0 0) 2] ++ productLimb 5 13) ++ productLimb 6 14) ++ productLimb 7 15) ++
       productLimb 28 16 := by decide +kernel

private theorem product_limb_exact (s : CPU) (dst left : Reg) (valid : (dst, left) ∈ productOutputs) :
    let out := execute (productLimb dst left) s
    let expected := multiplyAccumulate (s.reg left) (s.reg 31) (s.reg 22) (s.reg dst)
    out.reg dst = expected.1 ∧ out.reg 22 = expected.2 ∧ out.mem = s.mem := by
  simpa only [machineProduct_matches] using product_limb_effect s dst left valid

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem accumulate_effect (s : CPU) :
    let out := execute productAccumulation s
    let expected := multiplyLimbs (inputWords s) (accumulatorWords s) (s.reg 31) 0#64
    accumulatorWords out = expected.1 ∧ out.reg 22 = expected.2 ∧ out.mem = s.mem ∧
      ∀ r : Reg, r ∉ [5, 6, 7, 28, 20, 21, 22] → out.reg r = s.reg r := by
  let start := execute [scalar (.addi 22 0 0) 2] s
  let first := execute (productLimb 5 13) start
  let second := execute (productLimb 6 14) first
  let third := execute (productLimb 7 15) second
  let last := execute (productLimb 28 16) third
  obtain ⟨zero, keep0, mem0⟩ := init_product s
  obtain ⟨value1, carry1, mem1⟩ := product_limb_exact start 5 13 (by decide)
  obtain ⟨value2, carry2, mem2⟩ := product_limb_exact first 6 14 (by decide)
  obtain ⟨value3, carry3, mem3⟩ := product_limb_exact second 7 15 (by decide)
  obtain ⟨value4, carry4, mem4⟩ := product_limb_exact third 28 16 (by decide)
  have keep1 := product_limb_keeps start 5 13
  have keep2 := product_limb_keeps first 6 14
  have keep3 := product_limb_keeps second 7 15
  have keep4 := product_limb_keeps third 28 16
  have small (r : Reg) (outside : r ∉ [5, 6, 7, 28, 20, 21, 22]) : last.reg r = s.reg r := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at outside
    obtain ⟨r5, r6, r7, r28, r20, r21, r22⟩ := outside
    have notWritten (dst : Reg) (never : r ≠ dst) : r ∉ [dst, 20, 21, 22] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨never, r20, r21, r22⟩
    exact (keep4 r (notWritten 28 r28)).trans ((keep3 r (notWritten 7 r7)).trans
      ((keep2 r (notWritten 6 r6)).trans ((keep1 r (notWritten 5 r5)).trans (keep0 r r22))))
  have step1 : first.reg 5 = _ ∧ first.reg 22 = _ := And.intro value1 carry1
  have step2 : second.reg 6 = _ ∧ second.reg 22 = _ := And.intro value2 carry2
  have step3 : third.reg 7 = _ ∧ third.reg 22 = _ := And.intro value3 carry3
  have step4 : last.reg 28 = _ ∧ last.reg 22 = _ := And.intro value4 carry4
  have action : execute productAccumulation s = last := by
    rw [accumulation_shape]
    simp only [execute_append, last, third, second, first, start]
  change accumulatorWords (execute productAccumulation s) = _ ∧
    (execute productAccumulation s).reg 22 = _ ∧ (execute productAccumulation s).mem = _ ∧ _
  rw [action]
  let in1 := multiplyAccumulate (s.reg 13) (s.reg 31) 0#64 (s.reg 5)
  let in2 := multiplyAccumulate (s.reg 14) (s.reg 31) in1.2 (s.reg 6)
  let in3 := multiplyAccumulate (s.reg 15) (s.reg 31) in2.2 (s.reg 7)
  let in4 := multiplyAccumulate (s.reg 16) (s.reg 31) in3.2 (s.reg 28)
  have regs1 : first.reg 5 = in1.1 ∧ first.reg 22 = in1.2 := by
    have r13 : start.reg 13 = s.reg 13 := keep0 13 (by decide)
    have r31 : start.reg 31 = s.reg 31 := keep0 31 (by decide)
    have r5 : start.reg 5 = s.reg 5 := keep0 5 (by decide)
    have c : start.reg 22 = 0#64 := zero
    rw [r13, r31, r5, c] at step1
    exact step1
  have regs2 : second.reg 6 = in2.1 ∧ second.reg 22 = in2.2 := by
    have read (r : Reg) (h1 : r ∉ [5, 20, 21, 22]) (h0 : r ≠ 22#5) : first.reg r = s.reg r :=
      (keep1 r h1).trans (keep0 r h0)
    rw [read 14 (by decide) (by decide), read 31 (by decide) (by decide), read 6 (by decide) (by decide), regs1.2] at step2
    exact step2
  have regs3 : third.reg 7 = in3.1 ∧ third.reg 22 = in3.2 := by
    have read (r : Reg) (h2 : r ∉ [6, 20, 21, 22]) (h1 : r ∉ [5, 20, 21, 22]) (h0 : r ≠ 22#5) :
        second.reg r = s.reg r := (keep2 r h2).trans ((keep1 r h1).trans (keep0 r h0))
    rw [read 15 (by decide) (by decide) (by decide), read 31 (by decide) (by decide) (by decide),
      read 7 (by decide) (by decide) (by decide), regs2.2] at step3
    exact step3
  have regs4 : last.reg 28 = in4.1 ∧ last.reg 22 = in4.2 := by
    have read (r : Reg) (h3 : r ∉ [7, 20, 21, 22]) (h2 : r ∉ [6, 20, 21, 22])
        (h1 : r ∉ [5, 20, 21, 22]) (h0 : r ≠ 22#5) : third.reg r = s.reg r :=
      (keep3 r h3).trans ((keep2 r h2).trans ((keep1 r h1).trans (keep0 r h0)))
    rw [read 16 (by decide) (by decide) (by decide) (by decide), read 31 (by decide) (by decide) (by decide) (by decide),
      read 28 (by decide) (by decide) (by decide) (by decide), regs3.2] at step4
    exact step4
  refine ⟨?_, regs4.2, mem4.trans (mem3.trans (mem2.trans (mem1.trans mem0))), small⟩
  · change [last.reg 5, last.reg 6, last.reg 7, last.reg 28] = [in1.1, in2.1, in3.1, in4.1]
    rw [keep4 5 (by decide), keep4 6 (by decide), keep4 7 (by decide), keep3 5 (by decide), keep3 6 (by decide),
      keep2 5 (by decide), regs1.1, regs2.1, regs3.1, regs4.1]

def productPrefix : List Op := roundBody.take 35

def upperProduct : List Op := [add 9 9 22, .sltu 18 9 22]

private theorem product_shape : productPrefix = productAccumulation ++ upperProduct := by decide +kernel

theorem upper_effect (s : CPU) :
    let after := execute upperProduct s
    let upper := addWord (s.reg 9) (s.reg 22) false
    after.reg 9 = upper.1 ∧ after.reg 18 = flagValue upper.2 ∧
      accumulatorWords after = accumulatorWords s ∧ after.mem = s.mem := by
  simp (config := {decide := true}) only [upperProduct, execute, add, scalar, List.foldl_cons,
    List.foldl_nil, Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance,
    Crypto.RISCV64.memory_advance, Crypto.RISCV64.memory_put, accumulatorWords, addWord_add,
    carry_word, Bool.false_eq_true, if_false, if_true, true_and, and_true]

def accumulatorWide (s : CPU) : List Word := accumulatorWords s ++ [s.reg 9, s.reg 18]

theorem product_value (s : CPU) :
    let ready := execute productPrefix s
    pack (accumulatorWide ready) = pack (inputWords s) * (s.reg 31).toNat +
      pack (accumulatorWords s ++ [s.reg 9]) := by
  let mid := execute productAccumulation s
  let low := multiplyLimbs (inputWords s) (accumulatorWords s) (s.reg 31) 0#64
  let top := addWord (s.reg 9) low.2 false
  obtain ⟨words, carry, _, kept⟩ := accumulate_effect s
  obtain ⟨hi, bit, keptLow, _⟩ := upper_effect mid
  have r9 : mid.reg 9 = s.reg 9 := kept 9 (by decide)
  change mid.reg 22 = low.2 at carry
  rw [r9, carry] at hi bit
  have layout : accumulatorWide (execute productPrefix s) = low.1 ++ [top.1, flagValue top.2] := by
    rw [product_shape, execute_append, accumulatorWide, hi, bit, keptLow, words]
  change pack (accumulatorWide (execute productPrefix s)) = _
  rw [layout, pack_append, pack_append]
  have lowCount : low.1.length = 4 := multiplyLimbs_length _ _ _ _ rfl
  have lowEquation := multiplyLimbs_value (inputWords s) (accumulatorWords s) (s.reg 31) 0#64 rfl
  have highEquation := addWord_value (s.reg 9) low.2 false
  have sourceCount : (accumulatorWords s).length = 4 := rfl
  rw [lowCount, sourceCount]
  simp only [pack, Nat.mul_zero, Nat.add_zero, flag_nat]
  change pack low.1 + radix * low.2.toNat = pack (inputWords s) * (s.reg 31).toNat +
    pack (accumulatorWords s) + 0 at lowEquation
  change top.1.toNat + wordRadix * top.2.toNat = (s.reg 9).toNat + low.2.toNat + 0 at highEquation
  norm_num [radix, wordRadix] at lowEquation highEquation ⊢
  omega

theorem product_keeps (s : CPU) (r : Reg) (outside : r ∉ [5, 6, 7, 28, 20, 21, 22, 9, 18]) :
    (execute productPrefix s).reg r = s.reg r := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at outside
  obtain ⟨a, b, c, d, low, high, carry, fifth, sixth⟩ := outside
  have first : r ∉ [5, 6, 7, 28, 20, 21, 22] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨a, b, c, d, low, high, carry⟩
  rw [product_shape, execute_append]
  let mid := execute productAccumulation s
  have rest : (execute upperProduct mid).reg r = mid.reg r := by
    change r ≠ 9#5 at fifth
    change r ≠ 18#5 at sixth
    by_cases zero : r = 0#5
    · subst r
      exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
    · simp (config := {decide := true}) [upperProduct, add, scalar, execute, Op.step,
        Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
        Crypto.RISCV64.Instruction.step, Crypto.RISCV64.reg_advance, Crypto.RISCV64.reg_put, fifth, sixth, zero]
  exact rest.trans ((accumulate_effect s).2.2.2 r first)

end Crypto.Kzg.FrMul.RISCV64
