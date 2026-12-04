import Proofs.BlsFpMul.RISCVProductLimb
import Proofs.BlsFpMul.Words

namespace Crypto.BlsFpMul.RISCV64

open Crypto.RISCV64 (CPU Reg)
open Crypto.Poly1305 (Word addWord addWord_add)
open Crypto.Poly1305.RISCV64 (Op execute carry_bit_right)
open Crypto.X25519.Add.RISCV64 (scalar flagValue)
open Crypto.Kzg.FrMul (pack multiplyLimbs multiplyAccumulate)
open Crypto.Kzg.FrMul.RISCV64 (machineProduct_matches)

def accumulatorWords (s : CPU) : List Word := [s.reg 5, s.reg 6, s.reg 7, s.reg 28, s.reg 29, s.reg 30]
def inputWords (s : CPU) : List Word := [s.reg 13, s.reg 14, s.reg 15, s.reg 16, s.reg 17, s.reg 8]

private def resetCarry : List Op := [scalar (.addi 22 0 0) 2]
theorem execute_append (front back : List Op) (s : CPU) :
    execute (front ++ back) s = execute back (execute front s) := by
  simp only [execute, List.foldl_append]

theorem init_product (s : CPU) :
    let after := execute resetCarry s
    after.reg 22 = 0#64 ∧ (∀ r : Reg, r ≠ 22#5 → after.reg r = s.reg r) ∧
      after.mem = s.mem := by
  refine ⟨?_, ?_, rfl⟩
  · simp (config := {decide := true}) [resetCarry, execute, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.reg_advance,
      Crypto.RISCV64.reg_put]
    exact Crypto.RISCV64.reg_zero s
  · intro r keep
    simp (config := {decide := true}) [resetCarry, execute, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.reg_advance,
      Crypto.RISCV64.reg_put, keep]
    intro h
    subst r
    exact (Crypto.RISCV64.reg_zero s).symm

def productAccumulation : List Op := ((((((resetCarry ++ mac 5 13) ++ mac 6 14) ++ mac 7 15) ++ mac 28 16) ++ mac 29 17) ++ mac 30 8)

def upperProduct : List Op := [scalar (.add 9 9 22) 2, .sltu 18 9 22]

theorem product_shape : product = productAccumulation ++ upperProduct := by decide +kernel

private theorem product_limb_exact (s : CPU) (dst left : Reg) (valid : (dst, left) ∈ productOutputs) :
    let out := execute (mac dst left) s
    let expected := multiplyAccumulate (s.reg left) (s.reg 31) (s.reg 22) (s.reg dst)
    out.reg dst = expected.1 ∧ out.reg 22 = expected.2 ∧ out.mem = s.mem := by
  simpa only [machineProduct_matches] using product_limb_effect s dst left valid


set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem accumulate_effect (s : CPU) :
    let out := execute productAccumulation s
    let expected := multiplyLimbs (inputWords s) (accumulatorWords s) (s.reg 31) 0#64
    accumulatorWords out = expected.1 ∧ out.reg 22 = expected.2 ∧ out.mem = s.mem ∧
      ∀ r : Reg, r ∉ [5, 6, 7, 28, 29, 30, 20, 21, 22] → out.reg r = s.reg r := by
  let st0 := execute resetCarry s
  obtain ⟨zero, keep0, mem0⟩ := init_product s
  have c0 : st0.reg 22 = 0#64 := zero
  let st1 := execute (mac 5 13) st0
  obtain ⟨value1, carry1, mem1⟩ := product_limb_exact st0 5 13 (by decide)
  have keep1 := product_limb_keeps st0 5 13
  let out1 := multiplyAccumulate (s.reg 13) (s.reg 31) 0#64 (s.reg 5)
  have read1_13 : st0.reg 13 = s.reg 13 := keep0 13 (by decide)
  have read1_31 : st0.reg 31 = s.reg 31 := keep0 31 (by decide)
  have read1_5 : st0.reg 5 = s.reg 5 := keep0 5 (by decide)
  have exact1 : st1.reg 5 = out1.1 ∧ st1.reg 22 = out1.2 := by
    have v : st1.reg 5 = _ ∧ st1.reg 22 = _ := And.intro value1 carry1
    rw [read1_13, read1_31, read1_5, c0] at v
    exact v
  let st2 := execute (mac 6 14) st1
  obtain ⟨value2, carry2, mem2⟩ := product_limb_exact st1 6 14 (by decide)
  have keep2 := product_limb_keeps st1 6 14
  let out2 := multiplyAccumulate (s.reg 14) (s.reg 31) out1.2 (s.reg 6)
  have read2_14 : st1.reg 14 = s.reg 14 := (keep1 14 (by decide)).trans (keep0 14 (by decide))
  have read2_31 : st1.reg 31 = s.reg 31 := (keep1 31 (by decide)).trans (keep0 31 (by decide))
  have read2_6 : st1.reg 6 = s.reg 6 := (keep1 6 (by decide)).trans (keep0 6 (by decide))
  have exact2 : st2.reg 6 = out2.1 ∧ st2.reg 22 = out2.2 := by
    have v : st2.reg 6 = _ ∧ st2.reg 22 = _ := And.intro value2 carry2
    rw [read2_14, read2_31, read2_6, exact1.2] at v
    exact v
  let st3 := execute (mac 7 15) st2
  obtain ⟨value3, carry3, mem3⟩ := product_limb_exact st2 7 15 (by decide)
  have keep3 := product_limb_keeps st2 7 15
  let out3 := multiplyAccumulate (s.reg 15) (s.reg 31) out2.2 (s.reg 7)
  have read3_15 : st2.reg 15 = s.reg 15 := (keep2 15 (by decide)).trans ((keep1 15 (by decide)).trans (keep0 15 (by decide)))
  have read3_31 : st2.reg 31 = s.reg 31 := (keep2 31 (by decide)).trans ((keep1 31 (by decide)).trans (keep0 31 (by decide)))
  have read3_7 : st2.reg 7 = s.reg 7 := (keep2 7 (by decide)).trans ((keep1 7 (by decide)).trans (keep0 7 (by decide)))
  have exact3 : st3.reg 7 = out3.1 ∧ st3.reg 22 = out3.2 := by
    have v : st3.reg 7 = _ ∧ st3.reg 22 = _ := And.intro value3 carry3
    rw [read3_15, read3_31, read3_7, exact2.2] at v
    exact v
  let st4 := execute (mac 28 16) st3
  obtain ⟨value4, carry4, mem4⟩ := product_limb_exact st3 28 16 (by decide)
  have keep4 := product_limb_keeps st3 28 16
  let out4 := multiplyAccumulate (s.reg 16) (s.reg 31) out3.2 (s.reg 28)
  have read4_16 : st3.reg 16 = s.reg 16 := (keep3 16 (by decide)).trans ((keep2 16 (by decide)).trans ((keep1 16 (by decide)).trans (keep0 16 (by decide))))
  have read4_31 : st3.reg 31 = s.reg 31 := (keep3 31 (by decide)).trans ((keep2 31 (by decide)).trans ((keep1 31 (by decide)).trans (keep0 31 (by decide))))
  have read4_28 : st3.reg 28 = s.reg 28 := (keep3 28 (by decide)).trans ((keep2 28 (by decide)).trans ((keep1 28 (by decide)).trans (keep0 28 (by decide))))
  have exact4 : st4.reg 28 = out4.1 ∧ st4.reg 22 = out4.2 := by
    have v : st4.reg 28 = _ ∧ st4.reg 22 = _ := And.intro value4 carry4
    rw [read4_16, read4_31, read4_28, exact3.2] at v
    exact v
  let st5 := execute (mac 29 17) st4
  obtain ⟨value5, carry5, mem5⟩ := product_limb_exact st4 29 17 (by decide)
  have keep5 := product_limb_keeps st4 29 17
  let out5 := multiplyAccumulate (s.reg 17) (s.reg 31) out4.2 (s.reg 29)
  have read5_17 : st4.reg 17 = s.reg 17 := (keep4 17 (by decide)).trans ((keep3 17 (by decide)).trans ((keep2 17 (by decide)).trans ((keep1 17 (by decide)).trans (keep0 17 (by decide)))))
  have read5_31 : st4.reg 31 = s.reg 31 := (keep4 31 (by decide)).trans ((keep3 31 (by decide)).trans ((keep2 31 (by decide)).trans ((keep1 31 (by decide)).trans (keep0 31 (by decide)))))
  have read5_29 : st4.reg 29 = s.reg 29 := (keep4 29 (by decide)).trans ((keep3 29 (by decide)).trans ((keep2 29 (by decide)).trans ((keep1 29 (by decide)).trans (keep0 29 (by decide)))))
  have exact5 : st5.reg 29 = out5.1 ∧ st5.reg 22 = out5.2 := by
    have v : st5.reg 29 = _ ∧ st5.reg 22 = _ := And.intro value5 carry5
    rw [read5_17, read5_31, read5_29, exact4.2] at v
    exact v
  let st6 := execute (mac 30 8) st5
  obtain ⟨value6, carry6, mem6⟩ := product_limb_exact st5 30 8 (by decide)
  have keep6 := product_limb_keeps st5 30 8
  let out6 := multiplyAccumulate (s.reg 8) (s.reg 31) out5.2 (s.reg 30)
  have read6_8 : st5.reg 8 = s.reg 8 := (keep5 8 (by decide)).trans ((keep4 8 (by decide)).trans ((keep3 8 (by decide)).trans ((keep2 8 (by decide)).trans ((keep1 8 (by decide)).trans (keep0 8 (by decide))))))
  have read6_31 : st5.reg 31 = s.reg 31 := (keep5 31 (by decide)).trans ((keep4 31 (by decide)).trans ((keep3 31 (by decide)).trans ((keep2 31 (by decide)).trans ((keep1 31 (by decide)).trans (keep0 31 (by decide))))))
  have read6_30 : st5.reg 30 = s.reg 30 := (keep5 30 (by decide)).trans ((keep4 30 (by decide)).trans ((keep3 30 (by decide)).trans ((keep2 30 (by decide)).trans ((keep1 30 (by decide)).trans (keep0 30 (by decide))))))
  have exact6 : st6.reg 30 = out6.1 ∧ st6.reg 22 = out6.2 := by
    have v : st6.reg 30 = _ ∧ st6.reg 22 = _ := And.intro value6 carry6
    rw [read6_8, read6_31, read6_30, exact5.2] at v
    exact v

  change accumulatorWords (execute productAccumulation s) = _ ∧
    (execute productAccumulation s).reg 22 = _ ∧ (execute productAccumulation s).mem = _ ∧ _
  have action : execute productAccumulation s = st6 := by
    simp only [productAccumulation, execute_append, st6, st5, st4, st3, st2, st1, st0]
  rw [action]
  refine ⟨?_, exact6.2, mem6.trans (mem5.trans (mem4.trans (mem3.trans (mem2.trans (mem1.trans mem0))))), ?_⟩
  · change [st6.reg 5, st6.reg 6, st6.reg 7, st6.reg 28, st6.reg 29, st6.reg 30] =
      [out1.1, out2.1, out3.1, out4.1, out5.1, out6.1]
    rw [keep6 5 (by decide), keep6 6 (by decide), keep6 7 (by decide),
      keep6 28 (by decide), keep6 29 (by decide), keep5 5 (by decide),
      keep5 6 (by decide), keep5 7 (by decide), keep5 28 (by decide),
      keep4 5 (by decide), keep4 6 (by decide), keep4 7 (by decide),
      keep3 5 (by decide), keep3 6 (by decide), keep2 5 (by decide),
      exact1.1, exact2.1, exact3.1, exact4.1, exact5.1, exact6.1]

  · intro r outside
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at outside
    obtain ⟨r5, r6, r7, r28, r29, r30, r20, r21, r22⟩ := outside
    have notWritten (dst : Reg) (never : r ≠ dst) : r ∉ [dst, 20, 21, 22] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨never, r20, r21, r22⟩
    exact (keep6 r (notWritten 30 r30)).trans ((keep5 r (notWritten 29 r29)).trans
      ((keep4 r (notWritten 28 r28)).trans ((keep3 r (notWritten 7 r7)).trans
      ((keep2 r (notWritten 6 r6)).trans ((keep1 r (notWritten 5 r5)).trans (keep0 r r22))))))

private theorem carry_word (a b : Word) :
    (if (a + b).toNat < b.toNat then (1 : Word) else 0) = flagValue (addWord a b false).2 :=
  carry_bit_right a b

private theorem flag_eq (f : Bool) : flagValue f = BitVec.ofNat 64 f.toNat := by cases f <;> decide

theorem upper_effect (s : CPU) :
    let after := execute upperProduct s
    let upper := addWord (s.reg 9) (s.reg 22) false
    after.reg 9 = upper.1 ∧ after.reg 18 = flagValue upper.2 ∧
      accumulatorWords after = accumulatorWords s ∧ after.mem = s.mem := by
  simp (config := {decide := true}) only [upperProduct, execute, scalar, List.foldl_cons,
    List.foldl_nil, Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance,
    Crypto.RISCV64.memory_advance, Crypto.RISCV64.memory_put, accumulatorWords, addWord_add,
    carry_word, Bool.false_eq_true, if_false, if_true, true_and, and_true]

def accumulatorWide (s : CPU) : List Word := accumulatorWords s ++ [s.reg 9, s.reg 18]

theorem product_effect (s : CPU) :
    let out := execute product s
    accumulatorWide out = productWords (inputWords s) (accumulatorWords s) (s.reg 31) (s.reg 9) ∧
      out.mem = s.mem := by
  let mid := execute productAccumulation s
  obtain ⟨words, carry, memory, kept⟩ := accumulate_effect s
  obtain ⟨hi, bit, keptLow, rest⟩ := upper_effect mid
  have r9 : mid.reg 9 = s.reg 9 := kept 9 (by decide)
  rw [r9, carry] at hi bit
  simp only [product_shape, execute_append]
  exact ⟨by rw [accumulatorWide, keptLow, hi, bit, words, flag_eq]; rfl, rest.trans memory⟩

theorem product_keeps (s : CPU) (r : Reg) (outside : r ∉ [5, 6, 7, 28, 29, 30, 20, 21, 22, 9, 18]) :
    (execute product s).reg r = s.reg r := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at outside
  obtain ⟨a, b, c, d, e, f, low, high, carry, fifth, sixth⟩ := outside
  have first : r ∉ [5, 6, 7, 28, 29, 30, 20, 21, 22] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨a, b, c, d, e, f, low, high, carry⟩
  rw [product_shape, execute_append]
  let mid := execute productAccumulation s
  have rest : (execute upperProduct mid).reg r = mid.reg r := by
    change r ≠ 9#5 at fifth
    change r ≠ 18#5 at sixth
    by_cases zero : r = 0#5
    · subst r
      exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
    · simp (config := {decide := true}) [upperProduct, scalar, execute, Op.step,
        Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
        Crypto.RISCV64.Instruction.step, Crypto.RISCV64.reg_advance, Crypto.RISCV64.reg_put, fifth, sixth, zero]
  exact rest.trans ((accumulate_effect s).2.2.2 r first)

end Crypto.BlsFpMul.RISCV64
