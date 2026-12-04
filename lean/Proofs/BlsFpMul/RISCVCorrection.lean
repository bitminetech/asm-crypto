import Proofs.BlsFpMul.RISCVCorrectionLimb

namespace Crypto.BlsFpMul.RISCV64

open Crypto.RISCV64 (CPU Reg Addr)
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.Kzg.FrMul (pack pack_append multiplyLimbs multiplyLimbs_value multiplyAccumulate)

def constantsWords (s : CPU) : List Word :=
  [constantWord s 0, constantWord s 8, constantWord s 16, constantWord s 24,
    constantWord s 32, constantWord s 40]

private theorem same_constants {s t : CPU} (mem : t.mem = s.mem) (ptr : t.reg 23 = s.reg 23) (off : Addr) :
    constantWord t off = constantWord s off := by simp only [constantWord, mem, ptr]

def correctionChain : List Op := (((((corrigend 5 0 ++ corrigend 6 8) ++ corrigend 7 16) ++ corrigend 28 24) ++ corrigend 29 32) ++ corrigend 30 40)

set_option maxHeartbeats 6000000 in
theorem chain_effect (s : CPU) :
    let out := execute correctionChain s
    let expected := multiplyLimbs (constantsWords s) (accumulatorWords s) (s.reg 19) (s.reg 22)
    accumulatorWords out = expected.1 ∧ out.reg 22 = expected.2 ∧ out.mem = s.mem ∧
      ∀ r : Reg, r ∉ [5, 6, 7, 28, 29, 30, 20, 21, 22] → out.reg r = s.reg r := by
  let st0 := s
  let st1 := execute (corrigend 5 0) st0
  obtain ⟨value1, carry1, mem1⟩ := correction_limb_effect st0 5 0 (by decide)
  have keep1 (r' : Reg) := correction_limb_keeps st0 5 r' 0
  let out1 := multiplyAccumulate (constantWord s 0) (s.reg 19) (s.reg 22) (s.reg 5)
  have exact1 : st1.reg 5 = out1.1 ∧ st1.reg 22 = out1.2 := by
    exact ⟨value1, carry1⟩
  let st2 := execute (corrigend 6 8) st1
  obtain ⟨value2, carry2, mem2⟩ := correction_limb_effect st1 6 8 (by decide)
  have keep2 (r' : Reg) := correction_limb_keeps st1 6 r' 8
  let out2 := multiplyAccumulate (constantWord s 8) (s.reg 19) (out1.2) (s.reg 6)
  have read2_19 : st1.reg 19 = s.reg 19 := keep1 19 (by decide)
  have read2_23 : st1.reg 23 = s.reg 23 := keep1 23 (by decide)
  have read2_6 : st1.reg 6 = s.reg 6 := keep1 6 (by decide)
  have memory2 : st1.mem = s.mem := mem1
  have exact2 : st2.reg 6 = out2.1 ∧ st2.reg 22 = out2.2 := by
    have v : st2.reg 6 = _ ∧ st2.reg 22 = _ := And.intro value2 carry2
    rw [read2_19, same_constants memory2 read2_23, read2_6, exact1.2] at v
    exact v
  let st3 := execute (corrigend 7 16) st2
  obtain ⟨value3, carry3, mem3⟩ := correction_limb_effect st2 7 16 (by decide)
  have keep3 (r' : Reg) := correction_limb_keeps st2 7 r' 16
  let out3 := multiplyAccumulate (constantWord s 16) (s.reg 19) (out2.2) (s.reg 7)
  have read3_19 : st2.reg 19 = s.reg 19 := (keep2 19 (by decide)).trans (keep1 19 (by decide))
  have read3_23 : st2.reg 23 = s.reg 23 := (keep2 23 (by decide)).trans (keep1 23 (by decide))
  have read3_7 : st2.reg 7 = s.reg 7 := (keep2 7 (by decide)).trans (keep1 7 (by decide))
  have memory3 : st2.mem = s.mem := mem2.trans (mem1)
  have exact3 : st3.reg 7 = out3.1 ∧ st3.reg 22 = out3.2 := by
    have v : st3.reg 7 = _ ∧ st3.reg 22 = _ := And.intro value3 carry3
    rw [read3_19, same_constants memory3 read3_23, read3_7, exact2.2] at v
    exact v
  let st4 := execute (corrigend 28 24) st3
  obtain ⟨value4, carry4, mem4⟩ := correction_limb_effect st3 28 24 (by decide)
  have keep4 (r' : Reg) := correction_limb_keeps st3 28 r' 24
  let out4 := multiplyAccumulate (constantWord s 24) (s.reg 19) (out3.2) (s.reg 28)
  have read4_19 : st3.reg 19 = s.reg 19 := (keep3 19 (by decide)).trans ((keep2 19 (by decide)).trans (keep1 19 (by decide)))
  have read4_23 : st3.reg 23 = s.reg 23 := (keep3 23 (by decide)).trans ((keep2 23 (by decide)).trans (keep1 23 (by decide)))
  have read4_28 : st3.reg 28 = s.reg 28 := (keep3 28 (by decide)).trans ((keep2 28 (by decide)).trans (keep1 28 (by decide)))
  have memory4 : st3.mem = s.mem := mem3.trans (mem2.trans (mem1))
  have exact4 : st4.reg 28 = out4.1 ∧ st4.reg 22 = out4.2 := by
    have v : st4.reg 28 = _ ∧ st4.reg 22 = _ := And.intro value4 carry4
    rw [read4_19, same_constants memory4 read4_23, read4_28, exact3.2] at v
    exact v
  let st5 := execute (corrigend 29 32) st4
  obtain ⟨value5, carry5, mem5⟩ := correction_limb_effect st4 29 32 (by decide)
  have keep5 (r' : Reg) := correction_limb_keeps st4 29 r' 32
  let out5 := multiplyAccumulate (constantWord s 32) (s.reg 19) (out4.2) (s.reg 29)
  have read5_19 : st4.reg 19 = s.reg 19 := (keep4 19 (by decide)).trans ((keep3 19 (by decide)).trans ((keep2 19 (by decide)).trans (keep1 19 (by decide))))
  have read5_23 : st4.reg 23 = s.reg 23 := (keep4 23 (by decide)).trans ((keep3 23 (by decide)).trans ((keep2 23 (by decide)).trans (keep1 23 (by decide))))
  have read5_29 : st4.reg 29 = s.reg 29 := (keep4 29 (by decide)).trans ((keep3 29 (by decide)).trans ((keep2 29 (by decide)).trans (keep1 29 (by decide))))
  have memory5 : st4.mem = s.mem := mem4.trans (mem3.trans (mem2.trans (mem1)))
  have exact5 : st5.reg 29 = out5.1 ∧ st5.reg 22 = out5.2 := by
    have v : st5.reg 29 = _ ∧ st5.reg 22 = _ := And.intro value5 carry5
    rw [read5_19, same_constants memory5 read5_23, read5_29, exact4.2] at v
    exact v
  let st6 := execute (corrigend 30 40) st5
  obtain ⟨value6, carry6, mem6⟩ := correction_limb_effect st5 30 40 (by decide)
  have keep6 (r' : Reg) := correction_limb_keeps st5 30 r' 40
  let out6 := multiplyAccumulate (constantWord s 40) (s.reg 19) (out5.2) (s.reg 30)
  have read6_19 : st5.reg 19 = s.reg 19 := (keep5 19 (by decide)).trans ((keep4 19 (by decide)).trans ((keep3 19 (by decide)).trans ((keep2 19 (by decide)).trans (keep1 19 (by decide)))))
  have read6_23 : st5.reg 23 = s.reg 23 := (keep5 23 (by decide)).trans ((keep4 23 (by decide)).trans ((keep3 23 (by decide)).trans ((keep2 23 (by decide)).trans (keep1 23 (by decide)))))
  have read6_30 : st5.reg 30 = s.reg 30 := (keep5 30 (by decide)).trans ((keep4 30 (by decide)).trans ((keep3 30 (by decide)).trans ((keep2 30 (by decide)).trans (keep1 30 (by decide)))))
  have memory6 : st5.mem = s.mem := mem5.trans (mem4.trans (mem3.trans (mem2.trans (mem1))))
  have exact6 : st6.reg 30 = out6.1 ∧ st6.reg 22 = out6.2 := by
    have v : st6.reg 30 = _ ∧ st6.reg 22 = _ := And.intro value6 carry6
    rw [read6_19, same_constants memory6 read6_23, read6_30, exact5.2] at v
    exact v

  change accumulatorWords (execute correctionChain s) = _ ∧
    (execute correctionChain s).reg 22 = _ ∧ (execute correctionChain s).mem = _ ∧ _
  have action : execute correctionChain s = st6 := by
    simp only [correctionChain, execute_append, st6, st5, st4, st3, st2, st1, st0]
  rw [action]
  refine ⟨?_, exact6.2, mem6.trans memory6, ?_⟩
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
      ((keep2 r (notWritten 6 r6)).trans (keep1 r (notWritten 5 r5))))))

private theorem factored_acc (s : CPU) : accumulatorWords (execute factorBody s) = accumulatorWords s := by
  simp only [accumulatorWords, factor_keeps s 5 (by decide) (by decide),
    factor_keeps s 6 (by decide) (by decide), factor_keeps s 7 (by decide) (by decide),
    factor_keeps s 28 (by decide) (by decide),
    factor_keeps s 29 (by decide) (by decide), factor_keeps s 30 (by decide) (by decide)]

private theorem correct_partition : reduction = (factorBody ++ correctionChain) ++ shiftBody := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 7000000 in
theorem correct_numeric (s : CPU) (inverse : constantWord s 48 = BitVec.ofNat 64 negInverse)
    (pool : pack (constantsWords s) = Crypto.BlsFpNeg.modulus) (bounded : (s.reg 18).toNat < wordRadix - 1) :
    let out := execute reduction s
    pack (shiftedWords out) = (pack (accumulatorWide s) + correctionWord (pack (accumulatorWide s)) *
      Crypto.BlsFpNeg.modulus) / wordRadix ∧ out.mem = s.mem := by
  let withFactor := execute factorBody s
  let chain := execute correctionChain withFactor
  obtain ⟨_, clear, loadedMemory⟩ := factor_effect s
  obtain ⟨words, carry, memory, kept⟩ := chain_effect withFactor
  have factorNat : (withFactor.reg 19).toNat = correctionWord (pack (accumulatorWide s)) := factor_value s inverse
  have reset : withFactor.reg 22 = 0#64 := clear
  have pointer : withFactor.reg 23 = s.reg 23 := factor_keeps s 23 (by decide) (by decide)
  have samePool : constantsWords withFactor = constantsWords s := by
    have loaded : withFactor.mem = s.mem := loadedMemory
    simp only [constantsWords, same_constants loaded pointer]
  have oldLow : accumulatorWords withFactor = accumulatorWords s := factored_acc s
  have fifth : chain.reg 9 = s.reg 9 := (kept 9 (by decide)).trans (factor_keeps s 9 (by decide) (by decide))
  have sixth : chain.reg 18 = s.reg 18 := (kept 18 (by decide)).trans (factor_keeps s 18 (by decide) (by decide))
  have fit : (chain.reg 18).toNat < wordRadix - 1 := by rw [sixth]; exact bounded
  have currentCount : (accumulatorWords s).length = 6 := rfl
  have afterCount : (accumulatorWords chain).length = 6 := rfl
  have product := multiplyLimbs_value (constantsWords withFactor) (accumulatorWords withFactor)
    (withFactor.reg 19) (withFactor.reg 22) rfl
  change accumulatorWords chain = _ at words
  change chain.reg 22 = _ at carry
  have count : (constantsWords withFactor).length = 6 := rfl
  change pack (multiplyLimbs _ _ _ _).1 + wordRadix ^ (constantsWords withFactor).length *
    (multiplyLimbs _ _ _ _).2.toNat = _ at product
  rw [count, ← words, ← carry] at product
  rw [samePool, oldLow, reset, pool, factorNat] at product
  have sum : pack (accumulatorWords chain) + radix * (chain.reg 22).toNat =
      Crypto.BlsFpNeg.modulus * correctionWord (pack (accumulatorWide s)) + pack (accumulatorWords s) := by
    simpa only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.add_zero] using product
  have shifted := shift_value chain fit
  let q := correctionWord (pack (accumulatorWide s))
  have beforePacked : pack (accumulatorWide s) =
      pack (accumulatorWords s) + radix * pack [s.reg 9, s.reg 18] := by
    unfold accumulatorWide
    rw [pack_append, currentCount]
  have afterPacked : pack (accumulatorWide chain) =
      pack (accumulatorWords chain) + radix * pack [s.reg 9, s.reg 18] := by
    unfold accumulatorWide
    rw [pack_append, afterCount, fifth, sixth]
  have highSum : pack (accumulatorWide chain) + radix * (chain.reg 22).toNat =
      pack (accumulatorWide s) + q * Crypto.BlsFpNeg.modulus := by
    change pack (accumulatorWords chain) + radix * (chain.reg 22).toNat =
      Crypto.BlsFpNeg.modulus * q + pack (accumulatorWords s) at sum
    rw [afterPacked, beforePacked]
    calc
      _ = (pack (accumulatorWords chain) + radix * (chain.reg 22).toNat) +
          radix * pack [s.reg 9, s.reg 18] := by ring
      _ = _ := by rw [sum]; ring
  change pack (shiftedWords (execute reduction s)) = _ ∧ (execute reduction s).mem = _
  rw [correct_partition, execute_append, execute_append]
  refine ⟨shifted.trans (congrArg (fun n => n / wordRadix) highSum), ?_⟩
  exact (shift_effect chain).2.trans (memory.trans loadedMemory)

theorem correction_keeps (s : CPU) (r : Reg) (outside : r ∉ [5, 6, 7, 28, 29, 30, 9, 18, 19, 20, 21, 22]) :
    (execute reduction s).reg r = s.reg r := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at outside
  obtain ⟨a, b, c, d, x, y, e, f, g, h, j, k⟩ := outside
  have inShift : r ∉ [5, 6, 7, 28, 29, 30, 9, 18, 20] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨a, b, c, d, x, y, e, f, h⟩
  have inChain : r ∉ [5, 6, 7, 28, 29, 30, 20, 21, 22] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨a, b, c, d, x, y, h, j, k⟩
  rw [correct_partition, execute_append, execute_append]
  exact (shift_keeps _ r inShift).trans (((chain_effect (execute factorBody s)).2.2.2 r inChain).trans
    (factor_keeps s r g k))

end Crypto.BlsFpMul.RISCV64
