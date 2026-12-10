import Proofs.BlsFpPow.RISCVStandardPublicCopy
import Proofs.BlsFpPow.RISCVStandardPublicFront
import Proofs.BlsFpPow.RISCVStandardPublicRounds

namespace Crypto.BlsFpPow.RISCV64.Standard

open Crypto.RISCV64 (Addr CPU)

private theorem scanned_zero {e : Nat} (fits : e < 16 ^ 96) (zero : rounds e 96 = 0) : e = 0 := by
  have h := scanned_digits e fits
  rw [zero] at h
  exact h.symm

private theorem scanned_high {e : Nat} (fits : e < 16 ^ 96) (positive : rounds e 96 ≠ 0) :
    let i := rounds e 96 - 1
    (digitsFromHigh e i).foldl appendDigit (digit e i) = e := by
  dsimp only
  have size : rounds e 96 = (rounds e 96 - 1) + 1 := by omega
  have h := scanned_digits e fits
  nth_rw 1 [size] at h
  rw [digitsFromHigh, List.foldl_cons, appendDigit, Nat.zero_mul, Nat.zero_add] at h
  exact h

set_option maxRecDepth 18000 in
set_option maxHeartbeats 5700000 in
theorem scanned_public {base : Addr} {a b : Invocation base} (pub : SamePublic a b) {startS startT s t : CPU}
    (scanS : ScanResult a startS s 96) (scanT : ScanResult b startT t 96)
    (imagesS : Images base s) (imagesT : Images base t)
    (tableS : ∀ j : Fin 16, (slotWords a.cpu s (digitSlot j)).value = tableValue a j.val)
    (tableT : ∀ j : Fin 16, (slotWords b.cpu t (digitSlot j)).value = tableValue b j.val) :
    ∃ outS outT events, events.length ≤ 96 * roundBudget + 45 ∧
      Native base s events outS ∧ Native base t events outT ∧ Evaluated a outS ∧ Evaluated b outT := by
  let e := a.exponentWords.value
  let n := rounds e 96
  have sizeB : rounds b.exponentWords.value 96 = n := by rw [← pub.value]
  have fits : e < 16 ^ 96 := exponent_value_fits a.exponentWords
  by_cases zero : n = 0
  · have pcS : s.pc = base + 190#64 := by simpa only [show rounds a.exponentWords.value 96 = 0 from zero, if_true] using scanS.pc
    have pcT : t.pc = base + 190#64 := by simpa only [sizeB, zero, if_true] using scanT.pc
    obtain ⟨outS, outT, _, count, pathS, pathT, frameS, frameT, finalS, finalT, valueS, valueT⟩ :=
      zero_accumulator_public pub scanS.frame scanT.frame pcS pcT imagesS imagesT
    have exponentS : a.exponentWords.value = 0 := scanned_zero fits zero
    have exponentT := pub.value.symm.trans exponentS
    refine ⟨outS, outT, _, by rw [count]; omega, Native.ofWrapper pathS, Native.ofWrapper pathT,
      ⟨frameS, finalS, ?_⟩, ⟨frameT, finalT, ?_⟩⟩
    · rw [exponentS, table_zero]; exact valueS
    · rw [exponentT, table_zero]; exact valueT
  · let i : Fin 96 := ⟨n - 1, by have h := rounds_le e 96; omega⟩
    let first : Fin 16 := ⟨digit e i.val, digit_bound ..⟩
    have positiveB : rounds b.exponentWords.value 96 ≠ 0 := by rw [sizeB]; exact zero
    have pcS : s.pc = base + 226#64 := by simpa only [if_neg (show rounds a.exponentWords.value 96 ≠ 0 from zero)] using scanS.pc
    have pcT : t.pc = base + 226#64 := by simpa only [if_neg positiveB] using scanT.pc
    have digitS : s.reg 21#5 = BitVec.ofNat 64 first.val := scanS.digit zero
    have digitT : t.reg 21#5 = BitVec.ofNat 64 first.val := by
      simpa only [sizeB, ← pub.value] using scanT.digit positiveB
    obtain ⟨midS, midT, _, count, pathS, pathT, accS, accT, readyS, readyT, indexS, indexT⟩ :=
      lead_accumulator_public pub first scanS.frame scanT.frame digitS digitT pcS pcT imagesS imagesT tableS tableT
    have idxS : midS.reg 19 = BitVec.ofNat 64 i.val := indexS.trans (scanS.index zero)
    have idxT : midT.reg 19 = BitVec.ofNat 64 i.val := indexT.trans (by simpa only [sizeB] using scanT.index positiveB)
    have codeS := imagesS.wrapper_run pathS
    have codeT := imagesT.wrapper_run pathT
    have latchS := LatchSite.first.path a readyS codeS.wrapper codeS.wrapPlacement
    have latchT := LatchSite.first.path b readyT codeT.wrapper codeT.wrapPlacement
    have shared := latch_public .first (readyS.trans readyT.symm)
    have effectS := latch_effect midS .first i idxS
    have effectT := latch_effect midT .first i idxT
    have prepS := accS.move (accS.frame.pure (effectS.regs 2#5 (by decide)) (effectS.regs 9#5 (by decide))
      (effectS.regs 18#5 (by decide)) effectS.memory) effectS.memory
    have prepT := accT.move (accT.frame.pure (effectT.regs 2#5 (by decide)) (effectT.regs 9#5 (by decide))
      (effectT.regs 18#5 (by decide)) effectT.memory) effectT.memory
    have headS := Native.ofWrapper (pathS.append latchS)
    have headT := Native.ofWrapper (pathT.append (shared.symm ▸ latchT))
    obtain ⟨outS, outT, _, loopCount, runS, runT, finalS, finalT, valueS, valueT⟩ :=
      rounds_public pub _ _ first.val i.val (Nat.le_of_lt i.isLt) prepS.active prepT.active
        (scan_latch_pc .first i readyS idxS) (scan_latch_pc .first i readyT idxT)
        (LatchSite.first.next_index i idxS) (LatchSite.first.next_index i idxT)
        (headS.keep_images imagesS) (headT.keep_images imagesT)
    have exponent : (digitsFromHigh e i.val).foldl appendDigit first.val = e := scanned_high fits zero
    refine ⟨outS, outT, _, ?_, headS.append runS, headT.append runT, ⟨valueS.frame, finalS, ?_⟩, ⟨valueT.frame, finalT, ?_⟩⟩
    · have latchCount : (observations LatchSite.first.code midS).length = 2 := rfl
      rw [List.length_append, List.length_append, count, latchCount]
      have bound := Nat.mul_le_mul_right roundBudget (Nat.le_of_lt i.isLt)
      omega
    · exact valueS.value.trans (congrArg (tableValue a) exponent)
    · exact valueT.value.trans (congrArg (tableValue b) (exponent.trans pub.value))

end Crypto.BlsFpPow.RISCV64.Standard
