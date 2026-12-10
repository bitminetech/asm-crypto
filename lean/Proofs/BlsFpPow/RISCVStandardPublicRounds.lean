import Proofs.BlsFpPow.RISCVStandardRounds
import Proofs.BlsFpPow.RISCVStandardPublicMultiply

namespace Crypto.BlsFpPow.RISCV64.Standard

open Crypto.RISCV64 (Addr CPU)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 5500000 in
theorem round_step_public {base : Addr} {a b : Invocation base} (pub : SamePublic a b) {s t : CPU}
    (i : Fin 96) (power : Nat) (left : ActiveAccumulator a s 0 power) (right : ActiveAccumulator b t 0 power)
    (pcS : s.pc = base + 272#64) (pcT : t.pc = base + 272#64)
    (idxS : s.reg 19 = BitVec.ofNat 64 i.val) (idxT : t.reg 19 = BitVec.ofNat 64 i.val)
    (imagesS : Images base s) (imagesT : Images base t) :
    ∃ outS outT events, events.length ≤ roundBudget ∧
      Native base s events outS ∧ Native base t events outT ∧
      ActiveAccumulator a outS 0 (appendDigit power (digit a.exponentWords.value i.val)) ∧
      ActiveAccumulator b outT 0 (appendDigit power (digit a.exponentWords.value i.val)) ∧
      outS.pc = base + (if i.val = 0 then 396#64 else 272#64) ∧
      outT.pc = base + (if i.val = 0 then 396#64 else 272#64) ∧
      (0 < i.val → outS.reg 19 = BitVec.ofNat 64 (i.val - 1)) ∧
      (0 < i.val → outT.reg 19 = BitVec.ofNat 64 (i.val - 1)) := by
  obtain ⟨_, squareCount, fourS, fourT, afterS, afterT, readyS, readyT, countS, countT⟩ :=
    square_prefix_public pub power left right pcS pcT imagesS imagesT 4 (by decide)
  obtain ⟨midS, midT, _, prodCount, prodS, prodT, valueS, valueT, latchPCs, latchPCt, indexS, indexT⟩ :=
    choose_product_public pub i (power * 16) afterS afterT readyS readyT (countS.trans idxS) (countT.trans idxT)
      (fourS.keep_images imagesS) (fourT.keep_images imagesT)
  have beforeS := fourS.append prodS
  have beforeT := fourT.append prodT
  have placedS := beforeS.keep_images imagesS
  have placedT := beforeT.keep_images imagesT
  have latchS := LatchSite.round.path a latchPCs placedS.wrapper placedS.wrapPlacement
  have latchT := LatchSite.round.path b latchPCt placedT.wrapper placedT.wrapPlacement
  have sameLatch := latch_public .round (latchPCs.trans latchPCt.symm)
  have effectS := latch_effect midS .round i indexS
  have effectT := latch_effect midT .round i indexT
  have afterS := valueS.move (valueS.frame.pure (effectS.regs 2#5 (by decide)) (effectS.regs 9#5 (by decide))
    (effectS.regs 18#5 (by decide)) effectS.memory) effectS.memory
  have afterT := valueT.move (valueT.frame.pure (effectT.regs 2#5 (by decide)) (effectT.regs 9#5 (by decide))
    (effectT.regs 18#5 (by decide)) effectT.memory) effectT.memory
  refine ⟨_, _, _, ?_, beforeS.append (Native.ofWrapper latchS), beforeT.append (Native.ofWrapper (sameLatch.symm ▸ latchT)),
    afterS, afterT, scan_latch_pc .round i latchPCs indexS, scan_latch_pc .round i latchPCt indexT,
    LatchSite.round.next_index i indexS, LatchSite.round.next_index i indexT⟩
  rw [List.length_append, List.length_append, squareCount]
  have latchCount : (observations LatchSite.round.code midS).length = 2 := rfl
  rw [latchCount]
  unfold roundBudget
  omega

set_option maxRecDepth 18000 in
set_option maxHeartbeats 5000000 in
theorem rounds_public {base : Addr} {a b : Invocation base} (pub : SamePublic a b)
    (s t : CPU) (power n : Nat) (fit : n ≤ 96) (left : ActiveAccumulator a s 0 power) (right : ActiveAccumulator b t 0 power)
    (pcS : s.pc = base + (if n = 0 then 396#64 else 272#64))
    (pcT : t.pc = base + (if n = 0 then 396#64 else 272#64))
    (idxS : 0 < n → s.reg 19 = BitVec.ofNat 64 (n - 1))
    (idxT : 0 < n → t.reg 19 = BitVec.ofNat 64 (n - 1))
    (imagesS : Images base s) (imagesT : Images base t) :
    ∃ outS outT events, events.length ≤ n * roundBudget ∧
      Native base s events outS ∧ Native base t events outT ∧
      outS.pc = base + 396#64 ∧ outT.pc = base + 396#64 ∧
      ActiveAccumulator a outS 0 ((digitsFromHigh a.exponentWords.value n).foldl appendDigit power) ∧
      ActiveAccumulator b outT 0 ((digitsFromHigh a.exponentWords.value n).foldl appendDigit power) := by
  induction n generalizing s t power with
  | zero => exact ⟨s, t, [], by decide, .done _, .done _, pcS, pcT, left, right⟩
  | succ n ih =>
    let i : Fin 96 := ⟨n, by omega⟩
    obtain ⟨midS, midT, _, stepSize, stepS, stepT, afterS, afterT, nextS, nextT, countS, countT⟩ :=
      round_step_public pub i power left right (by simpa using pcS) (by simpa using pcT)
        (idxS (by omega)) (idxT (by omega)) imagesS imagesT
    obtain ⟨outS, outT, _, size, restS, restT, finishedS, finishedT, valueS, valueT⟩ :=
      ih midS midT (appendDigit power (digit a.exponentWords.value n)) (by omega)
        afterS afterT nextS nextT countS countT (stepS.keep_images imagesS) (stepT.keep_images imagesT)
    refine ⟨outS, outT, _, ?_, stepS.append restS, stepT.append restT, finishedS, finishedT, valueS, valueT⟩
    rw [List.length_append, Nat.succ_mul]
    omega

end Crypto.BlsFpPow.RISCV64.Standard
