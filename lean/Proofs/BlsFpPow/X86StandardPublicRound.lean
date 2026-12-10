import Proofs.BlsFpPow.X86StandardPublicSquares
import Proofs.BlsFpPow.X86StandardPublicRoundCopy

namespace Crypto.BlsFpPow.X86_64.Standard.StandardCall
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X25519.Mul.X86_64 (publicEvents)

set_option maxRecDepth 17000 in
set_option maxHeartbeats 6500000 in
theorem choose_product_public {base : Val} {a b : Invocation false base} (same : SamePublic a b) {s t : Cpu}
    (i : Fin 96) (power : Nat) (left : Accumulator a s power) (right : Accumulator b t power)
    (pcS : s.rip = base + 498#64) (pcT : t.rip = base + 498#64)
    (idxS : s.regs.get .r12 = BitVec.ofNat 64 i.val) (idxT : t.regs.get .r12 = BitVec.ofNat 64 i.val)
    (codeS : loaded (instructions false) base s) (codeT : loaded (instructions false) base t)
    (childS : Crypto.BlsFpMul.X86_64.StandardCall.loaded (calleeBase false base) s)
    (childT : Crypto.BlsFpMul.X86_64.StandardCall.loaded (calleeBase false base) t) :
    ∃ outS outT events, events.length ≤ Crypto.BlsFpMul.X86_64.StandardCall.stagedCode.length + 39 ∧
      Native false base a.authority s events outS ∧ Native false base b.authority t events outT ∧
      Accumulator a outS (power + digit a.exponentWords.value i.val) ∧
      Accumulator b outT (power + digit a.exponentWords.value i.val) ∧
      outS.rip = base + 641#64 ∧ outT.rip = base + 641#64 ∧
      outS.regs.get .r12 = BitVec.ofNat 64 i.val ∧ outT.regs.get .r12 = BitVec.ofNat 64 i.val := by
  let e := digit a.exponentWords.value i.val
  have sharedDigit : digit b.exponentWords.value i.val = e := by rw [← same.value]
  obtain ⟨inspectS, accS, positionS, digitS, keepS⟩ := round_examine_exact a left i idxS pcS codeS
  obtain ⟨inspectT, accT, positionT, digitT, keepT⟩ := round_examine_exact b right i idxT pcT codeT
  have equal := round_digit_public same i left right idxS idxT pcS pcT accS.frame.active accT.frame.active
  have inspectedT : WrapperReplay false base b.authority t (publicEvents roundExamine s) (roundExamined t) := equal.symm ▸ inspectT
  have length : (publicEvents roundExamine s).length = 8 := (observation_count _ _).trans (by decide +kernel)
  change (roundExamined s).rip = base + (if e = 0 then 641#64 else 525#64) at positionS
  rw [sharedDigit] at positionT digitT
  by_cases zero : e = 0
  · refine ⟨roundExamined s, roundExamined t, _, ?_, Native.ofWrapper inspectS, Native.ofWrapper inspectedT,
      ?_, ?_, ?_, ?_, keepS.trans idxS, keepT.trans idxT⟩
    · rw [length]; omega
    · change Accumulator a _ (power + e); simpa only [zero, Nat.add_zero] using accS
    · change Accumulator b _ (power + e); simpa only [zero, Nat.add_zero] using accT
    · simpa only [zero, if_true] using positionS
    · simpa only [zero, if_true] using positionT
  · let n : Fin 16 := ⟨e, digit_bound ..⟩
    have positive : 0 < n.val := Nat.pos_of_ne_zero zero
    have callS : (roundExamined s).rip = base + 525#64 := by simpa only [if_neg zero] using positionS
    have callT : (roundExamined t).rip = base + 525#64 := by simpa only [if_neg zero] using positionT
    obtain ⟨runS, runT, resultS, resultT, retS, retT, countS, countT⟩ :=
      multiply_public same power n positive accS accT digitS digitT callS callT
        (inspectS.keeps_code a.wrapperRights codeS) (inspectT.keeps_code b.wrapperRights codeT)
        (inspectS.keeps_code a.productRights childS) (inspectT.keeps_code b.productRights childT)
    obtain ⟨copyS, finalS, atS, countCopyS⟩ := round_copy_exact a resultS retS
      (runS.keeps_code a.wrapperRights (inspectS.keeps_code a.wrapperRights codeS))
    obtain ⟨copyT, finalT, atT, countCopyT⟩ := round_copy_exact b resultT retT
      (runT.keeps_code b.wrapperRights (inspectT.keeps_code b.wrapperRights codeT))
    have sameCopy := (round_copy_public same resultS resultT retS retT).2
    have sharedCopy := sameCopy.symm ▸ copyT
    refine ⟨_, _, _, ?_, ((Native.ofWrapper inspectS).append runS).append (Native.ofWrapper copyS),
      ((Native.ofWrapper inspectedT).append runT).append (Native.ofWrapper sharedCopy),
      finalS, finalT, atS, atT, countCopyS.trans (countS.trans (keepS.trans idxS)),
      countCopyT.trans (countT.trans (keepT.trans idxT))⟩
    rw [List.length_append, List.length_append, length, multiply_count, round_copy_count]
    omega

set_option maxRecDepth 17000 in
set_option maxHeartbeats 4500000 in
theorem round_step_public {base : Val} {a b : Invocation false base} (same : SamePublic a b) {s t : Cpu}
    (i : Fin 96) (power : Nat) (left : Accumulator a s power) (right : Accumulator b t power)
    (pcS : s.rip = base + 430#64) (pcT : t.rip = base + 430#64)
    (idxS : s.regs.get .r12 = BitVec.ofNat 64 i.val) (idxT : t.regs.get .r12 = BitVec.ofNat 64 i.val)
    (codeS : loaded (instructions false) base s) (codeT : loaded (instructions false) base t)
    (childS : Crypto.BlsFpMul.X86_64.StandardCall.loaded (calleeBase false base) s)
    (childT : Crypto.BlsFpMul.X86_64.StandardCall.loaded (calleeBase false base) t) :
    ∃ outS outT events, events.length ≤ 5 * Crypto.BlsFpMul.X86_64.StandardCall.stagedCode.length + 57 ∧
      Native false base a.authority s events outS ∧ Native false base b.authority t events outT ∧
      Accumulator a outS (appendDigit power (digit a.exponentWords.value i.val)) ∧
      Accumulator b outT (appendDigit power (digit a.exponentWords.value i.val)) ∧
      outS.rip = base + (if i.val = 0 then 651#64 else 430#64) ∧
      outT.rip = base + (if i.val = 0 then 651#64 else 430#64) ∧
      (0 < i.val → outS.regs.get .r12 = BitVec.ofNat 64 (i.val - 1)) ∧
      (0 < i.val → outT.regs.get .r12 = BitVec.ofNat 64 (i.val - 1)) := by
  obtain ⟨_, nSquares, squaresS, squaresT, insideS, insideT, squarePcS, squarePcT, afterIdxS, afterIdxT⟩ :=
    squares_public same power left right pcS pcT codeS codeT childS childT 4 (by decide)
  have valS : Accumulator a (squares base s 4) (power * 16) := ActiveAccumulator.finished (by simpa [activeSlot] using insideS)
  have valT : Accumulator b (squares base t 4) (power * 16) := ActiveAccumulator.finished (by simpa [activeSlot] using insideT)
  have pcS' : (squares base s 4).rip = base + 498#64 := by simpa using squarePcS
  have pcT' : (squares base t 4).rip = base + 498#64 := by simpa using squarePcT
  obtain ⟨midS, midT, _, nProduct, productS, productT, nxtS, nxtT, latchPcS, latchPcT, latchIdxS, latchIdxT⟩ :=
    choose_product_public same i (power * 16) valS valT pcS' pcT'
      (afterIdxS.trans idxS) (afterIdxT.trans idxT)
      (squaresS.keeps_code a.wrapperRights codeS) (squaresT.keeps_code b.wrapperRights codeT)
      (squaresS.keeps_code a.productRights childS) (squaresT.keeps_code b.productRights childT)
  have bodyS := squaresS.append productS
  have bodyT := squaresT.append productT
  let p := appendDigit power (digit a.exponentWords.value i.val)
  obtain ⟨endS, finishedS, retS, countS⟩ := run_latch_exact a i p .round nxtS latchPcS latchIdxS
    (bodyS.keeps_code a.wrapperRights codeS)
  obtain ⟨endT, finishedT, retT, countT⟩ := run_latch_exact b i p .round nxtT latchPcT latchIdxT
    (bodyT.keeps_code b.wrapperRights codeT)
  have equal := round_latch_public .round (latchPcS.trans latchPcT.symm) finishedS.frame.active finishedT.frame.active
  have sharedLatch : WrapperReplay false base b.authority midT (publicEvents LoopLatch.round.code midS)
      (execute LoopLatch.round.code midT) := equal.symm ▸ endT
  have nLatch : (publicEvents LoopLatch.round.code midS).length = 2 := (observation_count _ _).trans rfl
  refine ⟨_, _, _, ?_, bodyS.append (Native.ofWrapper endS), bodyT.append (Native.ofWrapper sharedLatch),
    finishedS, finishedT, retS, retT, countS, countT⟩
  rw [List.length_append, List.length_append, nSquares, nLatch]
  omega

end Crypto.BlsFpPow.X86_64.Standard.StandardCall
