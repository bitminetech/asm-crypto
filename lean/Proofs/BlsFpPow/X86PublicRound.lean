import Proofs.BlsFpPow.X86PublicSquares
import Proofs.BlsFpPow.X86PublicDigit

namespace Crypto.BlsFpPow.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X25519.Mul.X86_64 (publicEvents)

private theorem round_digit_target {base : Val} (c : Invocation base) {s : Cpu} (pc : s.rip = base + 494#64) :
    canonical (s.rip + 27#64 + DigitSite.round.displacement) = true := by
  rw [pc, BitVec.add_assoc, BitVec.add_assoc]
  exact (c.wrapperRights.code 543 (by decide +kernel)).1

private theorem round_digit_out {base : Val} {s : Cpu} {d : Nat} (pc : s.rip = base + 494#64)
    (target : (DigitSite.round.result s).rip =
      s.rip + 27#64 + (if DigitSite.round.taken d then DigitSite.round.displacement else 0#64)) :
    (DigitSite.round.result s).rip = base + (if d = 0 then 543#64 else 521#64) := by
  rw [target, pc, BitVec.add_assoc, BitVec.add_assoc]
  by_cases zero : d = 0 <;> simp [DigitSite.taken, DigitSite.displacement, zero]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4800000 in
theorem choose_product_public {base : Val} {a b : Invocation base} (same : SamePublic a b) {s t : Cpu}
    (i : Fin 96) (power : Nat) (left : Accumulator a s power) (right : Accumulator b t power)
    (pcS : s.rip = base + 494#64) (pcT : t.rip = base + 494#64)
    (idxS : s.regs.get .r12 = BitVec.ofNat 64 i.val) (idxT : t.regs.get .r12 = BitVec.ofNat 64 i.val)
    (codeS : loaded x86Instructions base s) (codeT : loaded x86Instructions base t)
    (childS : Crypto.BlsFpMul.X86_64.loaded (calleeBase base) s)
    (childT : Crypto.BlsFpMul.X86_64.loaded (calleeBase base) t) :
    ∃ outS outT events, events.length ≤ Crypto.BlsFpMul.X86_64.code.length + 13 ∧
      Native base a.authority s events outS ∧ Native base b.authority t events outT ∧
      Accumulator a outS (power + digit a.exponentWords.value i.val) ∧
      Accumulator b outT (power + digit a.exponentWords.value i.val) ∧
      outS.rip = base + 543#64 ∧ outT.rip = base + 543#64 ∧
      outS.regs.get .r12 = BitVec.ofNat 64 i.val ∧ outT.regs.get .r12 = BitVec.ofNat 64 i.val := by
  let site := DigitSite.round
  let e := digit a.exponentWords.value i.val
  have sharedDigit : digit b.exponentWords.value i.val = e := by rw [← same.value]
  obtain ⟨inspectS, nextS, memS, liveS, digitS⟩ := site.replay_exact a left.frame i idxS pcS codeS (round_digit_target a pcS)
  obtain ⟨inspectT, nextT, memT, liveT, digitT⟩ := site.replay_exact b right.frame i idxT pcT codeT (round_digit_target b pcT)
  obtain ⟨movedS, keepS⟩ := site.follow_frame a left.frame i idxS (round_digit_target a pcS)
  obtain ⟨movedT, keepT⟩ := site.follow_frame b right.frame i idxT (round_digit_target b pcT)
  have ptr := left.frame.exponent.trans (same.exponent.trans right.frame.exponent.symm)
  have equal := digit_public site i left.frame.active right.frame.active idxS idxT (pcS.trans pcT.symm) ptr liveS liveT
  have inspectedT : WrapperReplay base b.authority t (publicEvents site.code s) (site.result t) := equal.symm ▸ inspectT
  have length : (publicEvents site.code s).length = 8 := (observation_count _ _).trans (by decide +kernel)
  have accS := left.move movedS memS
  have accT := right.move movedT memT
  have positionS := round_digit_out pcS nextS
  have positionT := round_digit_out pcT nextT
  change (site.result s).rip = base + (if e = 0 then 543#64 else 521#64) at positionS
  rw [sharedDigit] at positionT digitT
  by_cases zero : e = 0
  · refine ⟨site.result s, site.result t, _, ?_, Native.ofWrapper inspectS, Native.ofWrapper inspectedT,
      ?_, ?_, ?_, ?_, keepS.trans idxS, keepT.trans idxT⟩
    · rw [length]
      omega
    · change Accumulator a (site.result s) (power + e)
      simpa only [zero, Nat.add_zero] using accS
    · change Accumulator b (site.result t) (power + e)
      simpa only [zero, Nat.add_zero] using accT
    · simpa only [zero, if_true] using positionS
    · simpa only [zero, if_true] using positionT
  · let n : Fin 16 := ⟨e, digit_bound ..⟩
    have callS : (site.result s).rip = base + BitVec.ofNat 64 521 := by simpa only [if_neg zero] using positionS
    have callT : (site.result t).rip = base + BitVec.ofNat 64 521 := by simpa only [if_neg zero] using positionT
    obtain ⟨runS, runT, resultS, resultT, retS, retT, countS, countT⟩ := multiply_public same power n accS accT
      digitS digitT callS callT (inspectS.keeps_code a.wrapperRights codeS) (inspectT.keeps_code b.wrapperRights codeT)
      (inspectS.keeps_code a.productRights childS) (inspectT.keeps_code b.productRights childT)
    refine ⟨_, _, _, ?_, (Native.ofWrapper inspectS).append runS, (Native.ofWrapper inspectedT).append runT,
      resultS, resultT, retS, retT, countS.trans (keepS.trans idxS), countT.trans (keepT.trans idxT)⟩
    rw [List.length_append, length, multiply_count]
    omega

set_option maxRecDepth 17000 in
set_option maxHeartbeats 4500000 in
theorem round_step_public {base : Val} {a b : Invocation base} (same : SamePublic a b) {s t : Cpu}
    (i : Fin 96) (power : Nat) (left : Accumulator a s power) (right : Accumulator b t power)
    (pcS : s.rip = base + 426#64) (pcT : t.rip = base + 426#64)
    (idxS : s.regs.get .r12 = BitVec.ofNat 64 i.val) (idxT : t.regs.get .r12 = BitVec.ofNat 64 i.val)
    (codeS : loaded x86Instructions base s) (codeT : loaded x86Instructions base t)
    (childS : Crypto.BlsFpMul.X86_64.loaded (calleeBase base) s)
    (childT : Crypto.BlsFpMul.X86_64.loaded (calleeBase base) t) :
    ∃ outS outT events, events.length ≤ 5 * Crypto.BlsFpMul.X86_64.code.length + 31 ∧
      Native base a.authority s events outS ∧ Native base b.authority t events outT ∧
      Accumulator a outS (appendDigit power (digit a.exponentWords.value i.val)) ∧
      Accumulator b outT (appendDigit power (digit a.exponentWords.value i.val)) ∧
      outS.rip = base + (if i.val = 0 then 549#64 else 426#64) ∧
      outT.rip = base + (if i.val = 0 then 549#64 else 426#64) ∧
      (0 < i.val → outS.regs.get .r12 = BitVec.ofNat 64 (i.val - 1)) ∧
      (0 < i.val → outT.regs.get .r12 = BitVec.ofNat 64 (i.val - 1)) := by
  obtain ⟨_, nSquares, squaresS, squaresT, insideS, insideT, squarePcS, squarePcT, afterIdxS, afterIdxT⟩ :=
    squares_public same power left right pcS pcT codeS codeT childS childT 4 (by decide)
  obtain ⟨midS, midT, _, nProduct, productS, productT, nxtS, nxtT, latchPcS, latchPcT, latchIdxS, latchIdxT⟩ :=
    choose_product_public same i (power * 16) insideS insideT squarePcS squarePcT
      (afterIdxS.trans idxS) (afterIdxT.trans idxT)
      (squaresS.keeps_code a.wrapperRights codeS) (squaresT.keeps_code b.wrapperRights codeT)
      (squaresS.keeps_code a.productRights childS) (squaresT.keeps_code b.productRights childT)
  have bodyS := squaresS.append productS
  have bodyT := squaresT.append productT
  let p := appendDigit power (digit a.exponentWords.value i.val)
  obtain ⟨endS, finishedS, retS, countS⟩ := run_latch_exact a i p .round (.inr rfl) nxtS latchPcS latchIdxS
    (bodyS.keeps_code a.wrapperRights codeS)
  obtain ⟨endT, finishedT, retT, countT⟩ := run_latch_exact b i p .round (.inr rfl) nxtT latchPcT latchIdxT
    (bodyT.keeps_code b.wrapperRights codeT)
  have equal := latch_public .round (latchPcS.trans latchPcT.symm) finishedS.frame.active finishedT.frame.active
  have sharedLatch : WrapperReplay base b.authority midT (publicEvents LatchSite.round.code midS)
      (execute LatchSite.round.code midT) := equal.symm ▸ endT
  have nLatch : (publicEvents LatchSite.round.code midS).length = 2 := (observation_count _ _).trans rfl
  refine ⟨_, _, _, ?_, bodyS.append (Native.ofWrapper endS), bodyT.append (Native.ofWrapper sharedLatch),
    finishedS, finishedT, retS, retT, countS, countT⟩
  rw [List.length_append, List.length_append, nSquares, nLatch]
  omega

end Crypto.BlsFpPow.X86_64
