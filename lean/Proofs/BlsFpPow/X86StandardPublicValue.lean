import Proofs.BlsFpPow.X86StandardPublicPrecompute
import Proofs.BlsFpPow.X86StandardPublicAccumulator
import Proofs.BlsFpPow.X86StandardPublicRounds

namespace Crypto.BlsFpPow.X86_64.Standard.StandardCall

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X25519.Mul.X86_64 (publicEvents)

def roundsBudget := 96 * (5 * Crypto.BlsFpMul.X86_64.StandardCall.stagedCode.length + 57) + 30

set_option maxRecDepth 18000 in
set_option maxHeartbeats 6500000 in
theorem scanned_public {base : Val} {a b : Invocation false base} (same : SamePublic a b) {startS startT s t : Cpu}
    (left : ScanResult a startS s 96) (right : ScanResult b startT t 96)
    (codeS : loaded (instructions false) base s) (codeT : loaded (instructions false) base t)
    (childS : Crypto.BlsFpMul.X86_64.StandardCall.loaded (calleeBase false base) s)
    (childT : Crypto.BlsFpMul.X86_64.StandardCall.loaded (calleeBase false base) t)
    (entriesS : ∀ j : Fin 16, (slotWords a.cpu s (digitSlot j)).value = tableValue a j.val)
    (entriesT : ∀ j : Fin 16, (slotWords b.cpu t (digitSlot j)).value = tableValue b j.val) :
    ∃ outS outT events, events.length ≤ roundsBudget ∧
      Native false base a.authority s events outS ∧ Native false base b.authority t events outT ∧
      Evaluated a outS ∧ Evaluated b outT := by
  let e := a.exponentWords.value
  let n := rounds e 96
  have total := scanned_digits e (exponent_value_fits a.exponentWords)
  have count : rounds b.exponentWords.value 96 = n := by rw [← same.value]
  by_cases zero : n = 0
  · have first : rounds a.exponentWords.value 96 = 0 := zero
    have second : rounds b.exponentWords.value 96 = 0 := count.trans zero
    have pcS : s.rip = base + BitVec.ofNat 64 257 := by simpa only [first, if_true] using left.pc
    have pcT : t.rip = base + BitVec.ofNat 64 257 := by simpa only [second, if_true] using right.pc
    obtain ⟨runS, retS, frameS, valS⟩ := zero_accumulator_exact a s left.frame pcS codeS
    obtain ⟨runT, retT, frameT, valT⟩ := zero_accumulator_exact b t right.frame pcT codeT
    have shared : WrapperReplay false base b.authority t (zeroEvents false s) (zeroOutput false t) :=
      (zero_public same left.frame right.frame pcS pcT).symm ▸ runT
    have isZero : a.exponentWords.value = 0 := by
      change (digitsFromHigh e n).foldl appendDigit 0 = e at total
      rw [zero] at total
      exact total.symm
    refine ⟨_, _, _, ?_, Native.ofWrapper runS, Native.ofWrapper shared,
      ⟨frameS, ?_, retS⟩, ⟨frameT, ?_, retT⟩⟩
    · rw [zero_count]
      unfold roundsBudget
      omega
    · rw [isZero, table_zero]
      exact valS
    · rw [← same.value, isZero, table_zero]
      exact valT
  · have first : rounds a.exponentWords.value 96 ≠ 0 := zero
    have second : rounds b.exponentWords.value 96 ≠ 0 := fun h => zero (count.symm.trans h)
    let high : Fin 96 := ⟨n - 1, by have := rounds_le e 96; omega⟩
    let lead : Fin 16 := ⟨digit e high.val, digit_bound ..⟩
    have pcS : s.rip = base + BitVec.ofNat 64 319 := by simpa only [if_neg first] using left.pc
    have pcT : t.rip = base + BitVec.ofNat 64 319 := by simpa only [if_neg second] using right.pc
    have digitS : s.regs.get .rax = BitVec.ofNat 64 lead.val := left.digit first
    have digitT : t.regs.get .rax = BitVec.ofNat 64 lead.val := by
      simpa only [← same.value] using right.digit second
    obtain ⟨copyS, thenS, accS, idxS⟩ := leading_accumulator_exact a s lead left.frame pcS digitS codeS entriesS
    obtain ⟨copyT, thenT, accT, idxT⟩ := leading_accumulator_exact b t lead right.frame pcT digitT codeT entriesT
    have shared : WrapperReplay false base b.authority t (leadingEvents s) (leadingOutput t) :=
      (leading_public same lead left.frame right.frame (pcS.trans pcT.symm) digitS digitT).symm ▸ copyT
    have idxS' : (leadingOutput s).regs.get .r12 = BitVec.ofNat 64 high.val := idxS.trans (left.index first)
    have idxT' : (leadingOutput t).regs.get .r12 = BitVec.ofNat 64 high.val := by
      have atIndex := right.index second
      rw [count] at atIndex
      exact idxT.trans atIndex
    obtain ⟨latchS, beginS, initialS, newIdxS⟩ := run_latch_exact a high lead.val .first
      accS thenS idxS' (copyS.keeps_code a.wrapperRights codeS)
    obtain ⟨latchT, beginT, initialT, newIdxT⟩ := run_latch_exact b high lead.val .first
      accT thenT idxT' (copyT.keeps_code b.wrapperRights codeT)
    have post := round_latch_public .first (thenS.trans thenT.symm) beginS.frame.active beginT.frame.active
    have latchShared : WrapperReplay false base b.authority (leadingOutput t)
        (publicEvents LoopLatch.first.code (leadingOutput s)) (execute LoopLatch.first.code (leadingOutput t)) :=
      post.symm ▸ latchT
    have headS := Native.ofWrapper (copyS.append latchS)
    have headT := Native.ofWrapper (shared.append latchShared)
    obtain ⟨outS, outT, _, more, runS, runT, retS, retT, resultS, resultT⟩ :=
      rounds_public same _ _ lead.val high.val (by have := high.isLt; omega) beginS beginT initialS initialT newIdxS newIdxT
        (headS.keeps_code a.wrapperRights codeS) (headT.keeps_code b.wrapperRights codeT)
        (headS.keeps_code a.productRights childS) (headT.keeps_code b.productRights childT)
    have power : (digitsFromHigh e high.val).foldl appendDigit lead.val = e := by
      have sized : n = high.val + 1 := by change n = n - 1 + 1; omega
      change (digitsFromHigh e n).foldl appendDigit 0 = e at total
      rw [sized, digitsFromHigh, List.foldl_cons, appendDigit, Nat.zero_mul, Nat.zero_add] at total
      exact total
    refine ⟨outS, outT, _, ?_, headS.append runS, headT.append runT, ⟨resultS.frame, ?_, retS⟩,
      ⟨resultT.frame, ?_, retT⟩⟩
    · rw [List.length_append, List.length_append, leading_count, observation_count]
      have latch : LoopLatch.first.code.length = 2 := rfl
      rw [latch]
      unfold roundsBudget
      exact Nat.add_le_add_left (more.trans (Nat.mul_le_mul_right _ (Nat.le_of_lt high.isLt))) 30 |>.trans_eq (Nat.add_comm _ _)
    · change (slotWords a.cpu outS 0).value = tableValue a e
      rw [← power]
      exact resultS.value
    · rw [← same.value]
      change (slotWords b.cpu outT 0).value = tableValue b e
      rw [← power]
      exact resultT.value

end Crypto.BlsFpPow.X86_64.Standard.StandardCall
