import Proofs.BlsFpPow.X86StandardRoundDigit

namespace Crypto.BlsFpPow.X86_64.Standard.StandardCall
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64.FieldReplay (loaded)

set_option maxRecDepth 17000 in
set_option maxHeartbeats 6500000 in
theorem choose_round_product {base : Val} (c : Invocation false base) {s : Cpu} (i : Fin 96) (power : Nat)
    (current : Accumulator c s power) (pc : s.rip = base + 498#64)
    (index : s.regs.get .r12 = BitVec.ofNat 64 i.val) (code : loaded (instructions false) base s)
    (child : Crypto.BlsFpMul.X86_64.StandardCall.loaded (calleeBase false base) s) :
    ∃ out events, Native false base c.authority s events out ∧
      Accumulator c out (power + digit c.exponentWords.value i.val) ∧
      out.rip = base + 641#64 ∧ out.regs.get .r12 = BitVec.ofNat 64 i.val := by
  let d := digit c.exponentWords.value i.val
  let inspected := roundExamined s
  obtain ⟨examined, found, nextPC, digitRegister, remaining⟩ :=
    round_examine_exact c current i index pc code
  by_cases zero : d = 0
  · change digit c.exponentWords.value i.val = 0 at zero
    refine ⟨inspected, _, Native.ofWrapper examined, ?_, ?_, remaining.trans index⟩
    · simpa only [zero, Nat.add_zero] using found
    · simpa [zero] using nextPC
  · change digit c.exponentWords.value i.val ≠ 0 at zero
    let fieldDigit : Fin 16 := ⟨d, digit_bound ..⟩
    have positive : 0 < fieldDigit.val := Nat.pos_of_ne_zero zero
    have reached : inspected.rip = base + 525#64 := by simpa [zero] using nextPC
    obtain ⟨multiply, product, copyPC, count, _, _, _⟩ := accumulator_multiply_exact c power fieldDigit positive found digitRegister reached
      (examined.keeps_code c.wrapperRights code) (examined.keeps_code c.productRights child)
    obtain ⟨copy, updated, atLatch, countCopy⟩ := round_copy_exact c product copyPC
      (multiply.keeps_code c.wrapperRights (examined.keeps_code c.wrapperRights code))
    exact ⟨_, _, ((Native.ofWrapper examined).append multiply).append (Native.ofWrapper copy),
      updated, atLatch, countCopy.trans (count.trans (remaining.trans index))⟩

theorem round_step {base : Val} (c : Invocation false base) {s : Cpu} (i : Fin 96) (power : Nat)
    (current : Accumulator c s power) (pc : s.rip = base + 430#64)
    (index : s.regs.get .r12 = BitVec.ofNat 64 i.val) (code : loaded (instructions false) base s)
    (child : Crypto.BlsFpMul.X86_64.StandardCall.loaded (calleeBase false base) s) :
    ∃ out events, Native false base c.authority s events out ∧
      Accumulator c out (appendDigit power (digit c.exponentWords.value i.val)) ∧
      out.rip = base + (if i.val = 0 then 651#64 else 430#64) ∧
      (0 < i.val → out.regs.get .r12 = BitVec.ofNat 64 (i.val - 1)) := by
  obtain ⟨_, four, fourth, tested, count⟩ := square_prefix c power current pc code child 4 (by decide)
  have acc : Accumulator c (squares base s 4) (power * 16) := by
    apply ActiveAccumulator.finished
    simpa [activeSlot] using fourth
  have atDigit : (squares base s 4).rip = base + 498#64 := by simpa using tested
  obtain ⟨out, _, choice, updated, nextPC, nextCount⟩ := choose_round_product c i (power * 16) acc atDigit
    (count.trans index) (four.keeps_code c.wrapperRights code) (four.keeps_code c.productRights child)
  have stages := four.append choice
  obtain ⟨latch, finished, next, decrement⟩ := run_latch_exact c i (appendDigit power (digit c.exponentWords.value i.val))
    .round updated nextPC nextCount (stages.keeps_code c.wrapperRights code)
  exact ⟨_, _, stages.append (Native.ofWrapper latch), finished, next, decrement⟩

end Crypto.BlsFpPow.X86_64.Standard.StandardCall
