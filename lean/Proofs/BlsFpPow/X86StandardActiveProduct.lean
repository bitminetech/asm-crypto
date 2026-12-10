import Proofs.BlsFpPow.X86StandardActive

namespace Crypto.BlsFpPow.X86_64.Standard.StandardCall

open X86
open Crypto.BlsFpNeg (Words)

theorem ActiveAccumulator.product {base : Val} {c : Invocation false base} {site : Site} {s t : Cpu}
    {power rightPower : Nat} {dst src rhs : Slot} {answer : Words}
    (old : ActiveAccumulator c s src power) (small : dst.val ≤ 1) (args : ProductOperands c site s dst src rhs)
    (result : ProductResult base site s t answer)
    (right : (slotWords c.cpu s rhs).value = tableValue c rightPower) :
    ActiveAccumulator c t dst (power + rightPower) ∧ t.regs.get .r12 = s.regs.get .r12 := by
  have registers := result.keeps_registers
  refine ⟨⟨⟨result.stack.trans old.frame.stack, result.result.live,
    registers.1.trans old.frame.output, registers.2.1.trans old.frame.exponent,
    result.keeps_outside_frame args old.frame.external, ?_⟩, ?_, ?_⟩, registers.2.2.1⟩
  · have same := result.preserves_region args (child_saved_separate c) (slot_saved_separate c dst)
    intro p inside
    exact (same p inside).trans (old.frame.saved p inside)
  · have written : slotWords c.cpu t dst = answer := by
      change Crypto.BlsFpMul.X86_64.StandardCall.readLimbs t.mem (slot c.cpu dst).base = _
      rw [← args.output]
      exact result.written
    rw [written, result.slot_value args]
    change Crypto.BlsFpMul.referenceValue (slotWords c.cpu s src).value (slotWords c.cpu s rhs).value = _
    rw [old.value, right]
    exact table_value_product _ _ _
  · intro i positive
    have apart := small_slot_digit_separate c dst small i positive
    have bytes := result.preserves_region args (child_stack_slot c (digitSlot i)) apart
    have values := read_words_eq bytes (slot_valid c _) (by change 48 ≤ 48; decide)
    exact (congrArg Words.value values).trans (old.entries i positive)

end Crypto.BlsFpPow.X86_64.Standard.StandardCall
