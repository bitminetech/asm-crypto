import Proofs.BlsFp2Mul.ScalarLayout

namespace Crypto.BlsFp2Mul

open Crypto.Poly1305 (Word)
open Crypto.BlsFpNeg (Words)
open Crypto.BlsFpNeg.ARM64 (readWords)

theorem result_stored {p : Layout} (valid : p.Valid) {m out : Arm64.Memory} {word : Words}
    (effect : FieldWrite m out p.destination word) :
    currentSlots out p = (currentSlots m p).set word.value (.result 0) := by
  have stay (i : Fin 4) : fieldValue out (slotAddress p i) = fieldValue m (slotAddress p i) := by
    apply congrArg Words.value
    apply effect.read_other (slot_valid valid i)
    intro q both
    have apart := scratch_vs_coefficient valid _ valid.output valid.separateOut i 0
    apply apart q
    exact ⟨both.2, by simpa [coefficientAddress] using both.1⟩
  have value : fieldValue out p.destination = word.value := congrArg Words.value effect.result
  simp only [currentSlots, Slots.set, stay, value]

theorem scalar_store {p : Layout} (valid : p.Valid) {actual backing out : Arm64.Memory} {word : Words}
    (site : CallSite)
    (write : FieldWrite backing out (p.resolve site.arguments.destination) word)
    (before : currentSlots backing p = currentSlots actual p)
    (value : word.value = site.operation.compute
      (fieldValue actual (p.resolve site.arguments.left)) (fieldValue actual (p.resolve site.arguments.right))) :
    currentSlots out p = (currentSlots actual p).invoke (coeffs actual p.left) (coeffs actual p.right) site := by
  have reads := operands_match p actual site
  rw [reads.1, reads.2] at value
  simp only [Slots.invoke]
  rw [← value, ← before]
  cases site
  · exact scratch_stored valid 0 write
  · exact scratch_stored valid 1 write
  · exact scratch_stored valid 2 write
  · exact scratch_stored valid 3 write
  · exact scratch_stored valid 2 write
  · exact scratch_stored valid 2 write
  · exact scratch_stored valid 2 write
  · unfold Layout.resolve at write
    change FieldWrite backing out (p.destination + 0#64) word at write
    rw [BitVec.add_zero] at write
    exact result_stored valid write

end Crypto.BlsFp2Mul
