import Proofs.BlsFpPow.X86StandardRunLatch
import Proofs.BlsFpPow.X86StandardProductStage
import Proofs.BlsFpPow.X86ADXProductStage

namespace Crypto.BlsFpPow.X86_64.Standard

open X86
open Crypto.BlsFpNeg (Words)

structure ActiveAccumulator {accelerated : Bool} {base : Val} (c : Invocation accelerated base)
    (s : Cpu) (active : Slot) (power : Nat) : Prop where
  frame : TableFrame c s
  value : (slotWords c.cpu s active).value = tableValue c power
  entries : ∀ i : Fin 16, 0 < i.val → (slotWords c.cpu s (digitSlot i)).value = tableValue c i.val

theorem Accumulator.active {accelerated : Bool} {base : Val} {c : Invocation accelerated base}
    {s : Cpu} {power : Nat} (a : Accumulator c s power) : ActiveAccumulator c s 0 power :=
  ⟨a.frame, a.value, a.entries⟩

theorem ActiveAccumulator.finished {accelerated : Bool} {base : Val} {c : Invocation accelerated base}
    {s : Cpu} {power : Nat} (a : ActiveAccumulator c s 0 power) : Accumulator c s power :=
  ⟨a.frame, a.value, a.entries⟩

theorem ActiveAccumulator.move {accelerated : Bool} {base : Val} {c : Invocation accelerated base}
    {s t : Cpu} {active : Slot} {power : Nat} (old : ActiveAccumulator c s active power)
    (frame : TableFrame c t) (same : t.mem = s.mem) : ActiveAccumulator c t active power := by
  refine ⟨frame, ?_, ?_⟩
  · change (Crypto.BlsFpMul.X86_64.readLimbs t.mem (slot c.cpu active).base).value = _
    rw [same]
    exact old.value
  · intro i positive
    change (Crypto.BlsFpMul.X86_64.readLimbs t.mem (slot c.cpu (digitSlot i)).base).value = _
    rw [same]
    exact old.entries i positive

theorem small_slot_digit_separate {accelerated : Bool} {base : Val} (c : Invocation accelerated base)
    (d : Slot) (small : d.val ≤ 1) (i : Fin 16) (positive : 0 < i.val) :
    (slot c.cpu d).Disjoint (slot c.cpu (digitSlot i)) :=
  slot_separate c d (digitSlot i) (by change d.val < i.val + 1; omega)

end Crypto.BlsFpPow.X86_64.Standard
