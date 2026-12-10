import Proofs.BlsFpPow.RISCVStandardAccumulatorPath

namespace Crypto.BlsFpPow.RISCV64.Standard

open Crypto.RISCV64 (Addr CPU)
open Crypto.BlsFpNeg (Words)
open Crypto.BlsFpMul (referenceValue)
open Crypto.BlsFp6Mul (fromFp)
open EthLib.Cryptography.Bls (Fp)

structure Accumulator {base : Addr} (c : Invocation base) (s : CPU) (power : Nat) : Prop where
  frame : CallerFrame c s
  value : (slotWords c.cpu s 0).value = tableValue c power
  entries : ∀ i : Fin 16, (slotWords c.cpu s (digitSlot i)).value = tableValue c i.val

theorem Accumulator.move {base : Addr} {c : Invocation base} {s t : CPU} {power : Nat}
    (acc : Accumulator c s power) (frame : CallerFrame c t) (memory : t.mem = s.mem) : Accumulator c t power := by
  refine ⟨frame, ?_, ?_⟩
  · simpa only [slotWords, memory] using acc.value
  · intro i
    simpa only [slotWords, memory] using acc.entries i

theorem table_times {base : Addr} (c : Invocation base) (lhs rhs : Nat) :
    referenceValue (tableValue c lhs) (tableValue c rhs) = tableValue c (lhs + rhs) := by
  change referenceValue (fromFp (Fp.powNat (inputFp c) lhs)) (fromFp (Fp.powNat (inputFp c) rhs)) =
    fromFp (Fp.powNat (inputFp c) (lhs + rhs))
  rw [← encoded_product]
  congr 1
  apply EthLib.Cryptography.Montgomery.toZMod_injective
  change EthLib.Cryptography.Montgomery.toZMod ((inputFp c ^ lhs) * (inputFp c ^ rhs)) =
    EthLib.Cryptography.Montgomery.toZMod (inputFp c ^ (lhs + rhs))
  simp [EthLib.Cryptography.Montgomery.toZMod_mul, EthLib.Cryptography.Montgomery.toZMod_pow, pow_add]

structure ActiveAccumulator {base : Addr} (c : Invocation base) (s : CPU) (active : Slot) (power : Nat) : Prop where
  frame : CallerFrame c s
  value : (slotWords c.cpu s active).value = tableValue c power
  entries : ∀ i : Fin 16, 0 < i.val → (slotWords c.cpu s (digitSlot i)).value = tableValue c i.val

theorem Accumulator.active {base : Addr} {c : Invocation base} {s : CPU} {power : Nat}
    (a : Accumulator c s power) : ActiveAccumulator c s 0 power := ⟨a.frame, a.value, fun i _ => a.entries i⟩

theorem ActiveAccumulator.move {base : Addr} {c : Invocation base} {s t : CPU} {active : Slot} {power : Nat}
    (a : ActiveAccumulator c s active power) (frame : CallerFrame c t) (memory : t.mem = s.mem) :
    ActiveAccumulator c t active power := by
  refine ⟨frame, ?_, ?_⟩
  · simpa only [slotWords, memory] using a.value
  · intro i positive
    simpa only [slotWords, memory] using a.entries i positive

theorem small_slot_digit_separate {base : Addr} (c : Invocation base) (d : Slot) (small : d.val ≤ 1)
    (i : Fin 16) (positive : 0 < i.val) : (slot c.cpu d).Disjoint (slot c.cpu (digitSlot i)) :=
  slot_separate c d (digitSlot i) (by change d.val < i.val + 1; omega)

set_option maxRecDepth 16000 in
theorem ActiveAccumulator.product {base : Addr} {c : Invocation base} {site : Site} {s : CPU}
    {power factor : Nat} {d x y : Slot} {answer : Words} (acc : ActiveAccumulator c s x power)
    (small : d.val ≤ 1) (args : ProductOperands c site s d x y)
    (after : CallerFrame c (childOutput base site s))
    (done : Crypto.BlsFpMul.RISCV64.StandardCall.SerialResult (entryState base site s) (childOutput base site s) answer)
    (right : (slotWords c.cpu s y).value = tableValue c factor) :
    ActiveAccumulator c (childOutput base site s) d (power + factor) := by
  obtain ⟨stored, value⟩ := product_word c site args done
  refine ⟨after, ?_, ?_⟩
  · rw [stored, value, acc.value, right, table_times]
  · intro i positive
    rw [product_other_slot c site args done (small_slot_digit_separate c d small i positive)]
    exact acc.entries i positive

end Crypto.BlsFpPow.RISCV64.Standard
