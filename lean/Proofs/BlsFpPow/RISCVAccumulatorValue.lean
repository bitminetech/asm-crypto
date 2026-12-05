import Proofs.BlsFpPow.RISCVAccumulatorPath

namespace Crypto.BlsFpPow.RISCV64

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

set_option maxRecDepth 16000 in
theorem Accumulator.product {base : Addr} {c : Invocation base} {site : Site} {s : CPU}
    {power factor : Nat} {y : Slot} {answer : Words} (acc : Accumulator c s power)
    (args : ProductOperands c site s 0 0 y) (after : CallerFrame c (childOutput base site s))
    (done : Crypto.BlsFpMul.RISCV64.SerialResult (entryState base site s) (childOutput base site s) answer)
    (right : (slotWords c.cpu s y).value = tableValue c factor) :
    Accumulator c (childOutput base site s) (power + factor) := by
  obtain ⟨stored, value⟩ := product_word c site args done
  refine ⟨after, ?_, ?_⟩
  · rw [stored, value, acc.value, right, table_times]
  · intro i
    have apart := slot_separate c 0 (digitSlot i) (by change 0 < i.val + 1; omega)
    rw [product_other_slot c site args done apart]
    exact acc.entries i

end Crypto.BlsFpPow.RISCV64
