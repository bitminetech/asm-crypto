import Proofs.BlsIsoMapG2.Flow
import Reference.BlsFp2Square
import Proofs.BlsFp2Add.Limbs

namespace Crypto.BlsIsoMapG2

open Crypto.BlsFp6Mul (Pair product reduced)
open Crypto.BlsFpNeg (modulus)
open Crypto.BlsFpMul (referenceValue)
open EthLib.Base.ByteOrder (ofLE toLE)

theorem square_agrees (a : Crypto.BlsFp2Add.Element) :
    Crypto.BlsFp2Square.reference a =
      product (ofLE a.c0, ofLE a.c1) (ofLE a.c0, ofLE a.c1) := by
  unfold Crypto.BlsFp2Square.reference product
  apply Prod.ext
  · rfl
  · have commute : Crypto.BlsFpMul.referenceValue (ofLE a.c1) (ofLE a.c0) =
        Crypto.BlsFpMul.referenceValue (ofLE a.c0) (ofLE a.c1) := by
      unfold Crypto.BlsFpMul.referenceValue
      rw [Nat.mul_comm (ofLE a.c1) (ofLE a.c0)]
    change (2 * Crypto.BlsFpMul.referenceValue (ofLE a.c0) (ofLE a.c1)) % modulus =
      (Crypto.BlsFpMul.referenceValue (ofLE a.c0) (ofLE a.c1) + Crypto.BlsFpMul.referenceValue (ofLE a.c1) (ofLE a.c0)) % modulus
    rw [commute, two_mul]

set_option exponentiation.threshold 384 in
private theorem encoded_value (n : Nat) (valid : n < modulus) : ofLE (toLE 48 n) = n := by
  rw [EthLib.Base.ByteOrder.ofLE_toLE]
  exact Nat.mod_eq_of_lt (Nat.lt_trans valid (by decide))

theorem invert_agrees (a : Crypto.BlsFp2Add.Coefficients) (valid : a.canonical) :
    invert a.values = Crypto.BlsFp2Inverse.reference a.bytes := by
  unfold invert Crypto.BlsFp2Inverse.reference
  simp only [Crypto.BlsFp2Add.Coefficients.bytes, Crypto.BlsFp2Add.Coefficients.values,
    encoded_value _ valid.1, encoded_value _ valid.2, Crypto.BlsFpNeg.ofLE_words]

theorem inverse_reduced (a : Pair) : reduced (invert a) := by
  let b := (Crypto.BlsFp6Mul.toFp2 (ofLE (toLE 48 a.1), ofLE (toLE 48 a.2))).inverse
  exact ⟨b.c0.lt, b.c1.lt⟩

theorem Operation.concrete_reduced (read : Operand → Pair) (op : Operation) :
    reduced (op.concrete read) := by
  cases op
  · exact Crypto.BlsFp6Mul.product_reduced _ _
  · exact Crypto.BlsFp6Mul.product_reduced _ _
  · exact Crypto.BlsFp6Mul.add_reduced _ _
  · exact Crypto.BlsFp6Mul.subtract_reduced _ _
  · exact inverse_reduced _

structure ReducedMemory (read : S → Operand → Pair) (s : S) (written : List (Fin 8)) : Prop where
  input : ∀ i, reduced (read s (.input i))
  work : ∀ i, i ∈ written → reduced (read s (.work i))

theorem ReducedMemory.ready {read : S → Operand → Pair} {s written}
    (checked : ReducedMemory read s written) (a : Operand)
    (initialized : a.initialized written = true) : reduced (read s a) := by
  cases a with
  | input i => exact checked.input i
  | work i => exact checked.work i (List.contains_iff_mem.mp initialized)

theorem ReducedMemory.next {read : S → Operand → Pair} {s t written site}
    (checked : ReducedMemory read s written) (step : Step read site s t) :
    ReducedMemory read t (site.output :: written) := by
  refine ⟨fun i => (step.keeps (.input i) (by intro h; cases h)).symm ▸ checked.input i, ?_⟩
  intro i member
  by_cases eq : i = site.output
  · subst i
    exact step.value.symm ▸ site.operation.concrete_reduced (read s)
  · have different : Operand.work i ≠ .work site.output := fun h => eq (Operand.work.inj h)
    exact (step.keeps _ different).symm ▸ checked.work i ((List.mem_cons.mp member).resolve_left eq)

end Crypto.BlsIsoMapG2
