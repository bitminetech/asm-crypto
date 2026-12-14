import Proofs.BlsFp12CyclotomicSquareStandard.Flow
import Reference.BlsFp2Square
import Proofs.BlsFp2Add.Limbs

namespace Crypto.BlsFp12CyclotomicSquareStandard

open Crypto.BlsFp6Mul (Pair product reduced)
open Crypto.BlsFpNeg (modulus)
open Crypto.BlsFpMul (referenceValue)
open EthLib.Base.ByteOrder (ofLE toLE)

theorem Operation.concrete_reduced (read : Operand → Pair) (op : Operation) :
    reduced (op.concrete read) := by
  cases op
  · exact Crypto.BlsFp6Mul.product_reduced _ _
  · exact Crypto.BlsFp6Mul.add_reduced _ _
  · exact Crypto.BlsFp6Mul.subtract_reduced _ _
  · exact ⟨Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide)⟩

structure ReducedMemory (read : S → Operand → Pair) (s : S) (written : List (Fin 11)) : Prop where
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

end Crypto.BlsFp12CyclotomicSquareStandard
