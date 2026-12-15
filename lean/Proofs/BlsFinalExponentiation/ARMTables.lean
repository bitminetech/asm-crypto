import Proofs.BlsFinalExponentiation.ARMStable

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2600000

namespace Crypto.BlsFinalExponentiation.ARM64

open Crypto.Baseline (Region)
open Crypto.BlsFp12Conjugate (Word)
open Crypto.BlsFp12Frobenius.ARM64.TableSnapshot (read64 words)
open Crypto.Kzg.FrMul (pack)

variable {m n : Arm64.Memory} {base : Word}

theorem multiply_keep (a : Placement base)
    (same : ∀ p, BlsFp12MulStandard.ARM64.constantMember (multiplyBase base) p → m.cells p = n.cells p)
    (h : BlsFp12MulStandard.ARM64.ConstantValues (multiplyBase base) n) :
    BlsFp12MulStandard.ARM64.ConstantValues (multiplyBase base) m := by
  have constants : Fixed m n (BlsFp12MulStandard.ARM64.constants (multiplyBase base)) :=
    fun p hit => same p (.inr ⟨.product,hit⟩)
  have squared : Fixed m n (BlsFp12MulStandard.ARM64.squared (multiplyBase base)) :=
    fun p hit => same p (.inl (.inl hit))
  refine ⟨?_,(congrArg pack (words a.mulValidConstants constants 6 (by exact of_decide_eq_true rfl))).trans h.modulusValue,
    (read64 a.mulValidConstants constants 48 (by exact of_decide_eq_true rfl)).trans h.inverseValue,
    (congrArg pack (words a.mulValidSquare squared 12 (by exact of_decide_eq_true rfl))).trans h.squareValue⟩
  intro i
  apply (field_fixed (a.mulValidPool i) (fun p hit => same p (.inr ⟨i,hit⟩)) _).trans (h.moduli i)
  cases i with
  | multiply x => cases x <;> exact of_decide_eq_true rfl
  | rotate x => cases x <;> exact of_decide_eq_true rfl
  | _ => exact of_decide_eq_true rfl

theorem inverse_keep (a : Placement base)
    (same : ∀ p, BlsFp12Inverse.ARM64.constantMember (inverseBase base) p → m.cells p = n.cells p)
    (h : BlsFp12Inverse.ARM64.ConstantValues (inverseBase base) n) :
    BlsFp12Inverse.ARM64.ConstantValues (inverseBase base) m := by
  have pool (op : BlsFp12Inverse.ARM64.ModulusUse) :
      Fixed m n (BlsFp12Inverse.ARM64.pool (inverseBase base) op) :=
    fun p hit => same p (.inr (.inr ⟨op,hit⟩))
  have constants : Fixed m n (BlsFp12Inverse.ARM64.constants (inverseBase base)) := pool .product
  have squared : Fixed m n (BlsFp12Inverse.ARM64.squared (inverseBase base)) :=
    fun p hit => same p (.inr (.inl (.inl hit)))
  have exp := field_fixed a.invValidExponent
    (m := m) (n := n) (fun p hit => same p (.inl (.inl (.inl (.inl hit))))) (by exact of_decide_eq_true rfl)
  have one := field_fixed a.invValidOne
    (m := m) (n := n) (fun p hit => same p (.inl (.inl (.inl (.inr (.inl hit)))))) (by exact of_decide_eq_true rfl)
  have modStable : Fixed m n (BlsFpInverse.ARM64.Standard.modulusArea
      (BlsFp12Inverse.ARM64.fpInverseBase (inverseBase base))) :=
    fun p hit => same p (.inl (.inl (.inl (.inr (.inr hit)))))
  have invSq : Fixed m n (BlsFp6Inverse.ARM64.mulConstants (BlsFp12Inverse.ARM64.inverseBase (inverseBase base))) :=
    fun p hit => same p (.inl (.inr (.inl hit)))
  refine ⟨by rw [exp]; exact h.inverseExponent,by rw [one]; exact h.inverseOne,
    (field_fixed a.invValidModulus modStable (by exact of_decide_eq_true rfl)).trans h.inverseModulus,
    (read64 a.invValidModulus modStable 48 (by exact of_decide_eq_true rfl)).trans h.inverseWord,
    (congrArg pack (words a.invValidInverseSquare invSq 12 (by exact of_decide_eq_true rfl))).trans h.inverseSquare,
    ?_, (read64 (a.invValidPool (.inverse .multiply)) (pool _) 48 (by exact of_decide_eq_true rfl)).trans h.squareWord,
    (read64 (a.invValidPool .inverseProduct) (pool _) 48 (by exact of_decide_eq_true rfl)).trans h.inverseProductWord,
    (congrArg pack (words a.invValidConstants constants 6 (by exact of_decide_eq_true rfl))).trans h.modulusValue,
    (read64 a.invValidConstants constants 48 (by exact of_decide_eq_true rfl)).trans h.inverseValue,
    (congrArg pack (words a.invValidSquare squared 12 (by exact of_decide_eq_true rfl))).trans h.squareValue⟩
  intro i
  apply (field_fixed (a.invValidPool i) (pool i) _).trans (h.moduli i)
  cases i with
  | multiply x => cases x <;> exact of_decide_eq_true rfl
  | inverse x => cases x <;> exact of_decide_eq_true rfl
  | rotate x => cases x <;> exact of_decide_eq_true rfl
  | _ => exact of_decide_eq_true rfl

theorem TableData.keep (h : TableData base n) (a : Placement base)
    (same : ∀ p, Constant base p → m.cells p = n.cells p) : TableData base m := by
  refine ⟨?_,inverse_keep a (fun p hit => same p (.inverse hit)) h.inv,
    multiply_keep a (fun p hit => same p (.multiply hit)) h.mul,
    (field_fixed a.conj (fun p hit => same p (.conjugate hit)) (by exact of_decide_eq_true rfl)).trans h.conjugate,
    h.frobenius.keep a.frobTable (fun i p hit => same p (.frobenius i hit)),
    h.power.keep a.powerTable (fun i p hit => same p (.power i hit))⟩
  intro e
  have bound : e.offset + 8 ≤ 24 := by cases e <;> decide
  exact (read64 a.exponents (fun p hit => same p (.exponent hit)) e.offset bound).trans (h.exponents e)

end Crypto.BlsFinalExponentiation.ARM64
