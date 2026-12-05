import Mathlib.Tactic.IntervalCases
import Proofs.BlsFp2Mul.ScalarPlan

namespace Crypto.BlsFp2Mul

open Crypto.BlsFp2Add (Coefficients)
open Crypto.BlsFpNeg (modulus)

def siteAt (i : Fin 8) : CallSite := callPlan[i.val]'(by simpa [callPlan] using i.isLt)

def prefixSlots (a b : Coefficients) (initial : Slots) (n : Nat) : Slots :=
  (callPlan.take n).foldl (Slots.invoke a b) initial

theorem prefix_site (a b : Coefficients) (initial : Slots) (i : Fin 8) :
    prefixSlots a b initial (i.val + 1) = (prefixSlots a b initial i.val).invoke a b (siteAt i) := by
  obtain ⟨i, hi⟩ := i
  interval_cases i <;> rfl

theorem operands_canonical (a b : Coefficients) (initial : Slots) (left : a.canonical) (right : b.canonical)
    (i : Fin 8) :
    let curr := prefixSlots a b initial i.val
    curr.read a b (siteAt i).arguments.left < modulus ∧ curr.read a b (siteAt i).arguments.right < modulus := by
  have A0 := left.1
  have A1 := left.2
  have B0 := right.1
  have B1 := right.2
  obtain ⟨i, hi⟩ := i
  interval_cases i <;>
    simp (config := {decide := true}) only [siteAt, callPlan, prefixSlots, List.take_succ_cons, List.take_zero,
      List.foldl_cons, List.foldl_nil, List.getElem_cons_zero, List.getElem_cons_succ, Slots.invoke, Slots.set, Slots.read, CallSite.arguments, CallSite.operation,
      if_true, if_false] <;>
    constructor <;> first | exact A0 | exact A1 | exact B0 | exact B1 | exact Operation.compute_canonical _ _ _

theorem slots_finish (a b : Coefficients) (initial : Slots) :
    ((prefixSlots a b initial 8).real, (prefixSlots a b initial 8).cross) = reference a.bytes b.bytes :=
  scalar_plan_reference a b initial

end Crypto.BlsFp2Mul
