import Proofs.BlsMillerDouble.Output

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1800000

namespace Crypto.BlsMillerDouble

open Crypto.BlsMiller
open Crypto.BlsG2Double (Pair pointValue)
open Crypto.BlsFp6Neg (readFp2)

variable {σ ι : Type} {m : Machine σ ι} {cpu : σ} {plan : List (Stage × Nat)}
  {start stop : Nat}

/-- The line is complete before the public infinity test. This intermediate
    assertion keeps the initialized private coefficients for the finite path. -/
structure Midway (m : Machine σ ι) (cpu mid : σ) (slots : Slot → Option Pair) : Prop where
  computed : compute m.layout (m.mem cpu) first = some slots
  view : View m.layout (m.mem mid) (nativeScalars m.layout (m.mem cpu)) slots
  bounds : Canonical slots
  effects : PlanExecution m.layout first (m.mem cpu) (m.mem mid)

theorem run_first (dbl : m.layout.addition = false) (v : m.layout.Valid) (single : m.single)
    (h : Inputs m.layout (m.mem cpu)) (entry : m.atOffset cpu start)
    (code : m.code.valid plan start stop = true) (sites : plan.map Prod.fst = first) :
    ∃ mid trace slots, Walk m plan start cpu trace mid ∧ m.atOffset mid stop ∧
      Midway m cpu mid slots ∧
      pointValue (m.mem mid) m.layout.line = (result m.layout (m.mem cpu)).line := by
  obtain ⟨slots, eq, line⟩ :=
    Option.bind_eq_some_iff.mp (line_computation (m := m.mem cpu) dbl true)
  have comp : compute m.layout (m.mem cpu) first = some slots := eq
  obtain ⟨mid, trace, walk, atMid, view, bounds, effects⟩ :=
    native_run m v single code entry h (result := slots) (by rw [sites]; exact comp)
  rw [sites] at effects
  exact ⟨mid, trace, slots, walk, atMid, ⟨comp, view, bounds, effects⟩, view.line line⟩

variable {mid : σ} {slots : Slot → Option Pair}

theorem Midway.test (step : Midway m cpu mid slots) (v : m.layout.Valid)
    (h : Inputs m.layout (m.mem cpu)) :
    let z := readFp2 (m.mem mid) (m.layout.t + 192#64)
    ((z.c0.orReduce ||| z.c1.orReduce) == 0#64) = infinity m.layout (m.mem cpu) := by
  have keep := step.effects.untouched v (k := .z)
    (by change 192 + 96 ≤ 288; decide) (by decide +kernel)
  change readFp2 (m.mem mid) (m.layout.t + 192#64) =
    readFp2 (m.mem cpu) (m.layout.t + 192#64) at keep
  dsimp only
  rw [keep]
  exact h.infinity.symm

theorem Midway.at_infinity (step : Midway m cpu mid slots) (dbl : m.layout.addition = false)
    (v : m.layout.Valid) (h : Inputs m.layout (m.mem cpu))
    (zero : infinity m.layout (m.mem cpu) = true) :
    pointValue (m.mem mid) m.layout.line = (result m.layout (m.mem cpu)).line ∧
    pointValue (m.mem mid) m.layout.t = (result m.layout (m.mem cpu)).point := by
  refine written_result v dbl h ?_ (n := m.mem mid) ⟨fun _ => rfl, ?_, fun _ _ => rfl⟩
  · rw [zero]
    exact step.effects
  · simp [zero]

theorem run_remaining (step : Midway m cpu mid slots) (dbl : m.layout.addition = false)
    (v : m.layout.Valid) (single : m.single) (h : Inputs m.layout (m.mem cpu))
    (finite : infinity m.layout (m.mem cpu) = false)
    {resume : σ} (same : m.mem resume = m.mem mid) (entry : m.atOffset resume start)
    (code : m.code.valid plan start stop = true) (sites : plan.map Prod.fst = remaining) :
    ∃ out trace, Walk m plan start resume trace out ∧ m.atOffset out stop ∧
      PlanExecution m.layout (stages (infinity m.layout (m.mem cpu))) (m.mem cpu) (m.mem out) := by
  have complete := point_computation (m := m.mem cpu) dbl
  rw [finite] at complete
  obtain ⟨results, eq, _⟩ := Option.bind_eq_some_iff.mp complete
  change compute m.layout (m.mem cpu) (first ++ remaining) = some results at eq
  unfold compute at eq
  rw [execute_append] at eq
  have initial := step.computed
  unfold compute at initial
  rw [initial, Option.bind_some] at eq
  have scalarsReduced : BlsFp6Mul.reduced (nativeScalars m.layout (m.mem cpu)) := by
    unfold nativeScalars
    rw [← h.scalar_decode]
    exact h.scalar
  have view := step.view
  rw [← same] at view
  obtain ⟨out, trace, walk, done, _, _, effects⟩ := m.run v single code entry view scalarsReduced
    step.bounds (result := results) (by rw [sites]; exact eq)
  rw [sites, same] at effects
  refine ⟨out, trace, walk, done, ?_⟩
  rw [finite]
  exact step.effects.append effects

#print axioms run_first
#print axioms Midway.test
#print axioms Midway.at_infinity
#print axioms run_remaining

end Crypto.BlsMillerDouble
