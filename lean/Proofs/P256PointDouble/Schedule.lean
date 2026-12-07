import Proofs.P256PointDouble.Arithmetic
import Mathlib.Logic.Function.Basic

import Proofs.P256PointDouble.ScheduleLayout

namespace Crypto.P256.PointDouble

set_option maxRecDepth 15000
set_option maxHeartbeats 5000000

open EthLib.Cryptography.Secp256r1 (Montgomery)
open Crypto.P256.ModMul (referenceValue)
open Crypto.P256.PointLoad.ARM64 (FieldOp)

def initializeSlots {α : Type} (p : Point α) (curveCoefficient : α) (locals : Slot → α) : Slot → α :=
  Function.update (Function.update (Function.update (Function.update locals 0 p.x) 1 p.y) 2 p.z)
    10 curveCoefficient

def finish {α : Type} (locals : Slot → α) : Point α := ⟨locals 7, locals 8, locals 9⟩

def step {α : Type} (applyField : FieldOp → α → α → α)
    (locals : Slot → α) (operation : Operation) : Slot → α :=
  Function.update locals operation.dst (applyField operation.kind (locals operation.left) (locals operation.right))

def evalField : FieldOp → Montgomery → Montgomery → Montgomery
  | .mul => Montgomery.mul
  | .add => Montgomery.add
  | .sub => Montgomery.sub

def evalResidue : FieldOp → Nat → Nat → Nat
  | .mul => referenceValue prime
  | .add => fun a b => (a + b) % prime
  | .sub => fun a b => (a + prime - b) % prime

theorem step_residue (op : Operation) (locals : Slot → Montgomery) (slot : Slot) :
    (step evalField locals op slot).raw.val =
      step evalResidue (fun i => (locals i).raw.val) op slot := by
  unfold step
  by_cases h : slot = op.dst
  · subst slot
    simp only [Function.update_self]
    cases op.kind <;> simp only [evalField, evalResidue, mul_residue, add_residue, sub_residue]
  · simp only [Function.update_of_ne h]

theorem fold_residue (ops : List Operation) (locals : Slot → Montgomery) (slot : Slot) :
    ((ops.foldl (step evalField) locals) slot).raw.val =
      (ops.foldl (step evalResidue) (fun i => (locals i).raw.val)) slot := by
  induction ops generalizing locals with
  | nil => rfl
  | cons op rest ih =>
    simp only [List.foldl_cons, ih]
    rw [show (fun i => (step evalField locals op i).raw.val) =
      step evalResidue (fun i => (locals i).raw.val) op from funext (step_residue op locals)]

/-- Arbitrary old bytes in temporaries do not influence the schedule result. -/
theorem scheduled_reference (p : Point Montgomery) (locals : Slot → Montgomery) :
    finish (schedule.foldl (step evalField) (initializeSlots p coefficient locals)) = reference p := by
  rfl

private theorem finish_residue {ops : List Operation} {slots : List Slot}
    {raw : Slot → Nat} {field : Slot → Montgomery} (ready : readsInitialized slots ops = true)
    (agree : ∀ i ∈ slots, raw i = (field i).raw.val) :
    finish (ops.foldl (step evalResidue) raw) =
      let result := finish (ops.foldl (step evalField) field)
      ⟨result.x.raw.val, result.y.raw.val, result.z.raw.val⟩ := by
  induction ops generalizing slots raw field with
  | nil =>
    simp only [readsInitialized, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
      decide_eq_true_eq] at ready
    have x := agree 7 ready.1
    have y := agree 8 ready.2.1
    have z := agree 9 ready.2.2
    simp [finish, x, y, z]
  | cons op rest ih =>
    simp only [readsInitialized, Bool.and_eq_true, decide_eq_true_eq] at ready
    rcases ready with ⟨⟨⟨left, right⟩, _⟩, tail⟩
    apply ih tail
    intro i member
    rw [step_residue]
    unfold step
    by_cases hit : i = op.dst
    · subst i
      simp only [Function.update_self, agree op.left left, agree op.right right]
    · simp only [Function.update_of_ne hit]
      exact agree i ((List.mem_cons.mp member).resolve_left hit)

/-- The integer-level instruction schedule agrees with the pinned EthLib
    field reference even if the old workspace contains noncanonical bytes. -/
theorem scheduled_residue (raw : Slot → Nat) (p : Point Montgomery)
    (x : raw 0 = p.x.raw.val) (y : raw 1 = p.y.raw.val) (z : raw 2 = p.z.raw.val)
    (b : raw 10 = coefficient.raw.val) :
    finish (schedule.foldl (step evalResidue) raw) =
      ⟨(reference p).x.raw.val, (reference p).y.raw.val, (reference p).z.raw.val⟩ := by
  let fields := initializeSlots p coefficient (fun _ => coefficient)
  have agreement : ∀ i ∈ inputs, raw i = (fields i).raw.val := by
    intro i member
    simp only [inputs, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · exact x
    · exact y
    · exact z
    · exact b
  have result := finish_residue all_reads_initialized agreement
  rw [scheduled_reference p (fun _ => coefficient)] at result
  exact result

end Crypto.P256.PointDouble
