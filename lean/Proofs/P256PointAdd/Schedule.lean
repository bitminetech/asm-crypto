import Proofs.P256PointAdd.Arithmetic
import Mathlib.Logic.Function.Basic

import Proofs.P256PointAdd.ScheduleLayout

namespace Crypto.P256.PointAdd

set_option maxRecDepth 15000
set_option maxHeartbeats 5000000

open EthLib.Cryptography.Secp256r1 (Montgomery)
open Crypto.P256.ModMul (referenceValue)
open Crypto.P256.PointLoad.ARM64 (FieldOp)

def initializeSlots {α : Type} (first second : Point α) (curveCoefficient : α)
    (locals : Slot → α) : Slot → α :=
  Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update (Function.update locals 0 first.x) 1 first.y) 2 first.z)
    3 second.x) 4 second.y) 5 second.z) 14 curveCoefficient

def finish {α : Type} (locals : Slot → α) : Point α := ⟨locals 11, locals 12, locals 13⟩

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
theorem scheduled_reference (first second : Point Montgomery) (locals : Slot → Montgomery) :
    finish (schedule.foldl (step evalField) (initializeSlots first second coefficient locals)) = reference first second := by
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
    have x := agree 11 ready.1
    have y := agree 12 ready.2.1
    have z := agree 13 ready.2.2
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
theorem scheduled_residue (raw : Slot → Nat) (first second : Point Montgomery)
    (firstX : raw 0 = first.x.raw.val) (firstY : raw 1 = first.y.raw.val)
    (firstZ : raw 2 = first.z.raw.val) (secondX : raw 3 = second.x.raw.val)
    (secondY : raw 4 = second.y.raw.val) (secondZ : raw 5 = second.z.raw.val)
    (b : raw 14 = coefficient.raw.val) :
    finish (schedule.foldl (step evalResidue) raw) =
      let output := reference first second
      ⟨output.x.raw.val, output.y.raw.val, output.z.raw.val⟩ := by
  let fields := initializeSlots first second coefficient (fun _ => coefficient)
  have agreement : ∀ i ∈ inputs, raw i = (fields i).raw.val := by
    intro i member
    simp only [inputs, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact firstX
    · exact firstY
    · exact firstZ
    · exact secondX
    · exact secondY
    · exact secondZ
    · exact b
  have result := finish_residue all_reads_initialized agreement
  rw [scheduled_reference first second (fun _ => coefficient)] at result
  exact result

end Crypto.P256.PointAdd
