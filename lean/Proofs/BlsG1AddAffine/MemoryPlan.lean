import Proofs.BlsG1AddAffine.Plan
import Proofs.BlsG1Double.MemoryPlan
import Proofs.BlsFp2Mul.ScalarMemory
import Proofs.BlsFp2Mul.ScalarLayout

set_option autoImplicit false
set_option maxRecDepth 14000

namespace Crypto.BlsG1AddAffine

open Crypto.BlsG1Double (Operation pointRegion)
open Crypto.Baseline (Region)
open Crypto.Poly1305 (Word)
open Crypto.BlsFpNeg (Words modulus)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp2Mul (read_field_agree)
open Crypto.BlsFp2Mul (fieldValue)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)

structure Layout where
  first : Word
  second : Word
  destination : Word
  work : Word
  spill : Region

def workRegion (l : Layout) : Region := ⟨l.work, 624⟩
def source (l : Layout) (second : Bool) : Word := if second then l.second else l.first
def inputArity (second : Bool) : Nat := if second then 2 else 3

def inputRegion (l : Layout) (second : Bool) : Region :=
  ⟨source l second, 48 * inputArity second⟩

def inputSlot (l : Layout) (second : Bool) (i : Fin (inputArity second)) : Region :=
  slice (inputRegion l second) (48*i.val) 48
def workSlot (l : Layout) (i : Fin 13) : Region := slice (workRegion l) (48*i.val) 48

def Operand.region (l : Layout) : Operand → Region
  | .first i => inputSlot l false i
  | .second i => inputSlot l true i
  | .temporary i => workSlot l i

structure Layout.Valid (l : Layout) : Prop where
  input : ∀ second, (inputRegion l second).Valid
  work : (workRegion l).Valid
  inputWork : ∀ second, (inputRegion l second).Disjoint (workRegion l)
  spillInput : ∀ second, l.spill.Disjoint (inputRegion l second)
  spillWork : l.spill.Disjoint (workRegion l)

theorem inputSlot_valid {l : Layout} (valid : l.Valid) (second : Bool) (i : Fin (inputArity second)) : (inputSlot l second i).Valid :=
  slice_valid _ _ _ (valid.input second) (by change 48*i.val + 48 ≤ 48 * inputArity second; have := i.isLt; omega) (by decide)

theorem workSlot_valid {l : Layout} (valid : l.Valid) (i : Fin 13) : (workSlot l i).Valid :=
  slice_valid _ _ _ valid.work (by change 48*i.val + 48 ≤ 624; have := i.isLt; omega) (by decide)

theorem inputSlot_inside {l : Layout} (valid : l.Valid) (second : Bool) (i : Fin (inputArity second)) (p : Word) :
    (inputSlot l second i).Contains p → (inputRegion l second).Contains p :=
  slice_inside _ _ _ (valid.input second) (by change 48*i.val + 48 ≤ 48 * inputArity second; have := i.isLt; omega) (by decide) p

theorem workSlot_inside {l : Layout} (valid : l.Valid) (i : Fin 13) (p : Word) :
    (workSlot l i).Contains p → (workRegion l).Contains p :=
  slice_inside _ _ _ valid.work (by change 48*i.val + 48 ≤ 624; have := i.isLt; omega) (by decide) p

theorem workSlots_disjoint {l : Layout} (valid : l.Valid) (i j : Fin 13) (diff : i ≠ j) :
    (workSlot l i).Disjoint (workSlot l j) := by
  have ni : i.val < 13 := i.isLt
  have nj : j.val < 13 := j.isLt
  have ne : i.val ≠ j.val := fun h => diff (Fin.ext h)
  by_cases ordered : i.val < j.val
  · exact slices_disjoint _ _ _ _ _ valid.work (by omega) (by change 48*j.val + 48 ≤ 624; omega)
      (by decide) (by decide)
  · intro p hit
    exact slices_disjoint _ (48*j.val) 48 (48*i.val) 48 valid.work (by omega)
      (by change 48*i.val + 48 ≤ 624; omega) (by decide) (by decide) p ⟨hit.2, hit.1⟩

def inputValue (l : Layout) (m : Arm64.Memory) (second : Bool) (i : Fin (inputArity second)) : Nat := fieldValue m (inputSlot l second i).base
def temporaryValue (l : Layout) (m : Arm64.Memory) (i : Fin 13) : Nat := fieldValue m (workSlot l i).base
def operandValue (l : Layout) (m : Arm64.Memory) (op : Operand) : Nat := fieldValue m (op.region l).base

structure StageEffect (l : Layout) (stage : Stage) (before after : Arm64.Memory) : Prop where
  output : temporaryValue l after stage.output =
    stage.operation.residue (operandValue l before stage.left) (operandValue l before stage.right)
  frame : ∀ p, ¬l.spill.Contains p → ¬(workSlot l stage.output).Contains p → after.cells p = before.cells p

theorem StageEffect.keeps_input {l : Layout} {stage : Stage} {before after : Arm64.Memory}
    (h : StageEffect l stage before after) (valid : l.Valid) (second : Bool) (i : Fin (inputArity second)) :
    inputValue l after second i = inputValue l before second i := by
  apply congrArg Words.value
  apply read_field_agree _ (inputSlot_valid valid second i)
  intro p inField
  have inside := inputSlot_inside valid second i p inField
  exact h.frame p (fun hit => valid.spillInput second p ⟨hit, inside⟩)
    (fun hit => valid.inputWork second p ⟨inside, workSlot_inside valid stage.output p hit⟩)

theorem StageEffect.keeps_work {l : Layout} {stage : Stage} {before after : Arm64.Memory}
    (h : StageEffect l stage before after) (valid : l.Valid) (i : Fin 13) (different : i ≠ stage.output) :
    temporaryValue l after i = temporaryValue l before i := by
  apply congrArg Words.value
  apply read_field_agree _ (workSlot_valid valid i)
  intro p inField
  exact h.frame p (fun hit => valid.spillWork p ⟨hit, workSlot_inside valid i p inField⟩)
    (fun hit => workSlots_disjoint valid i stage.output different p ⟨inField, hit⟩)

structure View (l : Layout) (m : Arm64.Memory) (first : Fin 3 → Nat) (second : Fin 2 → Nat)
    (work : Fin 13 → Option Nat) : Prop where
  first : ∀ i, inputValue l m false i = first i
  second : ∀ i, inputValue l m true i = second i
  initialized : ∀ i n, work i = some n → temporaryValue l m i = n

theorem View.read {l : Layout} {m : Arm64.Memory} {first : Fin 3 → Nat} {second : Fin 2 → Nat} {work : Fin 13 → Option Nat}
    (view : View l m first second work) {op : Operand} {n : Nat} (initialized : op.read first second work = some n) :
    operandValue l m op = n := by
  cases op with
  | first i => exact (view.first i).trans (Option.some.inj initialized)
  | second i => exact (view.second i).trans (Option.some.inj initialized)
  | temporary i => exact view.initialized i n initialized

theorem StageEffect.updates_view {l : Layout} {stage : Stage} {before after : Arm64.Memory}
    {first : Fin 3 → Nat} {second : Fin 2 → Nat} {work : Fin 13 → Option Nat}
    (view : View l before first second work) (h : StageEffect l stage before after) (valid : l.Valid)
    {x y : Nat} (left : stage.left.read first second work = some x) (right : stage.right.read first second work = some y) :
    View l after first second (fun i => if i = stage.output then some (stage.operation.residue x y) else work i) := by
  refine ⟨fun i => (h.keeps_input valid false i).trans (view.first i),
    fun i => (h.keeps_input valid true i).trans (view.second i), ?_⟩
  intro i n present
  by_cases eq : i = stage.output
  · subst i
    rw [if_pos rfl] at present
    rw [h.output, view.read left, view.read right]
    exact Option.some.inj present
  · rw [if_neg eq] at present
    exact (h.keeps_work valid i eq).trans (view.initialized i n present)

inductive PlanExecution (l : Layout) : List Stage → Arm64.Memory → Arm64.Memory → Prop where
  | nil (m : Arm64.Memory) : PlanExecution l [] m m
  | cons {stage : Stage} {stages : List Stage} {before mid after : Arm64.Memory}
      (step : StageEffect l stage before mid) (rest : PlanExecution l stages mid after) :
      PlanExecution l (stage :: stages) before after

theorem PlanExecution.values {l : Layout} {stages : List Stage} {before after : Arm64.Memory}
    (steps : PlanExecution l stages before after) (valid : l.Valid)
    {first : Fin 3 → Nat} {second : Fin 2 → Nat} {work result : Fin 13 → Option Nat}
    (view : View l before first second work) (calculated : runPlan BlsG1Double.Operation.residue first second work stages = some result) :
    View l after first second result := by
  induction steps generalizing work with
  | nil =>
    have same : work = result := Option.some.inj calculated
    exact same ▸ view
  | @cons stage rest before mid after effect tail ih =>
    cases left : stage.left.read first second work with
    | none => simp [runPlan, left] at calculated
    | some x =>
      cases right : stage.right.read first second work with
      | none => simp [runPlan, left, right] at calculated
      | some y =>
        exact ih (effect.updates_view view valid left right) (by simpa [runPlan, left, right] using calculated)

theorem PlanExecution.outside {l : Layout} {stages : List Stage} {before after : Arm64.Memory}
    (steps : PlanExecution l stages before after) (valid : l.Valid) (p : Word)
    (spill : ¬l.spill.Contains p) (work : ¬(workRegion l).Contains p) :
    after.cells p = before.cells p := by
  induction steps with
  | nil => rfl
  | @cons stage rest before mid after effect tail ih =>
    exact ih.trans (effect.frame p spill (fun hit => work (workSlot_inside valid stage.output p hit)))

end Crypto.BlsG1AddAffine
