import Proofs.BlsG2Add.Plan
import Proofs.BlsG2Double.Representation
import Proofs.BlsFp6Mul.Memory

set_option autoImplicit false
set_option maxRecDepth 14000

namespace Crypto.BlsG2Add

open Crypto.Baseline (Region)
open Crypto.Poly1305 (Word)
open Crypto.BlsG2Double (Pair pointRegion residue)
open Crypto.BlsFp6Neg (readFp2 fp2_bytes_agree)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)

structure Layout where
  first : Word
  second : Word
  destination : Word
  work : Word
  spill : Region

def source (l : Layout) (second : Bool) : Word := if second then l.second else l.first
def workRegion (l : Layout) : Region := ⟨l.work, 1056⟩
def inputSlot (l : Layout) (side : Bool) (i : Fin 3) : Region := slice (pointRegion (source l side)) (96 * i.val) 96
def workSlot (l : Layout) (i : Fin 11) : Region := slice (workRegion l) (96 * i.val) 96

def operandRegion (l : Layout) : Operand → Region
  | .first i => inputSlot l false i
  | .second i => inputSlot l true i
  | .temporary i => workSlot l i

structure Layout.Valid (l : Layout) : Prop where
  input : ∀ side, (pointRegion (source l side)).Valid
  work : (workRegion l).Valid
  inputWork : ∀ side, (pointRegion (source l side)).Disjoint (workRegion l)
  spillInput : ∀ side, l.spill.Disjoint (pointRegion (source l side))
  spillWork : l.spill.Disjoint (workRegion l)

theorem inputSlot_valid {l : Layout} (valid : l.Valid) (side : Bool) (i : Fin 3) : (inputSlot l side i).Valid :=
  slice_valid _ _ _ (valid.input side) (by change 96 * i.val + 96 ≤ 288; have := i.isLt; omega) (by decide)

theorem workSlot_valid {l : Layout} (valid : l.Valid) (i : Fin 11) : (workSlot l i).Valid :=
  slice_valid _ _ _ valid.work (by change 96 * i.val + 96 ≤ 1056; have := i.isLt; omega) (by decide)

theorem inputSlot_inside {l : Layout} (valid : l.Valid) (side : Bool) (i : Fin 3) (p : Word) :
    (inputSlot l side i).Contains p → (pointRegion (source l side)).Contains p :=
  slice_inside _ _ _ (valid.input side) (by change 96 * i.val + 96 ≤ 288; have := i.isLt; omega) (by decide) p

theorem workSlot_inside {l : Layout} (valid : l.Valid) (i : Fin 11) (p : Word) :
    (workSlot l i).Contains p → (workRegion l).Contains p :=
  slice_inside _ _ _ valid.work (by change 96 * i.val + 96 ≤ 1056; have := i.isLt; omega) (by decide) p

theorem workSlots_disjoint {l : Layout} (valid : l.Valid) (i j : Fin 11) (diff : i ≠ j) :
    (workSlot l i).Disjoint (workSlot l j) := by
  have ni : i.val < 11 := i.isLt
  have nj : j.val < 11 := j.isLt
  have ne : i.val ≠ j.val := fun h => diff (Fin.ext h)
  by_cases ordered : i.val < j.val
  · exact slices_disjoint _ _ _ _ _ valid.work (by omega) (by change 96 * j.val + 96 ≤ 1056; omega)
      (by decide) (by decide)
  · intro p hit
    exact slices_disjoint _ (96 * j.val) 96 (96 * i.val) 96 valid.work (by omega)
      (by change 96 * i.val + 96 ≤ 1056; omega) (by decide) (by decide) p ⟨hit.2, hit.1⟩

def inputValue (l : Layout) (m : Arm64.Memory) (side : Bool) (i : Fin 3) : Pair := (readFp2 m (inputSlot l side i).base).values
def temporaryValue (l : Layout) (m : Arm64.Memory) (i : Fin 11) : Pair := (readFp2 m (workSlot l i).base).values
def operandValue (l : Layout) (m : Arm64.Memory) (op : Operand) : Pair := (readFp2 m (operandRegion l op).base).values

structure StageEffect (l : Layout) (stage : Stage) (before after : Arm64.Memory) : Prop where
  output : temporaryValue l after stage.output =
    residue stage.operation (operandValue l before stage.left) (operandValue l before stage.right)
  frame : ∀ p, ¬l.spill.Contains p → ¬(workSlot l stage.output).Contains p → after.cells p = before.cells p

theorem StageEffect.keeps_input {l : Layout} {stage : Stage} {before after : Arm64.Memory}
    (h : StageEffect l stage before after) (valid : l.Valid) (side : Bool) (i : Fin 3) :
    inputValue l after side i = inputValue l before side i := by
  apply congrArg Crypto.BlsFp2Add.Coefficients.values
  apply fp2_bytes_agree _ _ (inputSlot_valid valid side i)
  intro p inField
  have inside := inputSlot_inside valid side i p inField
  exact h.frame p (fun hit => valid.spillInput side p ⟨hit, inside⟩)
    (fun hit => valid.inputWork side p ⟨inside, workSlot_inside valid stage.output p hit⟩)

theorem StageEffect.keeps_work {l : Layout} {stage : Stage} {before after : Arm64.Memory}
    (h : StageEffect l stage before after) (valid : l.Valid) (i : Fin 11) (different : i ≠ stage.output) :
    temporaryValue l after i = temporaryValue l before i := by
  apply congrArg Crypto.BlsFp2Add.Coefficients.values
  apply fp2_bytes_agree _ _ (workSlot_valid valid i)
  intro p inField
  exact h.frame p (fun hit => valid.spillWork p ⟨hit, workSlot_inside valid i p inField⟩)
    (fun hit => workSlots_disjoint valid i stage.output different p ⟨inField, hit⟩)

structure View (l : Layout) (m : Arm64.Memory) (left right : Fin 3 → Pair)
    (work : Fin 11 → Option Pair) : Prop where
  source : ∀ side i, inputValue l m side i = (if side then right else left) i
  initialized : ∀ i n, work i = some n → temporaryValue l m i = n

theorem View.read {l : Layout} {m : Arm64.Memory} {leftInput rightInput : Fin 3 → Pair} {work : Fin 11 → Option Pair}
    (view : View l m leftInput rightInput work) {op : Operand} {n : Pair} (initialized : op.read leftInput rightInput work = some n) :
    operandValue l m op = n := by
  cases op with
  | first i => exact (view.source false i).trans (Option.some.inj initialized)
  | second i => exact (view.source true i).trans (Option.some.inj initialized)
  | temporary i => exact view.initialized i n initialized

theorem StageEffect.updates_view {l : Layout} {stage : Stage} {before after : Arm64.Memory}
    {leftInput rightInput : Fin 3 → Pair} {work : Fin 11 → Option Pair}
    (view : View l before leftInput rightInput work) (h : StageEffect l stage before after) (valid : l.Valid)
    {x y : Pair} (left : stage.left.read leftInput rightInput work = some x) (right : stage.right.read leftInput rightInput work = some y) :
    View l after leftInput rightInput (fun i => if i = stage.output then some (residue stage.operation x y) else work i) := by
  refine ⟨fun side i => (h.keeps_input valid side i).trans (view.source side i), ?_⟩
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
    {leftInput rightInput : Fin 3 → Pair} {work result : Fin 11 → Option Pair}
    (view : View l before leftInput rightInput work) (calculated : runPlan residue leftInput rightInput work stages = some result) :
    View l after leftInput rightInput result := by
  induction steps generalizing work with
  | nil =>
    have same : work = result := Option.some.inj calculated
    exact same ▸ view
  | @cons stage rest before mid after effect tail ih =>
    cases left : stage.left.read leftInput rightInput work with
    | none => simp [runPlan, left] at calculated
    | some x =>
      cases right : stage.right.read leftInput rightInput work with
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

end Crypto.BlsG2Add
