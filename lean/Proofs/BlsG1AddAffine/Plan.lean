import Proofs.BlsG1AddAffine.Arithmetic
import Proofs.BlsG1Double.FieldAdapter

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

namespace Crypto.BlsG1AddAffine

open Crypto.BlsG1Double (Operation pointInput)
open Crypto.BlsFp6Mul (fromFp)
open EthLib.Cryptography.Bls (Fp G1)

inductive Operand where
  | first (coordinate : Fin 3)
  | second (coordinate : Fin 2)
  | temporary (slot : Fin 13)
  deriving DecidableEq

structure Stage where
  operation : Operation
  output : Fin 13
  left : Operand
  right : Operand
  deriving DecidableEq

def Operand.read {α : Type} (first : Fin 3 → α) (second : Fin 2 → α) (work : Fin 13 → Option α) : Operand → Option α
  | .first i => some (first i)
  | .second i => some (second i)
  | .temporary i => work i

def runPlan {α : Type} (arith : Operation → α → α → α) (first : Fin 3 → α) (second : Fin 2 → α)
    (work : Fin 13 → Option α) : List Stage → Option (Fin 13 → Option α)
  | [] => some work
  | stage :: rest =>
    match stage.left.read first second work, stage.right.read first second work with
    | some lhs, some rhs =>
      runPlan arith first second (fun i => if i = stage.output then some (arith stage.operation lhs rhs) else work i) rest
    | _, _ => none

theorem runPlan_append {α : Type} (arith : Operation → α → α → α) (first : Fin 3 → α)
    (second : Fin 2 → α) (work : Fin 13 → Option α) (firstPart suffix : List Stage) :
    runPlan arith first second work (firstPart ++ suffix) =
      (runPlan arith first second work firstPart).bind (fun intermediate => runPlan arith first second intermediate suffix) := by
  induction firstPart generalizing work with
  | nil => rfl
  | cons stage rest ih =>
    simp only [List.cons_append, runPlan]
    split <;> simp only [Option.bind_none, ih]

def initializedAfter : List Stage → (Fin 13 → Bool) → Bool
  | [], _ => true
  | stage :: rest, work =>
    let available : Operand → Bool
      | .first _ | .second _ => true
      | .temporary i => work i
    available stage.left && available stage.right &&
      initializedAfter rest (fun i => i == stage.output || work i)

private theorem read_map (first : Fin 3 → Fp) (second : Fin 2 → Fp) (work : Fin 13 → Option Fp) (operand : Operand) :
    operand.read (fromFp ∘ first) (fromFp ∘ second) (fun i => (work i).map fromFp) =
      (operand.read first second work).map fromFp := by
  cases operand <;> rfl

theorem runPlan_map (first : Fin 3 → Fp) (second : Fin 2 → Fp) (work : Fin 13 → Option Fp) (plan : List Stage) :
    runPlan Operation.residue (fromFp ∘ first) (fromFp ∘ second) (fun i => (work i).map fromFp) plan =
      (runPlan Operation.field first second work plan).map (fun w i => (w i).map fromFp) := by
  induction plan generalizing work with
  | nil => rfl
  | cons stage rest ih =>
    rw [runPlan, read_map, read_map, runPlan]
    cases lhs : stage.left.read first second work with
    | none => rfl
    | some x =>
      cases rhs : stage.right.read first second work with
      | none => rfl
      | some y =>
        simp only [Option.map_some, ← stage.operation.field_residue]
        have mapped :
            (fun i => if i = stage.output then some (fromFp (stage.operation.field x y)) else (work i).map fromFp) =
              fun i => (if i = stage.output then some (stage.operation.field x y) else work i).map fromFp := by
          funext i
          split <;> rfl
        rw [mapped, ih]

/-- The four field calls preceding the comparison of the public coordinates. -/
def projectionStages : List Stage :=
  [⟨.mul, 0, .first 2, .first 2⟩,
   ⟨.mul, 1, .second 0, .temporary 0⟩,
   ⟨.mul, 3, .second 1, .first 2⟩,
   ⟨.mul, 2, .temporary 3, .temporary 0⟩]

/-- The remaining field calls on the nonexceptional mixed-addition path. -/
def genericStages : List Stage :=
  let X₁ : Operand := .first 0
  let Y₁ : Operand := .first 1
  let Z₁ : Operand := .first 2
  let ZZ : Operand := .temporary 0
  let U : Operand := .temporary 1
  let S : Operand := .temporary 2
  let H : Operand := .temporary 3
  let HH : Operand := .temporary 4
  let I : Operand := .temporary 5
  let J : Operand := .temporary 6
  let R : Operand := .temporary 7
  let V : Operand := .temporary 8
  let T : Operand := .temporary 9
  let X : Operand := .temporary 10
  let Z : Operand := .temporary 12
  [⟨.sub, 3, U, X₁⟩, ⟨.mul, 4, H, H⟩, ⟨.add, 9, HH, HH⟩, ⟨.add, 5, T, T⟩,
   ⟨.mul, 6, H, I⟩, ⟨.sub, 9, S, Y₁⟩, ⟨.add, 7, T, T⟩, ⟨.mul, 8, X₁, I⟩,
   ⟨.mul, 9, R, R⟩, ⟨.sub, 10, T, J⟩, ⟨.sub, 9, X, V⟩, ⟨.sub, 10, T, V⟩,
   ⟨.sub, 9, V, X⟩, ⟨.mul, 12, R, T⟩, ⟨.mul, 9, Y₁, J⟩, ⟨.add, 5, T, T⟩,
   ⟨.sub, 11, Z, I⟩, ⟨.add, 9, Z₁, H⟩, ⟨.mul, 5, T, T⟩, ⟨.sub, 9, I, ZZ⟩,
   ⟨.sub, 12, T, HH⟩]

theorem plan_disjoint :
    ∀ stage ∈ projectionStages ++ genericStages,
      stage.left ≠ .temporary stage.output ∧ stage.right ≠ .temporary stage.output := by
  decide +kernel

theorem plan_initialized :
    initializedAfter (projectionStages ++ genericStages) (fun _ => false) = true := by
  decide +kernel

def affineInput (point : G1 Fp) (coordinate : Fin 2) : Fp :=
  if coordinate = 0 then point.x else point.y

def projected {α : Type} (work : Fin 13 → Option α) : Option (α × α) := do
  return (← work 1, ← work 2)

def result {α : Type} (work : Fin 13 → Option α) : Option (α × α × α) := do
  return (← work 10, ← work 11, ← work 12)

theorem projections (p q : G1 Fp) (work : Fin 13 → Option Fp) :
    (runPlan Operation.field (pointInput p) (affineInput q) work projectionStages).bind projected =
      some (projectedX p q, projectedY p q) := by rfl

theorem generic_result (p q : G1 Fp) (work : Fin 13 → Option Fp) :
    (runPlan Operation.field (pointInput p) (affineInput q) work
      (projectionStages ++ genericStages)).bind result =
      some ((polynomial p q).x, (polynomial p q).y, (polynomial p q).z) := by rfl

end Crypto.BlsG1AddAffine
