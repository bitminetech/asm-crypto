import Proofs.BlsG1Add.Arithmetic

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3300000

namespace Crypto.BlsG1Add

open Crypto.BlsG1Double (Operation)
open Crypto.BlsFp6Mul (fromFp)
open EthLib.Cryptography.Bls (Fp G1)

inductive Operand where
  | first (coordinate : Fin 3)
  | second (coordinate : Fin 3)
  | temporary (slot : Fin 15)
  deriving DecidableEq

structure Stage where
  operation : Operation
  output : Fin 15
  left : Operand
  right : Operand
  deriving DecidableEq

def stages : List Stage :=
  let X1 : Operand := .first 0
  let Y1 : Operand := .first 1
  let Z1 : Operand := .first 2
  let X2 : Operand := .second 0
  let Y2 : Operand := .second 1
  let Z2 : Operand := .second 2
  let Z1Z1 : Operand := .temporary 0
  let Z2Z2 : Operand := .temporary 1
  let U1 : Operand := .temporary 2
  let U2 : Operand := .temporary 3
  let S1 : Operand := .temporary 4
  let S2 : Operand := .temporary 5
  let H : Operand := .temporary 6
  let I : Operand := .temporary 7
  let J : Operand := .temporary 8
  let R : Operand := .temporary 9
  let V : Operand := .temporary 10
  let T : Operand := .temporary 11
  let X : Operand := .temporary 12
  let Y : Operand := .temporary 13
  [⟨.mul, 0, Z1, Z1⟩, ⟨.mul, 1, Z2, Z2⟩, ⟨.mul, 2, X1, Z2Z2⟩, ⟨.mul, 3, X2, Z1Z1⟩,
   ⟨.mul, 4, Y1, Z2⟩, ⟨.mul, 4, S1, Z2Z2⟩, ⟨.mul, 5, Y2, Z1⟩, ⟨.mul, 5, S2, Z1Z1⟩,
   ⟨.sub, 6, U2, U1⟩, ⟨.add, 11, H, H⟩, ⟨.mul, 7, T, T⟩, ⟨.mul, 8, H, I⟩,
   ⟨.sub, 11, S2, S1⟩, ⟨.add, 9, T, T⟩, ⟨.mul, 10, U1, I⟩, ⟨.mul, 12, R, R⟩,
   ⟨.sub, 12, X, J⟩, ⟨.sub, 12, X, V⟩, ⟨.sub, 12, X, V⟩, ⟨.sub, 11, V, X⟩,
   ⟨.mul, 13, R, T⟩, ⟨.add, 11, S1, S1⟩, ⟨.mul, 11, T, J⟩, ⟨.sub, 13, Y, T⟩,
   ⟨.add, 11, Z1, Z2⟩, ⟨.mul, 11, T, T⟩, ⟨.sub, 11, T, Z1Z1⟩, ⟨.sub, 11, T, Z2Z2⟩, ⟨.mul, 14, T, H⟩]

def Operand.read {α : Type} (first second : Fin 3 → α) (work : Fin 15 → Option α) : Operand → Option α
  | .first i => some (first i)
  | .second i => some (second i)
  | .temporary i => work i

def runPlan {α : Type} (arith : Operation → α → α → α) (first second : Fin 3 → α)
    (work : Fin 15 → Option α) : List Stage → Option (Fin 15 → Option α)
  | [] => some work
  | stage :: rest =>
    match stage.left.read first second work, stage.right.read first second work with
    | some lhs, some rhs =>
      runPlan arith first second (fun i => if i = stage.output then some (arith stage.operation lhs rhs) else work i) rest
    | _, _ => none

def initializedAfter : List Stage → (Fin 15 → Bool) → Bool
  | [], _ => true
  | stage :: rest, work =>
    let available : Operand → Bool
      | .first _ | .second _ => true
      | .temporary i => work i
    available stage.left && available stage.right &&
      initializedAfter rest (fun i => i == stage.output || work i)

theorem plan_initialized : initializedAfter stages (fun _ => false) = true := by decide +kernel

private theorem read_map (first second : Fin 3 → Fp) (work : Fin 15 → Option Fp) (operand : Operand) :
    operand.read (fromFp ∘ first) (fromFp ∘ second) (fun i => (work i).map fromFp) =
      (operand.read first second work).map fromFp := by
  cases operand <;> rfl

theorem runPlan_map (first second : Fin 3 → Fp) (work : Fin 15 → Option Fp) (plan : List Stage) :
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

def observed {α : Type} (w : Fin 15 → Option α) : Option (α × α × α × α × α × α × α) := do
  return (← w 2, ← w 3, ← w 4, ← w 5, ← w 12, ← w 13, ← w 14)

theorem field_plan (p q : G1 Fp) (work : Fin 15 → Option Fp) :
    (runPlan Operation.field (BlsG1Double.pointInput p) (BlsG1Double.pointInput q) work stages).bind observed =
      some ((project p q).u1, (project p q).u2, (project p q).s1, (project p q).s2,
        (polynomial p q).x, (polynomial p q).y, (polynomial p q).z) := by rfl

end Crypto.BlsG1Add
