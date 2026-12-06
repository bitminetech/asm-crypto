import Proofs.BlsG2Add.Arithmetic
import Proofs.BlsG2Double.Plan

set_option autoImplicit false
set_option maxRecDepth 18000

namespace Crypto.BlsG2Add

open Crypto.BlsG1Double (Operation)
open Crypto.BlsG2Double (Callee pointInput field residue operation_compat)
open Crypto.BlsFp6Mul (fromFp2)
open EthLib.Cryptography.Bls (Fp2 G2)

inductive Operand where
  | first (coordinate : Fin 3)
  | second (coordinate : Fin 3)
  | temporary (slot : Fin 11)
  deriving DecidableEq

structure Stage where
  operation : Operation
  output : Fin 11
  left : Operand
  right : Operand
  deriving DecidableEq

def Stage.callee (stage : Stage) : Callee :=
  match stage.operation with
  | .add => .add
  | .sub => .sub
  | .mul => if stage.left = stage.right then .square else .mul

def projections : List Stage :=
  let X1 : Operand := .first 0
  let Y1 : Operand := .first 1
  let Z1 : Operand := .first 2
  let X2 : Operand := .second 0
  let Y2 : Operand := .second 1
  let Z2 : Operand := .second 2
  let Z1Z1 : Operand := .temporary 0
  let Z2Z2 : Operand := .temporary 1
  let S1 : Operand := .temporary 4
  let S2 : Operand := .temporary 5
  [⟨.mul,0,Z1,Z1⟩,⟨.mul,1,Z2,Z2⟩,⟨.mul,2,X1,Z2Z2⟩,⟨.mul,3,X2,Z1Z1⟩,
   ⟨.mul,4,Y1,Z2⟩,⟨.mul,4,S1,Z2Z2⟩,⟨.mul,5,Y2,Z1⟩,⟨.mul,5,S2,Z1Z1⟩]

def generic : List Stage :=
  let Z1 : Operand := .first 2
  let Z2 : Operand := .second 2
  let Z1Z1 : Operand := .temporary 0
  let Z2Z2 : Operand := .temporary 1
  let U1 : Operand := .temporary 2
  let U2 : Operand := .temporary 3
  let S1 : Operand := .temporary 4
  let S2 : Operand := .temporary 5
  let I : Operand := .temporary 6
  let J : Operand := .temporary 7
  let X : Operand := .temporary 8
  let Y : Operand := .temporary 9
  [⟨.sub,3,U2,U1⟩,⟨.add,6,U2,U2⟩,⟨.mul,6,I,I⟩,⟨.mul,7,U2,I⟩,
   ⟨.sub,5,S2,S1⟩,⟨.add,5,S2,S2⟩,⟨.mul,2,U1,I⟩,⟨.mul,8,S2,S2⟩,
   ⟨.sub,8,X,J⟩,⟨.sub,8,X,U1⟩,⟨.sub,8,X,U1⟩,⟨.sub,6,U1,X⟩,
   ⟨.mul,9,S2,I⟩,⟨.add,4,S1,S1⟩,⟨.mul,4,S1,J⟩,⟨.sub,9,Y,S1⟩,
   ⟨.add,6,Z1,Z2⟩,⟨.mul,6,I,I⟩,⟨.sub,6,I,Z1Z1⟩,⟨.sub,6,I,Z2Z2⟩,⟨.mul,10,I,U2⟩]

def Operand.read {α : Type} (first second : Fin 3 → α) (work : Fin 11 → Option α) : Operand → Option α
  | .first i => some (first i)
  | .second i => some (second i)
  | .temporary i => work i

def runPlan {α : Type} (arith : Operation → α → α → α) (first second : Fin 3 → α)
    (work : Fin 11 → Option α) : List Stage → Option (Fin 11 → Option α)
  | [] => some work
  | stage :: rest =>
    match stage.left.read first second work, stage.right.read first second work with
    | some lhs, some rhs =>
      runPlan arith first second (fun i => if i = stage.output then some (arith stage.operation lhs rhs) else work i) rest
    | _, _ => none

private theorem read_map (first second : Fin 3 → Fp2) (work : Fin 11 → Option Fp2) (operand : Operand) :
    operand.read (fromFp2 ∘ first) (fromFp2 ∘ second) (fun i => (work i).map fromFp2) =
      (operand.read first second work).map fromFp2 := by
  cases operand <;> rfl

theorem runPlan_map (first second : Fin 3 → Fp2) (work : Fin 11 → Option Fp2) (plan : List Stage) :
    runPlan residue (fromFp2 ∘ first) (fromFp2 ∘ second) (fun i => (work i).map fromFp2) plan =
      (runPlan field first second work plan).map (fun w i => (w i).map fromFp2) := by
  induction plan generalizing work with
  | nil => rfl
  | cons stage rest ih =>
    rw [runPlan,read_map,read_map,runPlan]
    cases lhs : stage.left.read first second work with
    | none => rfl
    | some x =>
      cases rhs : stage.right.read first second work with
      | none => rfl
      | some y =>
        simp only [Option.map_some, ← operation_compat]
        have mapped :
            (fun i => if i = stage.output then some (fromFp2 (field stage.operation x y)) else (work i).map fromFp2) =
              fun i => (if i = stage.output then some (field stage.operation x y) else work i).map fromFp2 := by
          funext i
          split <;> rfl
        rw [mapped,ih]

def projected {α : Type} (work : Fin 11 → Option α) : Option (α × α × α × α) := do
  return (← work 2, ← work 3, ← work 4, ← work 5)

def result {α : Type} (work : Fin 11 → Option α) : Option (α × α × α) := do
  return (← work 8, ← work 9, ← work 10)

theorem field_projections (p q : G2) (work : Fin 11 → Option Fp2) :
    (runPlan field (pointInput p) (pointInput q) work projections).bind projected =
      some ((project p q).u1,(project p q).u2,(project p q).s1,(project p q).s2) := by rfl

theorem field_result (p q : G2) (work : Fin 11 → Option Fp2) :
    (runPlan field (pointInput p) (pointInput q) work (projections ++ generic)).bind result =
      some ((polynomial p q).x,(polynomial p q).y,(polynomial p q).z) := by rfl

end Crypto.BlsG2Add
