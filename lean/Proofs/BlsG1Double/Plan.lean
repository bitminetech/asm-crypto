import Reference.BlsG1Double
import Reference.BlsFpMul

set_option autoImplicit false

namespace Crypto.BlsG1Double

open Crypto.BlsFpNeg (modulus)
open Crypto.BlsFpMul (referenceValue)
open EthLib.Cryptography.Bls (Fp)

inductive Operand where
  | input (coordinate : Fin 3)
  | temporary (slot : Fin 10)
  deriving DecidableEq

inductive Operation where
  | add | sub | mul
  deriving DecidableEq

structure Stage where
  operation : Operation
  output : Fin 10
  left : Operand
  right : Operand
  deriving DecidableEq

/-- The scalar calls, with stack slots at consecutive 48-byte offsets. -/
def stages : List Stage :=
  let X : Operand := .input 0
  let Y : Operand := .input 1
  let Z : Operand := .input 2
  let A : Operand := .temporary 0
  let B : Operand := .temporary 1
  let C : Operand := .temporary 2
  let D : Operand := .temporary 3
  let E : Operand := .temporary 4
  let F : Operand := .temporary 5
  let T : Operand := .temporary 6
  let X' : Operand := .temporary 7
  [⟨.mul, 0, X, X⟩, ⟨.mul, 1, Y, Y⟩, ⟨.mul, 2, B, B⟩,
   ⟨.add, 6, X, B⟩, ⟨.mul, 6, T, T⟩, ⟨.sub, 6, T, A⟩, ⟨.sub, 6, T, C⟩,
   ⟨.add, 3, T, T⟩, ⟨.add, 4, A, A⟩, ⟨.add, 4, E, A⟩, ⟨.mul, 5, E, E⟩,
   ⟨.add, 6, D, D⟩, ⟨.sub, 7, F, T⟩, ⟨.sub, 6, D, X'⟩, ⟨.mul, 8, E, T⟩,
   ⟨.add, 6, C, C⟩, ⟨.add, 6, T, T⟩, ⟨.add, 6, T, T⟩,
   ⟨.sub, 8, .temporary 8, T⟩, ⟨.add, 6, Y, Y⟩, ⟨.mul, 9, T, Z⟩]

def Operation.residue : Operation → Nat → Nat → Nat
  | .add => fun a b => (a + b) % modulus
  | .sub => fun a b => (a + modulus - b) % modulus
  | .mul => referenceValue

def Operation.field : Operation → Fp → Fp → Fp
  | .add => (· + ·)
  | .sub => (· - ·)
  | .mul => (· * ·)

def Operand.read {α : Type} (input : Fin 3 → α) (work : Fin 10 → Option α) : Operand → Option α
  | .input i => some (input i)
  | .temporary i => work i

def runPlan {α : Type} (arith : Operation → α → α → α) (input : Fin 3 → α)
    (work : Fin 10 → Option α) : List Stage → Option (Fin 10 → Option α)
  | [] => some work
  | stage :: rest =>
    match stage.left.read input work, stage.right.read input work with
    | some lhs, some rhs =>
      let result := arith stage.operation lhs rhs
      runPlan arith input (fun i => if i = stage.output then some result else work i) rest
    | _, _ => none

def output {α : Type} (work : Fin 10 → Option α) : Option (α × α × α) :=
  match work 7, work 8, work 9 with
  | some x, some y, some z => some (x, y, z)
  | _, _, _ => none

/-- Every read in the linked plan is initialized by an earlier field operation or by the input. -/
def initializedAfter : List Stage → (Fin 10 → Bool) → Bool
  | [], _ => true
  | stage :: rest, work =>
    let available : Operand → Bool
      | .input _ => true
      | .temporary i => work i
    available stage.left && available stage.right &&
      initializedAfter rest (fun i => i == stage.output || work i)

theorem plan_initialized : initializedAfter stages (fun _ => false) = true := by decide +kernel

theorem Operation.residue_canonical (operation : Operation) (a b : Nat) :
    operation.residue a b < modulus := by
  have primePositive : 0 < modulus := by decide +kernel
  cases operation with
  | add => exact Nat.mod_lt _ primePositive
  | sub => exact Nat.mod_lt _ primePositive
  | mul => exact Nat.mod_lt _ primePositive

end Crypto.BlsG1Double
