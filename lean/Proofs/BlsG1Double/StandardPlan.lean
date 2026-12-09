import Proofs.BlsG1Double.Arithmetic

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

namespace Crypto.BlsG1Double.Standard

open EthLib.Cryptography.Bls (Fp G1)

/-- The exact disjoint scratch schedule used by the staged doubling entry. -/
inductive Operand where
  | input (coordinate : Fin 3)
  | temporary (slot : Fin 11)
  deriving DecidableEq

structure Stage where
  op : Crypto.BlsG1Double.Operation
  out : Fin 11
  left : Operand
  right : Operand
  deriving DecidableEq

def stages : List Stage :=
  let X := Operand.input 0
  let Y := Operand.input 1
  let Z := Operand.input 2
  let A := Operand.temporary 0
  let B := Operand.temporary 1
  let C := Operand.temporary 2
  let D := Operand.temporary 3
  let E := Operand.temporary 4
  let F := Operand.temporary 5
  let T := Operand.temporary 6
  let Xout := Operand.temporary 7
  let U := Operand.temporary 10
  [⟨.mul, 0, X, X⟩, ⟨.mul, 1, Y, Y⟩, ⟨.mul, 2, B, B⟩,
   ⟨.add, 6, X, B⟩, ⟨.mul, 10, T, T⟩, ⟨.sub, 6, U, A⟩, ⟨.sub, 10, T, C⟩,
   ⟨.add, 3, U, U⟩, ⟨.add, 4, A, A⟩, ⟨.add, 10, E, A⟩, ⟨.mul, 5, U, U⟩,
   ⟨.add, 6, D, D⟩, ⟨.sub, 7, F, T⟩, ⟨.sub, 6, D, Xout⟩, ⟨.mul, 5, U, T⟩,
   ⟨.add, 6, C, C⟩, ⟨.add, 4, T, T⟩, ⟨.add, 6, E, E⟩,
   ⟨.sub, 8, F, T⟩, ⟨.add, 6, Y, Y⟩, ⟨.mul, 9, T, Z⟩]

def disjoint (s : Stage) : Bool :=
  s.left != .temporary s.out && s.right != .temporary s.out

theorem stage_outputs_disjoint : stages.all disjoint = true := by decide +kernel

def read {α : Type} (input : Fin 3 → α) (work : Fin 11 → Option α) : Operand → Option α
  | .input i => some (input i)
  | .temporary i => work i

def run {α : Type} (arith : Crypto.BlsG1Double.Operation → α → α → α) (input : Fin 3 → α)
    (work : Fin 11 → Option α) : List Stage → Option (Fin 11 → Option α)
  | [] => some work
  | stage :: rest =>
    match read input work stage.left, read input work stage.right with
    | some lhs, some rhs => run arith input (fun i => if i = stage.out then some (arith stage.op lhs rhs) else work i) rest
    | _, _ => none

def output {α : Type} (work : Fin 11 → Option α) : Option (α × α × α) :=
  match work 7, work 8, work 9 with
  | some x, some y, some z => some (x,y,z)
  | _, _, _ => none

theorem field_plan (p : G1 Fp) (work : Fin 11 → Option Fp) :
    (run Crypto.BlsG1Double.Operation.field (Crypto.BlsG1Double.pointInput p) work stages).bind output =
      some ((Crypto.BlsG1Double.arithmetic p).x, (Crypto.BlsG1Double.arithmetic p).y,
        (Crypto.BlsG1Double.arithmetic p).z) := by rfl


private theorem read_map (ip : Fin 3 → Fp) (work : Fin 11 → Option Fp) (operand : Operand) :
    read (Crypto.BlsFp6Mul.fromFp ∘ ip) (fun i => (work i).map Crypto.BlsFp6Mul.fromFp) operand =
      (read ip work operand).map Crypto.BlsFp6Mul.fromFp := by
  cases operand <;> rfl

theorem run_map (ip : Fin 3 → Fp) (work : Fin 11 → Option Fp) (plan : List Stage) :
    run Crypto.BlsG1Double.Operation.residue (Crypto.BlsFp6Mul.fromFp ∘ ip)
      (fun i => (work i).map Crypto.BlsFp6Mul.fromFp) plan =
      (run Crypto.BlsG1Double.Operation.field ip work plan).map
        (fun w i => (w i).map Crypto.BlsFp6Mul.fromFp) := by
  induction plan generalizing work with
  | nil => rfl
  | cons stage rest ih =>
    rw [run, read_map, read_map, run]
    cases lhs : read ip work stage.left with
    | none => rfl
    | some x =>
      cases rhs : read ip work stage.right with
      | none => rfl
      | some y =>
        simp only [Option.map_some, ← Crypto.BlsG1Double.Operation.field_residue]
        have mapped : (fun i => if i = stage.out then some (Crypto.BlsFp6Mul.fromFp (stage.op.field x y)) else (work i).map Crypto.BlsFp6Mul.fromFp) =
            fun i => (if i = stage.out then some (stage.op.field x y) else work i).map Crypto.BlsFp6Mul.fromFp := by
          funext i
          split <;> rfl
        rw [mapped, ih]

theorem residue_plan (p : G1 Fp) (work : Fin 11 → Option Fp) :
    (run Crypto.BlsG1Double.Operation.residue (Crypto.BlsFp6Mul.fromFp ∘ Crypto.BlsG1Double.pointInput p)
      (fun i => (work i).map Crypto.BlsFp6Mul.fromFp) stages).bind output =
      some (Crypto.BlsG1Double.coordinates (Crypto.BlsG1Double.arithmetic p)) := by
  rw [run_map]
  have observed := field_plan p work
  cases h : run Crypto.BlsG1Double.Operation.field (Crypto.BlsG1Double.pointInput p) work stages with
  | none => simp [h] at observed
  | some result =>
    rw [h] at observed
    simp only [Option.bind_some] at observed ⊢
    unfold output at observed ⊢
    cases a : result 7 <;> cases b : result 8 <;> cases c : result 9 <;>
      simp_all [Crypto.BlsG1Double.coordinates]

#print axioms stage_outputs_disjoint
#print axioms residue_plan

end Crypto.BlsG1Double.Standard
