import Reference.BlsG2Double
import Proofs.BlsG1Double.FieldAdapter
import Proofs.BlsFp6Mul.EthLibAdapter
import EthLib.Cryptography.Proofs.Bls.Fp2

set_option autoImplicit false
set_option maxRecDepth 16000

namespace Crypto.BlsG2Double

open Crypto.BlsG1Double (Operation)
open Crypto.BlsG2Neg (ValidCoordinate)
open Crypto.BlsFpNeg (modulus)
open Crypto.BlsFp6Mul (fromFp2 fromFp_toFp fp2_add fp2_sub fp2_mul)
open EthLib.Cryptography (FieldOps)
open EthLib.Cryptography.Bls (Fp Fp2 G1 G2)

inductive Operand where
  | input (coordinate : Fin 3)
  | temporary (slot : Fin 5)
  deriving DecidableEq

structure Stage where
  operation : Operation
  output : Fin 5
  left : Operand
  right : Operand
  deriving DecidableEq

/-- The final coordinates occupy the three consecutive slots above C. -/
def stages : List Stage :=
  let x : Operand := .input 0
  let y : Operand := .input 1
  let z : Operand := .input 2
  let c : Operand := .temporary 0
  let u : Operand := .temporary 1
  let v : Operand := .temporary 2
  let w : Operand := .temporary 3
  let t : Operand := .temporary 4
  [⟨.mul, 0, x, x⟩, ⟨.mul, 1, y, y⟩, ⟨.mul, 2, u, u⟩,
   ⟨.add, 3, x, u⟩, ⟨.mul, 1, w, w⟩, ⟨.sub, 3, u, c⟩,
   ⟨.sub, 1, w, v⟩, ⟨.add, 3, u, u⟩, ⟨.add, 1, c, c⟩,
   ⟨.add, 4, u, c⟩, ⟨.mul, 1, t, t⟩, ⟨.sub, 0, u, w⟩,
   ⟨.sub, 1, c, w⟩, ⟨.sub, 0, w, u⟩, ⟨.mul, 3, t, c⟩,
   ⟨.add, 0, v, v⟩, ⟨.add, 2, c, c⟩, ⟨.add, 0, v, v⟩,
   ⟨.sub, 2, w, c⟩, ⟨.add, 0, y, y⟩, ⟨.mul, 3, c, z⟩]

def Stage.fresh (stage : Stage) : Prop :=
  stage.left ≠ .temporary stage.output ∧ stage.right ≠ .temporary stage.output

instance (stage : Stage) : Decidable stage.fresh := by unfold Stage.fresh; infer_instance

theorem plan_fresh : ∀ stage ∈ stages, stage.fresh := by
  have checked : stages.all (fun stage => decide stage.fresh) = true := by decide +kernel
  intro stage member
  exact of_decide_eq_true (List.all_eq_true.mp checked stage member)

def Operand.read {α : Type} (input : Fin 3 → α) (work : Fin 5 → Option α) : Operand → Option α
  | .input i => some (input i)
  | .temporary i => work i

def runPlan {α : Type} (arith : Operation → α → α → α) (input : Fin 3 → α)
    (work : Fin 5 → Option α) : List Stage → Option (Fin 5 → Option α)
  | [] => some work
  | stage :: rest =>
    match stage.left.read input work, stage.right.read input work with
    | some lhs, some rhs =>
      let result := arith stage.operation lhs rhs
      runPlan arith input (fun i => if i = stage.output then some result else work i) rest
    | _, _ => none

def output {α : Type} (work : Fin 5 → Option α) : Option (α × α × α) :=
  match work 1, work 2, work 3 with
  | some x, some y, some z => some (x, y, z)
  | _, _, _ => none

/-- Every read in the linked plan is initialized by an earlier field operation or by the input. -/
def initializedAfter : List Stage → (Fin 5 → Bool) → Bool
  | [], _ => true
  | stage :: rest, work =>
    let available : Operand → Bool
      | .input _ => true
      | .temporary i => work i
    available stage.left && available stage.right &&
      initializedAfter rest (fun i => i == stage.output || work i)

theorem plan_initialized : initializedAfter stages (fun _ => false) = true := by decide +kernel

inductive Callee where
  | add | sub | square | mul
  deriving DecidableEq

/-- G2 uses a unary square call for the repeated-operand products in the same
    doubling formula that G1 uses over its scalar field. -/
def callee (stage : Stage) : Callee :=
  match stage.operation with
  | .add => .add
  | .sub => .sub
  | .mul => if stage.left = stage.right then .square else .mul

theorem exact_callees : stages.map callee =
    [.square,.square,.square,.add,.square,.sub,.sub,.add,.add,.add,.square,
      .sub,.sub,.sub,.mul,.add,.add,.add,.sub,.add,.mul] := by decide +kernel

def residue : Operation → Pair → Pair → Pair
  | .add => Crypto.BlsFp6Mul.add
  | .sub => Crypto.BlsFp6Mul.subtract
  | .mul => Crypto.BlsFp6Mul.product

def field : Operation → Fp2 → Fp2 → Fp2
  | .add => (· + ·)
  | .sub => (· - ·)
  | .mul => (· * ·)

theorem operation_compat (operation : Operation) (a b : Fp2) :
    fromFp2 (field operation a b) = residue operation (fromFp2 a) (fromFp2 b) := by
  cases operation
  · exact fp2_add a b
  · exact fp2_sub a b
  · exact fp2_mul a b

theorem runPlan_map (ip : Fin 3 → Fp2) (work : Fin 5 → Option Fp2) (plan : List Stage) :
    runPlan residue (fromFp2 ∘ ip) (fun i => (work i).map fromFp2) plan =
      (runPlan field ip work plan).map (fun w i => (w i).map fromFp2) := by
  have mapRead (operand : Operand) (slots : Fin 5 → Option Fp2) :
      operand.read (fromFp2 ∘ ip) (fun i => (slots i).map fromFp2) =
        (operand.read ip slots).map fromFp2 := by cases operand <;> rfl
  induction plan generalizing work with
  | nil => rfl
  | cons stage rest ih =>
    rw [runPlan,mapRead,mapRead,runPlan]
    cases lhs : stage.left.read ip work with
    | none => rfl
    | some u =>
      cases rhs : stage.right.read ip work with
      | none => rfl
      | some v =>
        simp only [Option.map_some, ← operation_compat]
        have mapped : (fun i => if i = stage.output then some (fromFp2 (field stage.operation u v)) else (work i).map fromFp2) =
            fun i => (if i = stage.output then some (field stage.operation u v) else work i).map fromFp2 := by
          funext i
          split <;> rfl
        rw [mapped,ih]

/-- The polynomial computed independently of the identity selector. -/
def arithmetic (p : G2) : G2 :=
  let A := p.x * p.x
  let B := p.y * p.y
  let C := B * B
  let t := (p.x+B)*(p.x+B)-A-C
  let D := t+t
  let E := A+A+A
  let x := E*E-(D+D)
  let C2 := C+C
  let C4 := C2+C2
  ⟨x,E*(D-x)-(C4+C4),(p.y+p.y)*p.z⟩

theorem formula (p : G2) : G1.double p = if FieldOps.isZero p.z then p else arithmetic p := rfl

def pointInput (p : G2) : Fin 3 → Fp2
  | 0 => p.x
  | 1 => p.y
  | 2 => p.z

private def compactArithmetic (p : G2) : G2 :=
  let A := p.x * p.x
  let B := p.y * p.y
  let C := B * B
  let t := (p.x+B)*(p.x+B)-A-C
  let D := t+t
  let E := A+A+A
  let x := E*E-D-D
  let C2 := C+C
  let C4 := C2+C2
  ⟨x,E*(D-x)-(C4+C4),(p.y+p.y)*p.z⟩

open scoped EthLib.Cryptography.Bls.Fp in
private theorem subtract_twice (u d : Fp2) : u - d - d = u - (d + d) := by
  ext <;> simp only [Fp2.sub_c0, Fp2.sub_c1, Fp2.add_c0, Fp2.add_c1, sub_sub]

private theorem compact_arithmetic (p : G2) : compactArithmetic p = arithmetic p := by
  simp only [compactArithmetic, arithmetic, subtract_twice]

private theorem field_plan (p : G2) (work : Fin 5 → Option Fp2) :
    (runPlan field (pointInput p) work stages).bind output =
      some ((arithmetic p).x,(arithmetic p).y,(arithmetic p).z) := by
  rw [← compact_arithmetic]
  rfl

theorem residue_plan (p : G2) (work : Fin 5 → Option Fp2) :
    (runPlan residue (fromFp2 ∘ pointInput p) (fun i => (work i).map fromFp2) stages).bind output =
      some (coordinates (arithmetic p)) := by
  rw [runPlan_map]
  have checked := field_plan p work
  cases h : runPlan field (pointInput p) work stages with
  | none => simp [h] at checked
  | some result =>
    rw [h] at checked
    simp only [Option.bind_some] at checked ⊢
    unfold output at checked ⊢
    cases a : result 1 <;> cases b : result 2 <;> cases c : result 3 <;> simp_all [coordinates]

theorem coordinate_roundtrip (a : Crypto.BlsFp2Add.Element) (valid : ValidCoordinate a) :
    fromFp2 (Crypto.BlsFp6Mul.toFp2 (representative a)) = representative a := by
  exact Prod.ext
    ((fromFp_toFp _).trans (Nat.mod_eq_of_lt valid.1))
    ((fromFp_toFp _).trans (Nat.mod_eq_of_lt valid.2))

theorem decode_coordinates (point : Crypto.BlsG2Neg.Point) (canonical : Crypto.BlsG2Neg.Valid point) :
    coordinates (decode point) = (representative point.x,representative point.y,representative point.z) :=
  Prod.ext (coordinate_roundtrip _ canonical.1)
    (Prod.ext (coordinate_roundtrip _ canonical.2.1) (coordinate_roundtrip _ canonical.2.2))

theorem zero_predicate (p : Fp2) :
    FieldOps.isZero p = ((fromFp2 p).1 == 0 && (fromFp2 p).2 == 0) := by
  change (FieldOps.isZero p.c0 && FieldOps.isZero p.c1) = _
  rw [Crypto.BlsG1Double.zero_predicate,Crypto.BlsG1Double.zero_predicate]
  rfl

theorem reference_select (p : Crypto.BlsG2Neg.Point) (canonical : Crypto.BlsG2Neg.Valid p) :
    reference p =
      if (representative p.z).1 == 0 && (representative p.z).2 == 0
      then (representative p.x,representative p.y,representative p.z)
      else coordinates (arithmetic (decode p)) := by
  unfold reference
  have z : fromFp2 (decode p).z = representative p.z := coordinate_roundtrip _ canonical.2.2
  rw [formula,zero_predicate,z]
  split
  · exact decode_coordinates p canonical
  · rfl

end Crypto.BlsG2Double
