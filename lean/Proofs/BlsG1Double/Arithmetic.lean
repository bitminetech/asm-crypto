import Proofs.BlsG1Double.FieldAdapter

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

namespace Crypto.BlsG1Double

open Crypto.BlsFp6Mul (fromFp fromFp_toFp)
open EthLib.Base.ByteOrder (ofLE)
open EthLib.Cryptography (FieldOps)
open EthLib.Cryptography.Bls (Fp G1)

def pointInput (p : G1 Fp) : Fin 3 → Fp
  | 0 => p.x
  | 1 => p.y
  | 2 => p.z

private theorem read_map (ip : Fin 3 → Fp) (work : Fin 10 → Option Fp) (operand : Operand) :
    operand.read (fromFp ∘ ip) (fun i => (work i).map fromFp) =
      (operand.read ip work).map fromFp := by
  cases operand <;> rfl

theorem runPlan_map (ip : Fin 3 → Fp) (work : Fin 10 → Option Fp) (plan : List Stage) :
    runPlan Operation.residue (fromFp ∘ ip) (fun i => (work i).map fromFp) plan =
      (runPlan Operation.field ip work plan).map (fun w i => (w i).map fromFp) := by
  induction plan generalizing work with
  | nil => rfl
  | cons stage rest ih =>
    rw [runPlan, read_map, read_map, runPlan]
    cases lhs : stage.left.read ip work with
    | none => rfl
    | some x =>
      cases rhs : stage.right.read ip work with
      | none => rfl
      | some y =>
        simp only [Option.map_some, ← stage.operation.field_residue]
        have mapped : (fun i => if i = stage.output then some (fromFp (stage.operation.field x y)) else (work i).map fromFp) =
            fun i => (if i = stage.output then some (stage.operation.field x y) else work i).map fromFp := by
          funext i
          split <;> rfl
        rw [mapped, ih]

def arithmetic (p : G1 Fp) : G1 Fp :=
  let A := p.x * p.x
  let B := p.y * p.y
  let C := B * B
  let t := (p.x + B) * (p.x + B) - A - C
  let D := t + t
  let E := A + A + A
  let x := E * E - (D + D)
  let C2 := C + C
  let C4 := C2 + C2
  ⟨x, E * (D - x) - (C4 + C4), (p.y + p.y) * p.z⟩

theorem formula (p : G1 Fp) :
    p.double = if FieldOps.isZero p.z then p else arithmetic p := rfl

private theorem field_plan (p : G1 Fp) (work : Fin 10 → Option Fp) :
    (runPlan Operation.field (pointInput p) work stages).bind output =
      some ((arithmetic p).x, (arithmetic p).y, (arithmetic p).z) := by
  rfl

theorem residue_plan (p : G1 Fp) (work : Fin 10 → Option Fp) :
    (runPlan Operation.residue (fromFp ∘ pointInput p) (fun i => (work i).map fromFp) stages).bind output =
      some (coordinates (arithmetic p)) := by
  rw [runPlan_map]
  have observed := field_plan p work
  cases h : runPlan Operation.field (pointInput p) work stages with
  | none => simp [h] at observed
  | some result =>
    rw [h] at observed
    simp only [Option.bind_some] at observed ⊢
    unfold output at observed ⊢
    cases a : result 7 <;> cases b : result 8 <;> cases c : result 9 <;> simp_all [coordinates]

theorem decode_coordinates (point : Crypto.BlsG1Neg.Point) (canonical : Crypto.BlsG1Neg.Valid point) :
    coordinates (decode point) = (ofLE point.x, ofLE point.y, ofLE point.z) := by
  unfold coordinates decode
  rw [fromFp_toFp, fromFp_toFp, fromFp_toFp, Nat.mod_eq_of_lt canonical.1,
    Nat.mod_eq_of_lt canonical.2.1, Nat.mod_eq_of_lt canonical.2.2]

theorem reference_select (point : Crypto.BlsG1Neg.Point) (canonical : Crypto.BlsG1Neg.Valid point) :
    reference point = if ofLE point.z = 0 then (ofLE point.x, ofLE point.y, ofLE point.z)
      else coordinates (arithmetic (decode point)) := by
  unfold reference
  rw [formula, zero_predicate]
  have z := congrArg (fun p : Nat × Nat × Nat => p.2.2) (decode_coordinates point canonical)
  change fromFp (decode point).z = ofLE point.z at z
  rw [z]
  by_cases zero : ofLE point.z = 0
  · simp only [zero, beq_self_eq_true, if_true]
    simpa only [zero] using decode_coordinates point canonical
  · have notZero : (ofLE point.z == 0) = false := beq_eq_false_iff_ne.mpr zero
    simp only [notZero, Bool.false_eq_true, if_false, zero]

end Crypto.BlsG1Double
