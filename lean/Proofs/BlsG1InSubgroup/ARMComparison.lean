import Proofs.BlsG1InSubgroup.ARMWrapperCode
import Proofs.BlsG1InSubgroup.ComparisonRepresentative

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

namespace Crypto.BlsG1InSubgroup.ARM64

open Crypto.BlsG1Double (onCurve)
open EthLib.Cryptography (FieldOps)
open EthLib.Cryptography.Bls (Fp G1 blsX)
open scoped EthLib.Cryptography.Bls.Fp

abbrev Values := Operand → Option Fp

def setValue (values : Values) (address : BitVec 12) (value : Fp) : Values
  | .stack offset => if offset = address then some value else values (.stack offset)
  | operand => values operand

def evaluate (stages : List (FieldStep × Nat)) (values : Values) : Option Values :=
  match stages with
  | [] => some values
  | (step, _) :: rest => do
    let left ← values step.left
    let right ← values step.right
    let result := if step.add then left + right else left * right
    evaluate rest (setValue values step.result result)

def initialValues (p t : G1 Fp) : Values
  | .input off =>
    if off = 0 then some p.x else if off = 48 then some p.y else if off = 96 then some p.z else none
  | .stack off =>
    if off = 0 then some t.x else if off = 48 then some t.y else if off = 96 then some t.z else none
  | .beta => some G1.beta

def xValues (p t : G1 Fp) : Values :=
  let v := initialValues p t
  let a := t.z * t.z
  let b := p.z * p.z
  let v := setValue (setValue v 144 a) 192 b
  let v := setValue v 240 (p.x * G1.beta)
  let v := setValue v 288 ((p.x * G1.beta) * a)
  setValue v 240 (t.x * b)

def yValues (p t : G1 Fp) : Values :=
  let v := xValues p t
  let za := (t.z * t.z) * t.z
  let zb := (p.z * p.z) * p.z
  let v := setValue (setValue v 240 za) 144 zb
  let v := setValue (setValue v 192 (p.y * za)) 240 (t.y * zb)
  setValue v 144 (p.y * za + t.y * zb)

theorem x_evaluation (p t : G1 Fp) : evaluate xCalls (initialValues p t) = some (xValues p t) := by
  rfl

theorem y_evaluation (p t : G1 Fp) : evaluate yCalls (xValues p t) = some (yValues p t) := by
  rfl

def evaluateComparison (p t : G1 Fp) : Option Bool :=
  match evaluate xCalls (initialValues p t) with
  | none => none
  | some xs =>
    match xs (.stack 288), xs (.stack 240), evaluate yCalls xs with
    | some xLeft, some xRight, some ys =>
      match ys (.stack 144) with
      | none => none
      | some sum => some (p.isInfinity || (!t.isInfinity && FieldOps.beq xLeft xRight && FieldOps.isZero sum))
    | _, _, _ => none

theorem evaluate_comparison (p t : G1 Fp) :
    evaluateComparison p t = some (comparison p t) := by
  have xLeft : xValues p t (.stack 288) = some ((p.x * G1.beta) * (t.z * t.z)) := rfl
  have xRight : xValues p t (.stack 240) = some (t.x * (p.z * p.z)) := rfl
  have y : yValues p t (.stack 144) =
      some (p.y * ((t.z * t.z) * t.z) + t.y * ((p.z * p.z) * p.z)) := rfl
  simp only [evaluateComparison, x_evaluation, xLeft, xRight, y_evaluation, y,
    comparison, mul_comm G1.beta p.x]

theorem comparison_of_scalar_results (p first t : G1 Fp)
    (pv : onCurve p) (fv : onCurve first) (tv : onCurve t)
    (firstCorrect : G1.projectiveEq first (p.mulNat blsX) = true)
    (secondCorrect : G1.projectiveEq t (first.mulNat blsX) = true) :
    evaluateComparison p t = some (G1.inSubgroup p) := by
  rw [evaluate_comparison, comparison_two_projective_products p first t pv fv tv firstCorrect secondCorrect]

end Crypto.BlsG1InSubgroup.ARM64
