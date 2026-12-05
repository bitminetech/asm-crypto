import Proofs.BlsFp2Mul.CallSites
import Proofs.BlsFp2Mul.Karatsuba
import Proofs.BlsFp2Add.Limbs

namespace Crypto.BlsFp2Mul

open Crypto.BlsFp2Add (Coefficients)
open Crypto.BlsFpNeg (modulus ofLE_words)
open Crypto.BlsFpMul (referenceValue)

def callPlan : List CallSite :=
  [.firstProduct, .secondProduct, .leftSum, .rightSum, .crossProduct,
   .removeFirst, .removeSecond, .realDifference]

def Operation.compute : Operation → Nat → Nat → Nat
  | .multiply => referenceValue
  | .add => Crypto.BlsFp2Mul.add
  | .subtract => Crypto.BlsFp2Mul.subtract

theorem Operation.compute_canonical (op : Operation) (left right : Nat) :
    op.compute left right < modulus := by
  cases op
  · exact multiply_bound _ _
  · exact add_bound _ _
  · exact subtract_bound _ _

/-- The four stack coefficients and the result coefficient written by the final
call. The wrapper copies the second result coefficient from the cross term. -/
structure Slots where
  first : Nat := 0
  second : Nat := 0
  cross : Nat := 0
  right : Nat := 0
  real : Nat := 0

def Slots.read (a b : Coefficients) (s : Slots) : Address → Nat
  | .inputA off => if off = 0 then a.c0.value else a.c1.value
  | .inputB off => if off = 0 then b.c0.value else b.c1.value
  | .scratch off =>
    if off = 0 then s.first else if off = 48 then s.second else if off = 96 then s.cross else s.right
  | .result _ => s.real

def Slots.set (s : Slots) (v : Nat) : Address → Slots
  | .scratch off =>
    if off = 0 then { s with first := v } else
    if off = 48 then { s with second := v } else
    if off = 96 then { s with cross := v } else { s with right := v }
  | .result _ => { s with real := v }
  | _ => s

def Slots.invoke (a b : Coefficients) (s : Slots) (call : CallSite) : Slots :=
  let args := call.arguments
  s.set (call.operation.compute (s.read a b args.left) (s.read a b args.right)) args.destination

def scalarPlan (a b : Coefficients) (initial : Slots) : Nat × Nat :=
  let out := callPlan.foldl (Slots.invoke a b) initial
  (out.real, out.cross)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem scalar_plan_reference (a b : Coefficients) (initial : Slots) :
    scalarPlan a b initial = reference a.bytes b.bytes := by
  simp (config := {decide := true}) only [scalarPlan, callPlan, List.foldl_cons, List.foldl_nil, Slots.invoke, Slots.read, Slots.set,
    CallSite.arguments, CallSite.operation, Operation.compute, if_true, if_false, reference,
    Coefficients.bytes, ofLE_words]
  rw [product_coefficients]
  rfl

end Crypto.BlsFp2Mul
