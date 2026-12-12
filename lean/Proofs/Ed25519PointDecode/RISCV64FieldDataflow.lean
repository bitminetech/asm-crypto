import Proofs.Ed25519PointDecode.RISCV64FieldArguments
import Proofs.Ed25519PointDecode.FieldCalls

namespace Crypto.Ed25519.PointDecode.RISCV64

open PointEncode (Encoding)
open Crypto.RISCV64 (Reg)
open EthLib.Base.ByteOrder (toLE)

/-- Interpret the linked call schedule over arbitrary field values. Keeping the
operations abstract makes the dataflow proof independent of their implementation. -/
structure FieldOperations (V : Type) where
  mul : V → V → V
  add : V → V → V
  sub : V → V → V
  pow : V → V → V
  freeze : V → V
  zero : V
  one : V
  d : V
  exponent : V
  sqrtMinusOne : V

def fieldOperations : FieldOperations Encoding :=
  ⟨mul, add, sub, Crypto.Ed25519.FePow.foldedReference, freeze, zero, one,
    toLE 32 coefficient, exponentBytes, toLE 32 sqrtMinusOne⟩

def Fields (V : Type) := Nat → V

def initialFields (ops : FieldOperations V) (ordinate : V) : Fields V
  | 0 => ordinate
  | 320 => ops.one
  | _ => ops.zero

def literalValue (ops : FieldOperations V) (offset : Nat) : V :=
  if offset = coefficientOffset then ops.d
  else if offset = exponentOffset then ops.exponent
  else ops.sqrtMinusOne

def Argument.value (ops : FieldOperations V) (fields : Fields V) (selected : Nat) : Argument → V
  | .stack offset => fields offset
  | .literal offset => literalValue ops offset
  | .regOffset _ offset => fields (selected + offset)

def FieldStage.arg (stage : FieldStage) (reg : Reg) : Argument :=
  ((stage.args.find? (fun binding => binding.1 == reg)).map Prod.snd).getD (.stack 0)

def FieldStage.fieldResult (stage : FieldStage) (ops : FieldOperations V) (fields : Fields V)
    (selected : Nat) : V :=
  let a := (stage.arg 10).value ops fields selected
  let b := (stage.arg 11).value ops fields selected
  match stage.call with
  | .mul => ops.mul a b
  | .add => ops.add a b
  | .sub => ops.sub a b
  | .pow => ops.pow a b
  | .freeze => ops.freeze a

def FieldStage.writeSlot (stage : FieldStage) : Argument :=
  stage.arg (if stage.call = .freeze then 11 else 12)

def FieldStage.eval (stage : FieldStage) (ops : FieldOperations V) (fields : Fields V)
    (selected : Nat) : Fields V :=
  fun offset =>
    if stage.writeSlot = .stack offset then stage.fieldResult ops fields selected else fields offset

def candidateFields (ops : FieldOperations V) (ordinate : V) : Fields V :=
  (candidateStages.toList.take 18).foldl (fun fields stage => stage.eval ops fields 0) (initialFields ops ordinate)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem candidateFields_dataflow (ops : FieldOperations V) (ordinate : V) :
    let fields := candidateFields ops ordinate
    let y2 := ops.mul ordinate ordinate
    let u := ops.sub y2 ops.one
    let v := ops.add (ops.mul y2 ops.d) ops.one
    let v2 := ops.mul v v
    let v3 := ops.mul v2 v
    let v6 := ops.mul v3 v3
    let v7 := ops.mul v6 v
    let root := ops.mul (ops.mul u v3) (ops.pow (ops.mul u v7) ops.exponent)
    fields 0 = ordinate ∧ fields 288 = ops.zero ∧ fields 320 = ops.one ∧
    fields 32 = root ∧ fields 64 = v ∧ fields 96 = u ∧
    fields 224 = ops.freeze (ops.mul (ops.mul root root) v) ∧
    fields 128 = ops.freeze u ∧ fields 192 = ops.freeze (ops.sub ops.zero (ops.freeze u)) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem candidateFields_fromSlots (ops : FieldOperations V) (initial : Fields V) :
    let fields := (candidateStages.toList.take 18).foldl (fun fields stage => stage.eval ops fields 0) initial
    let ordinate := initial 0
    let y2 := ops.mul ordinate ordinate
    let u := ops.sub y2 (initial 320)
    let v := ops.add (ops.mul y2 ops.d) (initial 320)
    let v2 := ops.mul v v
    let v3 := ops.mul v2 v
    let v6 := ops.mul v3 v3
    let v7 := ops.mul v6 v
    let root := ops.mul (ops.mul u v3) (ops.pow (ops.mul u v7) ops.exponent)
    fields 0 = ordinate ∧ fields 288 = initial 288 ∧ fields 320 = initial 320 ∧
    fields 32 = root ∧ fields 64 = v ∧ fields 96 = u ∧
    fields 224 = ops.freeze (ops.mul (ops.mul root root) v) ∧
    fields 128 = ops.freeze u ∧ fields 192 = ops.freeze (ops.sub (initial 288) (ops.freeze u)) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem candidateFields_reference (ordinate : Encoding) :
    let c := candidateCalls ordinate
    let fields := candidateFields fieldOperations ordinate
    fields 0 = ordinate ∧ fields 288 = zero ∧ fields 320 = one ∧
    fields 32 = c.root ∧ fields 64 = c.v ∧ fields 96 = c.u ∧
    fields 224 = freeze (mul (mul c.root c.root) c.v) ∧
    fields 128 = freeze c.u ∧ fields 192 = freeze (sub zero (freeze c.u)) :=
  candidateFields_dataflow fieldOperations ordinate

end Crypto.Ed25519.PointDecode.RISCV64
