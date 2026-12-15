import Models.BlsIsoMapG2Image
import Proofs.BlsIsoMapG2.Flow

namespace Crypto.BlsIsoMapG2

inductive SlotGroup where
  | input (right : Bool) | work | result
  deriving DecidableEq

def Operand.group : Operand → SlotGroup
  | .input i => .input i.table
  | .work i => if i.val < 5 then .work else .result

theorem Operand.work_writable (i : Fin 8) (b : Bool) : (Operand.work i).group ≠ .input b := by
  change (if i.val < 5 then SlotGroup.work else SlotGroup.result) ≠ .input b
  split <;> simp

def Operand.offset : Operand → Nat
  | .input .x => 0
  | .input .y => 96
  | .input .k10 => 0
  | .input .k11 => 96
  | .input .k12 => 192
  | .input .k13 => 288
  | .input .k20 => 384
  | .input .k21 => 480
  | .input .k30 => 576
  | .input .k31 => 672
  | .input .k32 => 768
  | .input .k33 => 864
  | .input .k40 => 960
  | .input .unit => 1056
  | .input .k42 => 1152
  | .work i => if i.val < 5 then 96 * i.val else 96 * (i.val - 5)

def Site.arguments (site : Site) : List Operand :=
  let output := Operand.work site.output
  match site.operation with
  | .inverse input | .square input => [input, output]
  | .multiply left right | .add left right | .subtract left right => [left, right, output]

def Site.disjoint (s : Site) : Bool :=
  s.operation.firstInput != .work s.output &&
    s.operation.secondInput.all (· != .work s.output)

theorem plan_disjoint : plan.all Site.disjoint = true := by decide +kernel

def Operation.armDelta : Operation → Int
  | .square _ => arm64SquareDelta
  | .multiply .. => arm64MulDelta
  | .subtract .. => arm64SubDelta
  | .add .. => arm64AddDelta
  | .inverse _ => arm64InverseDelta

def Operation.x86Delta (fast : Bool) : Operation → Int
  | .square _ => if fast then x86ShaSquareDelta else x86SquareDelta
  | .multiply .. => if fast then x86ShaMulDelta else x86MulDelta
  | .subtract .. => if fast then x86ShaSubDelta else x86SubDelta
  | .add .. => if fast then x86ShaAddDelta else x86AddDelta
  | .inverse _ => if fast then x86ShaInverseDelta else x86InverseDelta

def Operation.riscvDelta : Operation → Int
  | .square _ => riscvSquareDelta
  | .multiply .. => riscvMulDelta
  | .subtract .. => riscvSubDelta
  | .add .. => riscvAddDelta
  | .inverse _ => riscvInverseDelta

theorem call_counts :
    arm64CallOffsets.length = plan.length ∧ x86CallOffsets.length = plan.length ∧
      riscvCallOffsets.length = plan.length := by decide +kernel

end Crypto.BlsIsoMapG2
