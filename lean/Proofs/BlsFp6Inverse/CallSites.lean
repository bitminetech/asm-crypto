import Models.BlsFp6InverseImage
import Proofs.BlsFp6Inverse.Flow

namespace Crypto.BlsFp6Inverse

inductive SlotGroup where
  | input | work | result
  deriving DecidableEq

def Operand.group : Operand → SlotGroup
  | .input _ => .input
  | .work i => if i.val < 5 then .work else .result

theorem Operand.work_writable (i : Fin 8) : (Operand.work i).group ≠ .input := by
  change (if i.val < 5 then SlotGroup.work else SlotGroup.result) ≠ .input
  split <;> decide

def Operand.offset : Operand → Nat
  | .input i => 96 * i.val
  | .work i => if i.val < 5 then 96 * i.val else 96 * (i.val - 5)

def Site.arguments (site : Site) : List Operand :=
  let output := Operand.work site.output
  match site.operation with
  | .inverse input | .square input | .nonresidue input => [input, output]
  | .multiply left right | .add left right | .subtract left right => [left, right, output]

def Site.disjoint (s : Site) : Bool :=
  s.operation.firstInput != .work s.output &&
    s.operation.secondInput.all (· != .work s.output)

theorem plan_disjoint : plan.all Site.disjoint = true := by decide +kernel

def Operation.armDelta : Operation → Int
  | .square _ => arm64SquareDelta
  | .multiply .. => arm64MulDelta
  | .nonresidue _ => arm64NonresidueDelta
  | .subtract .. => arm64SubDelta
  | .add .. => arm64AddDelta
  | .inverse _ => arm64InverseDelta

def Operation.x86Delta (fast : Bool) : Operation → Int
  | .square _ => if fast then x86ShaSquareDelta else x86SquareDelta
  | .multiply .. => if fast then x86ShaMulDelta else x86MulDelta
  | .nonresidue _ => if fast then x86ShaNonresidueDelta else x86NonresidueDelta
  | .subtract .. => if fast then x86ShaSubDelta else x86SubDelta
  | .add .. => if fast then x86ShaAddDelta else x86AddDelta
  | .inverse _ => if fast then x86ShaInverseDelta else x86InverseDelta

def Operation.riscvDelta : Operation → Int
  | .square _ => riscvSquareDelta
  | .multiply .. => riscvMulDelta
  | .nonresidue _ => riscvNonresidueDelta
  | .subtract .. => riscvSubDelta
  | .add .. => riscvAddDelta
  | .inverse _ => riscvInverseDelta

theorem call_counts :
    arm64CallOffsets.length = plan.length ∧ x86CallOffsets.length = plan.length ∧
      riscvCallOffsets.length = plan.length := by decide +kernel

end Crypto.BlsFp6Inverse
