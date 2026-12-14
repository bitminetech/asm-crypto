import Models.BlsFp12CyclotomicSquareStandardImage
import Proofs.BlsFp12CyclotomicSquareStandard.Flow

namespace Crypto.BlsFp12CyclotomicSquareStandard

inductive SlotGroup where
  | input (right : Bool) | work | result
  deriving DecidableEq

def Operand.group : Operand → SlotGroup
  | .input i => .input i.1
  | .work i => if i.val < 5 then .work else .result

theorem Operand.work_writable (i : Fin 11) (b : Bool) : (Operand.work i).group ≠ .input b := by
  change (if i.val < 5 then SlotGroup.work else SlotGroup.result) ≠ .input b
  split <;> simp

def Operand.offset : Operand → Nat
  | .input i => 96 * i.2.val
  | .work i => if i.val < 5 then 96 * i.val else 96 * (i.val - 5)

def Site.arguments (site : Site) : List Operand :=
  let output := Operand.work site.output
  match site.operation with
  | .nonresidue input => [input, output]
  | .multiply left right | .add left right | .subtract left right => [left, right, output]

def Site.disjoint (s : Site) : Bool :=
  s.operation.firstInput != .work s.output &&
    s.operation.secondInput.all (· != .work s.output)

theorem plan_disjoint : plan.all Site.disjoint = true := by decide +kernel

def Operation.armDelta : Operation → Int
  | .multiply .. => arm64MulDelta
  | .nonresidue _ => arm64NonresidueDelta
  | .subtract .. => arm64SubDelta
  | .add .. => arm64AddDelta

def Operation.x86Delta (fast : Bool) : Operation → Int
  | .multiply .. => if fast then x86ShaMulDelta else x86MulDelta
  | .nonresidue _ => if fast then x86ShaNonresidueDelta else x86NonresidueDelta
  | .subtract .. => if fast then x86ShaSubDelta else x86SubDelta
  | .add .. => if fast then x86ShaAddDelta else x86AddDelta

def Operation.riscvDelta : Operation → Int
  | .multiply .. => riscvMulDelta
  | .nonresidue _ => riscvNonresidueDelta
  | .subtract .. => riscvSubDelta
  | .add .. => riscvAddDelta

theorem call_counts :
    arm64CallOffsets.length = plan.length ∧ x86CallOffsets.length = plan.length ∧
      riscvCallOffsets.length = plan.length := by decide +kernel

end Crypto.BlsFp12CyclotomicSquareStandard
