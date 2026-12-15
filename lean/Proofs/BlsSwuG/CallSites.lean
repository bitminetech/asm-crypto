import Models.BlsSwuGImage
import Proofs.BlsSwuG.Flow

namespace Crypto.BlsSwuG

inductive SlotGroup where
  | input (right : Bool) | work | result
  deriving DecidableEq

def Operand.group : Operand → SlotGroup
  | .input i => .input i.table
  | .work i => if i.val < 2 then .work else .result

theorem Operand.work_writable (i : Fin 3) (b : Bool) : (Operand.work i).group ≠ .input b := by
  change (if i.val < 2 then SlotGroup.work else SlotGroup.result) ≠ .input b
  split <;> simp

def Operand.offset : Operand → Nat
  | .input i => if i = .b then 96 else 0
  | .work i => if i.val < 2 then 96 * i.val else 96 * (i.val - 2)

def Site.arguments (site : Site) : List Operand :=
  let output := Operand.work site.output
  match site.operation with
  | .multiply left right | .add left right => [left, right, output]

def Site.disjoint (s : Site) : Bool :=
  s.operation.firstInput != .work s.output &&
    s.operation.secondInput.all (· != .work s.output)

theorem plan_disjoint : plan.all Site.disjoint = true := by decide +kernel

def Operation.armDelta : Operation → Int
  | .multiply .. => arm64MulDelta
  | .add .. => arm64AddDelta

def Operation.x86Delta (fast : Bool) : Operation → Int
  | .multiply .. => if fast then x86ShaMulDelta else x86MulDelta
  | .add .. => if fast then x86ShaAddDelta else x86AddDelta

def Operation.riscvDelta : Operation → Int
  | .multiply .. => riscvMulDelta
  | .add .. => riscvAddDelta

theorem call_counts :
    arm64CallOffsets.length = plan.length ∧ x86CallOffsets.length = plan.length ∧
      riscvCallOffsets.length = plan.length := by decide +kernel

end Crypto.BlsSwuG
