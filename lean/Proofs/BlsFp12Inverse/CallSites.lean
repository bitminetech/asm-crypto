import Models.BlsFp12InverseImage
import Proofs.BlsFp12Inverse.Plan

namespace Crypto.BlsFp12Inverse

inductive Pointer where
  | source (operand : Operand)
  | target (destination : Destination)
  deriving DecidableEq

def Pointer.offset : Pointer → Nat
  | .source operand => operand.offset
  | .target (.scratch i) | .target (.result i) => 288 * i.val

def Site.arguments (site : Site) : List Pointer :=
  let destination := Pointer.target site.destination
  let first := Pointer.source site.operation.first
  first :: (site.operation.second.toList.map Pointer.source ++ [destination])

def Operation.armDelta : Operation → Int
  | .multiply .. => arm64MulDelta
  | .subtract .. => arm64SubDelta
  | .rotate _ => arm64RotateDelta
  | .inverse _ => arm64InverseDelta
  | .negate _ => arm64NegDelta

def Operation.x86Delta (adx : Bool) : Operation → Int
  | .multiply .. => x86MulDelta
  | .subtract .. => if adx then x86ShaSubDelta else x86SubDelta
  | .rotate _ => x86RotateDelta
  | .inverse _ => x86InverseDelta
  | .negate _ => if adx then x86ShaNegDelta else x86NegDelta

def Operation.riscvDelta : Operation → Int
  | .multiply .. => riscvMulDelta
  | .subtract .. => riscvSubDelta
  | .rotate _ => riscvRotateDelta
  | .inverse _ => riscvInverseDelta
  | .negate _ => riscvNegDelta

theorem all_sites :
    arm64CallOffsets.length = plan.length ∧ x86CallOffsets.length = plan.length ∧
      riscvCallOffsets.length = (planFor true).length := by decide +kernel

end Crypto.BlsFp12Inverse
