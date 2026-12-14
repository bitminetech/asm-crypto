import Models.BlsFp12MulStandardImage
import Proofs.BlsFp12MulStandard.Plan

namespace Crypto.BlsFp12MulStandard

inductive Pointer where
  | source (operand : Operand)
  | target (destination : Destination)
  deriving DecidableEq

def Pointer.offset : Pointer → Nat
  | .source operand => operand.offset
  | .target (.sums i) => 576 + 288 * i.val
  | .target (.scratch i) | .target (.result i) => 288 * i.val

def Site.arguments (site : Site) : List Pointer :=
  let destination := Pointer.target site.destination
  let first := Pointer.source site.operation.first
  first :: (site.operation.second.toList.map Pointer.source ++ [destination])

def Operation.armDelta : Operation → Int
  | .multiply .. => arm64MulDelta
  | .subtract .. => arm64SubDelta
  | .add .. => arm64AddDelta
  | .rotate _ => arm64RotateDelta

def Operation.x86Delta (adx : Bool) : Operation → Int
  | .multiply .. => x86MulDelta
  | .subtract .. => if adx then x86ShaSubDelta else x86SubDelta
  | .add .. => if adx then x86ShaAddDelta else x86AddDelta
  | .rotate _ => x86RotateDelta

def Operation.riscvDelta : Operation → Int
  | .multiply .. => riscvMulDelta
  | .subtract .. => riscvSubDelta
  | .add .. => riscvAddDelta
  | .rotate _ => riscvRotateDelta

theorem all_sites :
    arm64CallOffsets.length = plan.length ∧ x86CallOffsets.length = plan.length ∧
      riscvCallOffsets.length = (planFor true).length := by decide +kernel

end Crypto.BlsFp12MulStandard
