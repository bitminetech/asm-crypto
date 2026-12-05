import Models.BlsFp12MulImage
import Proofs.BlsFp12Mul.Plan

namespace Crypto.BlsFp12Mul

inductive Callee where
  | multiply | add | subtract | rotate
  deriving DecidableEq

def Operation.callee : Operation → Callee
  | .multiply .. => .multiply
  | .add .. => .add
  | .subtract .. => .subtract
  | .rotate .. => .rotate

def Callee.armDelta : Callee → Int
  | .multiply => arm64MulDelta
  | .add => arm64AddDelta
  | .subtract => arm64SubDelta
  | .rotate => arm64RotateDelta

def Callee.x86Delta : Callee → Int
  | .multiply => x86MulDelta
  | .add => x86AddDelta
  | .subtract => x86SubDelta
  | .rotate => x86RotateDelta

def Callee.rvDelta : Callee → Int
  | .multiply => riscvMulDelta
  | .add => riscvAddDelta
  | .subtract => riscvSubDelta
  | .rotate => riscvRotateDelta

end Crypto.BlsFp12Mul
