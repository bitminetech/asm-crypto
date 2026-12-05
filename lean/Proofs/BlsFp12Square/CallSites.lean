import Models.BlsFp12SquareImage
import Proofs.BlsFp12Square.Plan
import Proofs.BlsFp12Mul.CallSites

namespace Crypto.BlsFp12Square

open Crypto.BlsFp12Mul (Callee)

def Operation.callee : Operation → Callee
  | .multiply .. => .multiply
  | .add .. => .add
  | .subtract .. => .subtract
  | .rotate .. => .rotate

def armDelta : Callee → Int
  | .multiply => arm64MulDelta
  | .add => arm64AddDelta
  | .subtract => arm64SubDelta
  | .rotate => arm64RotateDelta

def x86Delta : Callee → Int
  | .multiply => x86MulDelta
  | .add => x86AddDelta
  | .subtract => x86SubDelta
  | .rotate => x86RotateDelta

def rvDelta : Callee → Int
  | .multiply => riscvMulDelta
  | .add => riscvAddDelta
  | .subtract => riscvSubDelta
  | .rotate => riscvRotateDelta

end Crypto.BlsFp12Square
