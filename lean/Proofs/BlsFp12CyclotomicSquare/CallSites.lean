import Models.BlsFp12CyclotomicSquareImage
import Proofs.BlsFp12CyclotomicSquare.Plan

set_option autoImplicit false

namespace Crypto.BlsFp12CyclotomicSquare

inductive Callee where
  | multiply | add | subtract | nonresidue
  deriving DecidableEq

def Operation.callee : Operation → Callee
  | .multiply .. => .multiply
  | .add .. => .add
  | .subtract .. => .subtract
  | .nonresidue .. => .nonresidue

def Callee.armDelta : Callee → Int
  | .multiply => arm64MulDelta
  | .add => arm64AddDelta
  | .subtract => arm64SubDelta
  | .nonresidue => arm64NrDelta

def Callee.x86Delta : Callee → Int
  | .multiply => x86MulDelta
  | .add => x86AddDelta
  | .subtract => x86SubDelta
  | .nonresidue => x86NrDelta

def Callee.rvDelta : Callee → Int
  | .multiply => riscvMulDelta
  | .add => riscvAddDelta
  | .subtract => riscvSubDelta
  | .nonresidue => riscvNrDelta

end Crypto.BlsFp12CyclotomicSquare
