import Models.BlsFp6MulImage
import Proofs.BlsFp6Mul.Plan

namespace Crypto.BlsFp6Mul

inductive Callee where
  | multiply | add | subtract | nonresidue
  deriving DecidableEq

def Operation.callee : Operation → Callee
  | .multiply .. => .multiply
  | .add .. => .add
  | .subtract .. => .subtract
  | .nonresidue .. => .nonresidue

def Operation.inputs : Operation → List Operand
  | .multiply a b | .add a b | .subtract a b => [a, b]
  | .nonresidue a => [a]

def Operand.offset : Operand → Nat
  | .left i | .right i => 96 * i.val
  | .scratch i => 96 * i.val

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

theorem call_counts : arm64CallOffsets.length = plan.length ∧ x86CallOffsets.length = plan.length ∧
    riscvCallOffsets.length = plan.length := by decide +kernel

end Crypto.BlsFp6Mul
