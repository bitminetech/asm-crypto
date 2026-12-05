import Models.BlsFp2MulImage

namespace Crypto.BlsFp2Mul

inductive Operation where
  | multiply
  | add
  | subtract
  deriving DecidableEq

inductive CallSite where
  | firstProduct
  | secondProduct
  | leftSum
  | rightSum
  | crossProduct
  | removeFirst
  | removeSecond
  | realDifference
  deriving DecidableEq

def CallSite.operation : CallSite → Operation
  | .firstProduct | .secondProduct | .crossProduct => .multiply
  | .leftSum | .rightSum => .add
  | .removeFirst | .removeSecond | .realDifference => .subtract

def CallSite.x86Offset : CallSite → Nat
  | .firstProduct => 38
  | .secondProduct => 57
  | .leftSum => 75
  | .rightSum => 97
  | .crossProduct => 120
  | .removeFirst => 139
  | .removeSecond => 159
  | .realDifference => 176

def CallSite.riscvOffset : CallSite → Nat
  | .firstProduct => 40
  | .secondProduct => 54
  | .leftSum => 66
  | .rightSum => 78
  | .crossProduct => 88
  | .removeFirst => 98
  | .removeSecond => 108
  | .realDifference => 118

def Operation.x86Delta : Operation → Int
  | .multiply => x86MulDelta
  | .add => x86AddDelta
  | .subtract => x86SubDelta

def Operation.riscvDelta : Operation → Int
  | .multiply => riscvMulDelta
  | .add => riscvAddDelta
  | .subtract => riscvSubDelta

inductive Address where
  | result (offset : Nat)
  | inputA (offset : Nat)
  | inputB (offset : Nat)
  | scratch (offset : Nat)

structure Arguments where
  destination : Address
  left : Address
  right : Address

def CallSite.arguments : CallSite → Arguments
  | .firstProduct => ⟨.scratch 0, .inputA 0, .inputB 0⟩
  | .secondProduct => ⟨.scratch 48, .inputA 48, .inputB 48⟩
  | .leftSum => ⟨.scratch 96, .inputA 0, .inputA 48⟩
  | .rightSum => ⟨.scratch 144, .inputB 0, .inputB 48⟩
  | .crossProduct => ⟨.scratch 96, .scratch 96, .scratch 144⟩
  | .removeFirst => ⟨.scratch 96, .scratch 96, .scratch 0⟩
  | .removeSecond => ⟨.scratch 96, .scratch 96, .scratch 48⟩
  | .realDifference => ⟨.result 0, .scratch 0, .scratch 48⟩

end Crypto.BlsFp2Mul
