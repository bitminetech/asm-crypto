import Models.BlsFp2InverseImage

namespace Crypto.BlsFp2Inverse

inductive Operation where
  | multiply | add | inverse | negate
  deriving DecidableEq

inductive Site where
  | squareReal | squareImag | norm | invertNorm | real | imagMagnitude | imag
  deriving DecidableEq

inductive Slot where
  | input (offset : Nat)
  | temporary (offset : Nat)
  | output (offset : Nat)
  deriving DecidableEq

def Site.operation : Site → Operation
  | .squareReal | .squareImag | .real | .imagMagnitude => .multiply
  | .norm => .add
  | .invertNorm => .inverse
  | .imag => .negate

/-- The scalar calls use the input-first ABI. -/
def Site.arguments : Site → List Slot
  | .squareReal => [.input 0, .input 0, .temporary 0]
  | .squareImag => [.input 48, .input 48, .temporary 48]
  | .norm => [.temporary 0, .temporary 48, .output 0]
  | .invertNorm => [.output 0, .temporary 0]
  | .real => [.input 0, .temporary 0, .output 0]
  | .imagMagnitude => [.input 48, .temporary 0, .temporary 48]
  | .imag => [.temporary 48, .output 48]

def Site.armOffset : Site → Nat
  | .squareReal => 36 | .squareImag => 52 | .norm => 68 | .invertNorm => 80
  | .real => 96 | .imagMagnitude => 112 | .imag => 124

def Site.x86Offset : Site → Nat
  | .squareReal => 32 | .squareImag => 50 | .norm => 67 | .invertNorm => 78
  | .real => 94 | .imagMagnitude => 112 | .imag => 126

def Site.rvOffset : Site → Nat
  | .squareReal => 18 | .squareImag => 32 | .norm => 42 | .invertNorm => 50
  | .real => 60 | .imagMagnitude => 72 | .imag => 82

def Operation.armDelta : Operation → Int
  | .multiply => arm64MulDelta
  | .add => arm64AddDelta
  | .inverse => arm64InverseDelta
  | .negate => arm64NegDelta

def Operation.x86Delta : Operation → Int
  | .multiply => x86MulDelta
  | .add => x86AddDelta
  | .inverse => x86InverseDelta
  | .negate => x86NegDelta

def Operation.x86ShaDelta : Operation → Int
  | .multiply => x86ShaMulDelta
  | .add => x86ShaAddDelta
  | .inverse => x86ShaInverseDelta
  | .negate => x86ShaNegDelta

def Operation.rvDelta : Operation → Int
  | .multiply => riscvMulDelta
  | .add => riscvAddDelta
  | .inverse => riscvInverseDelta
  | .negate => riscvNegDelta

def sites : List Site :=
  [.squareReal, .squareImag, .norm, .invertNorm, .real, .imagMagnitude, .imag]

theorem call_offsets :
    sites.map Site.armOffset = arm64CallOffsets ∧ sites.map Site.x86Offset = x86CallOffsets ∧
      sites.map Site.rvOffset = riscvCallOffsets := by decide +kernel

theorem x86_sha_call_offsets : sites.map Site.x86Offset = x86ShaCallOffsets := by
  decide +kernel

end Crypto.BlsFp2Inverse
