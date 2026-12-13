import Models.BlsFp2SquareStandardImage

namespace Crypto.BlsFp2SquareStandard

open Image

inductive Operation where
  | add | subtract | multiply
  deriving DecidableEq

inductive Site where
  | sum | difference | cross | real | imaginary
  deriving DecidableEq

def Site.op : Site → Operation
  | .sum | .imaginary => .add
  | .difference => .subtract
  | .cross | .real => .multiply

def Site.armOffset : Site → Nat
  | .sum => 52 | .difference => 68 | .cross => 84 | .real => 100 | .imaginary => 116

def Site.x86Offset : Site → Nat
  | .sum => 35 | .difference => 53 | .cross => 71 | .real => 88 | .imaginary => 107

def Site.rvOffset : Site → Nat
  | .sum => 40 | .difference => 52 | .cross => 64 | .real => 74 | .imaginary => 86

def Operation.armDelta : Operation → Int
  | .add => arm64AddDelta | .subtract => arm64SubDelta | .multiply => arm64MulDelta

def Operation.x86Delta : Operation → Int
  | .add => x86AddDelta | .subtract => x86SubDelta | .multiply => x86MulDelta

def Operation.rvDelta : Operation → Int
  | .add => riscvAddDelta | .subtract => riscvSubDelta | .multiply => riscvMulDelta

inductive Slot where
  | input (off : Nat)
  | temporary (off : Nat)
  | result (off : Nat)
  deriving DecidableEq

structure Arguments where
  result : Slot
  left : Slot
  right : Slot

def Site.arguments : Site → Arguments
  | .sum => ⟨.temporary 0, .input 0, .input 48⟩
  | .difference => ⟨.temporary 48, .input 0, .input 48⟩
  | .cross => ⟨.temporary 96, .input 0, .input 48⟩
  | .real => ⟨.result 0, .temporary 0, .temporary 48⟩
  | .imaginary => ⟨.result 48, .temporary 96, .temporary 96⟩

def sites : List Site := [.sum, .difference, .cross, .real, .imaginary]

theorem call_offsets :
    sites.map Site.armOffset = arm64CallOffsets ∧ sites.map Site.x86Offset = x86CallOffsets ∧
      sites.map Site.rvOffset = riscvCallOffsets := by decide +kernel

end Crypto.BlsFp2SquareStandard
