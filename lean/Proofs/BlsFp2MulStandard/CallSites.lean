import Models.BlsFp2MulStandardImage

namespace Crypto.BlsFp2MulStandard

open Image

inductive Operation where
  | add | subtract | multiply
  deriving DecidableEq

inductive Site where
  | leftSum | rightSum | cross | low | high | crossMinusLow | imaginary | real
  deriving DecidableEq

def Site.op : Site → Operation
  | .leftSum | .rightSum => .add
  | .cross | .low | .high => .multiply
  | .crossMinusLow | .imaginary | .real => .subtract

def Site.x86Offset : Site → Nat
  | .leftSum => 38 | .rightSum => 57 | .cross => 76 | .low => 93
  | .high => 112 | .crossMinusLow => 134 | .imaginary => 156 | .real => 173

def Site.rvOffset : Site → Nat
  | .leftSum => 24 | .rightSum => 36 | .cross => 46 | .low => 56
  | .high => 70 | .crossMinusLow => 80 | .imaginary => 92 | .real => 102

def Operation.x86Delta (sha : Bool) : Operation → Int
  | .add => if sha then x86ShaAddDelta else x86AddDelta
  | .subtract => if sha then x86ShaSubDelta else x86SubDelta
  | .multiply => if sha then x86ShaMulDelta else x86MulDelta

def Operation.rvDelta : Operation → Int
  | .add => riscvAddDelta | .subtract => riscvSubDelta | .multiply => riscvMulDelta

inductive Slot where
  | left (off : Nat)
  | right (off : Nat)
  | temporary (off : Nat)
  | result (off : Nat)
  deriving DecidableEq

structure Arguments where
  result : Slot
  left : Slot
  right : Slot

def Site.arguments : Site → Arguments
  | .leftSum => ⟨.temporary 0, .left 0, .left 48⟩
  | .rightSum => ⟨.temporary 48, .right 0, .right 48⟩
  | .cross => ⟨.temporary 96, .temporary 0, .temporary 48⟩
  | .low => ⟨.temporary 0, .left 0, .right 0⟩
  | .high => ⟨.temporary 48, .left 48, .right 48⟩
  | .crossMinusLow => ⟨.temporary 144, .temporary 96, .temporary 0⟩
  | .imaginary => ⟨.result 48, .temporary 144, .temporary 48⟩
  | .real => ⟨.result 0, .temporary 0, .temporary 48⟩

def sites : List Site := [.leftSum, .rightSum, .cross, .low, .high, .crossMinusLow, .imaginary, .real]

theorem call_offsets :
    sites.map Site.x86Offset = x86CallOffsets ∧ sites.map Site.x86Offset = x86ShaCallOffsets ∧
      sites.map Site.rvOffset = riscvCallOffsets := by decide +kernel

end Crypto.BlsFp2MulStandard
